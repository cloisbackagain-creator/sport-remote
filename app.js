'use strict';
/* ---------- Protocol (Focus V CARTA Sport, same family as CARTA 2 / AERIS) ---------- */
const SVC   = '1011123e-8535-b5a0-7140-a304d2495cb7';
const NOTIFY= '1011123e-8535-b5a0-7140-a304d2495cb8';
const WRITE = '1011123e-8535-b5a0-7140-a304d2495cb9';
const DEVICE_INFO = '0000180a-0000-1000-8000-00805f9b34fb';
const UNIT_F = 0x11, UNIT_C = 0x22;
const ACT_SET = 0x00, ACT_START = 0xA5, ACT_CANCEL = 0xAF, ACT_ADD = 0x66;

// Limits from the official app (°F, seconds)
const LIMITS = {
  flower:      { tF:[300,460], dur:[120,240] },
  concentrate: { tF:[365,635], dur:[20,120] },
};
const f2c = f => Math.round((f-32)/1.8);
const c2f = c => Math.round(c*1.8+32);
const hi = v => (v>>8)&0xFF, lo = v => v&0xFF;
const fmtTime = s => `${Math.floor(s/60)}:${String(s%60).padStart(2,'0')}`;

function decodeStatus(b){
  // 20 bytes: 99 14 [atom] [unit] [ranks] [remain] [tempHi tempLo] [fSet 2] [cSet 2] [batt] [led|bright] [fDur] [cDur] [lock|chg] [vib|save] [sleep] 99
  if (b.length < 20 || b[0]!==0x99 || b[1]!==0x14 || b[19]!==0x99) return null;
  if (b[3]!==UNIT_F && b[3]!==UNIT_C) return null;
  const a = b[2];
  return {
    atomizer: a===0xA0 ? 'flower' : (a===0x60||a===0x50||a===0x40||a===0x30) ? 'concentrate' : 'none',
    unit: b[3]===UNIT_C ? 'C' : 'F',
    flowerRank: b[4]>>4, concRank: b[4]&15,
    remaining: b[5],
    temp: (b[6]<<8)|b[7],
    flowerTemp: (b[8]<<8)|b[9],
    concTemp: (b[10]<<8)|b[11],
    battery: b[12],
    ledRank: b[13]>>4, brightness: b[13]&15,
    flowerDur: b[14], concDur: b[15],
    locked: (b[16]>>4)===1, charging: (b[16]&15)===1,   // "locked" = preset lock: 1 press starts a session
    vibration: b[17]>>4, powerSave: (b[17]&15)===1,
    sleep: b[18],
  };
}

/* Session presets: 5 per mode & unit, sent after the clock sync.
   Header 0x55 flower°F, 0x33 conc°F, 0x44 flower°C, 0x22 conc°C; then 5 × [tempHi tempLo dur]. */
const PRESET_HDR = {0x55:'flowerF', 0x33:'concentrateF', 0x44:'flowerC', 0x22:'concentrateC'};
const PRESETS = {};
function decodePresets(b, into=PRESETS){
  const key = PRESET_HDR[b[0]];
  if (!key || b[1]!==0x12 || b.length<18 || b[17]!==b[0]) return false;
  into[key] = [0,1,2,3,4].map(i => ({temp:(b[2+i*3]<<8)|b[3+i*3], dur:b[4+i*3]}));
  return true;
}

/* LED presets: device reports slots 1–5 as 0xEA..0xE6; writes go to 0xEE,0xE1..0xE4.
   [hdr 14] [glassTop|base] [pattern|speed] [5 × RGB] [hdr]   pattern: 1 Rotate 2 Fade 3 Disco 4 Blink 5 Static */
const LED_IN  = {0xEA:1, 0xE9:2, 0xE8:3, 0xE7:4, 0xE6:5};
const LED_OUT = {1:0xEE, 2:0xE1, 3:0xE2, 4:0xE3, 5:0xE4};
const LEDS = {};
function decodeLed(b){
  const slot = LED_IN[b[0]];
  if (!slot || b[1]!==0x14 || b.length<20 || b[19]!==b[0]) return false;
  const colors = [0,1,2,3,4].map(i => [b[4+i*3], b[5+i*3], b[6+i*3]]);
  LEDS[slot] = { top:b[2]>>4, base:b[2]&15, pattern:b[3]>>4, speed:b[3]&15, colors };
  const d = store.get(`ledDim.${slot}`, null);
  if (!d || JSON.stringify(dimColors(d.full, d.level)) !== JSON.stringify(colors))
    store.set(`ledDim.${slot}`, { full: colors, level: 10 });   // first seen, or changed by another app
  return true;
}
/* Brightness: the Sport ignores the per-preset brightness bytes and the device-wide brightness
   setting doesn't change the lights, but colors apply live, so dim by scaling the RGB values.
   The undimmed palette is remembered per slot so brightening restores it exactly. */
const dimColors = (full, level) => full.map(c => c.map(v => Math.round(v * Math.pow(level/10, 2))));
const ledDim = slot => store.get(`ledDim.${slot}`, { full: LEDS[slot] ? LEDS[slot].colors : [], level: 10 });
function setLedDim(slot, full, level){
  store.set(`ledDim.${slot}`, { full, level });
  editLed({ colors: dimColors(full, level) });
}
function ledCmd(slot, p){
  const out = LED_OUT[slot];
  return send([out, 0x14, (p.top<<4)|p.base, (p.pattern<<4)|p.speed, ...p.colors.flat(), out]);
}

/* ---------- State ---------- */
let dev = null, chr = null, writeQ = Promise.resolve(), demo = null;
let S = null;              // last decoded status
let S2 = null, c2State = 'disconnected', c2Name = '', c2MaxRem = 0;   // second Carta (see the end of the file)
const PRESETS2 = {};
let mode = 'concentrate';  // UI-selected mode
let pending = null;        // session edits not yet confirmed by device {mode,temp,dur,until}
let ledEditSlot = null;    // LED slot shown in the editor
let ledPendingUntil = 0;   // ignore device LED echoes briefly while the user is editing
let wantConnected = false;
const store = { get(k,d){try{const v=localStorage.getItem('cs.'+k);return v==null?d:JSON.parse(v)}catch{return d}},
                set(k,v){try{localStorage.setItem('cs.'+k,JSON.stringify(v))}catch{}} };
let c2Linked = store.get('c2Linked', true);   // second Carta starts/cancels with the first

/* ---------- Transport ---------- */
const $ = id => document.getElementById(id);

/* Desktop bridge (sport_remote.py): when served by it, Bluetooth goes through a WebSocket
   so the page works in any browser, Firefox included. */
let bridge = null;
// what to call this device in messages ("Connect from this phone" / "this PC")
const DEV_KIND = /iPad/.test(navigator.userAgent) || (/Macintosh/.test(navigator.userAgent) && navigator.maxTouchPoints > 1) ? 'tablet'
  : /Android|iPhone|iPod|Mobile/i.test(navigator.userAgent) ? 'phone' : 'PC';
let guest = null;   // {role, name} when this page joined someone's Carta through an invite link
const onPages = /github\.io$/.test(location.hostname) || !/^https?:$/.test(location.protocol);
(onPages ? Promise.resolve(null) : fetch('/bridge').then(r => r.ok ? r.json() : null).catch(() => null))
  .then(j => { if (j && j.bridge) openBridge(!!j.guest); else if (!navigator.bluetooth) $('bleWarn').classList.remove('hidden'); });

// Guest page: the invite key comes after '#' (never sent to any server), is kept on this phone,
// then removed from the address bar so it isn't shared by accident.
function guestNote(text){
  showConnect(); $('connectNote').textContent = text;
  $('btnConnect').classList.add('hidden'); $('btnDemo').classList.add('hidden');
}
let leaving = false;
function openBridge(asGuest){
  let key = null;
  if (asGuest){
    document.body.classList.add('guest');
    const k = new URLSearchParams(location.hash.slice(1)).get('k');
    if (k){ store.set('guestKey', k); history.replaceState(null, '', location.pathname); }
    key = store.get('guestKey', null);
    $('btnDisconnect').textContent = 'Leave';
    if (!key){ guestNote('This is a shared Sport Remote. Open the invite link the host sent you.'); return; }
    $('connectNote').textContent = 'Joining…';
  }
  const ws = new WebSocket(`${location.protocol==='https:'?'wss':'ws'}://${location.host}/ws`);
  bridge = ws;
  ws.onopen = () => ws.send(JSON.stringify(asGuest ? {type:'auth', key} : {type:'share', action:'status'}));
  ws.onmessage = e => {
    const m = JSON.parse(e.data);
    if (m.type==='frame') onFrame(new Uint8Array(m.data));
    else if (m.type==='frame2') onFrame2(new Uint8Array(m.data));
    else if (m.type==='status2') onStatus2(m);
    else if (m.type==='error2') toast(`Second Carta: ${m.message}`);
    else if (m.type==='error') toast(m.message);
    else if (m.type==='status'){
      const first = bridgeState===null; onBridgeStatus(m);
      if (first && !asGuest && m.state==='disconnected' && store.get('autoConnect', true)) ws.send(JSON.stringify({type:'connect'}));
    }
    else if (m.type==='info'){ Object.assign(INFO, m.data); renderStats(); }
    else if (m.type==='auth'){
      if (!m.ok){ if (/valid/.test(m.message)) store.set('guestKey', null); leaving = true; guestNote(m.message); return; }
      guest = {role: m.role, name: m.name};
      document.body.classList.toggle('watch', m.role==='watch');
      toast(m.role==='watch' ? `Watching as ${m.name}` : `Joined as ${m.name}`);
    }
    else if (m.type==='write'){ if (relayDev) bleWrite(new Uint8Array(m.data)).catch(()=>{}); }
    else if (m.type==='relay'){ if (m.action==='release'){ if (m.message) toast(m.message); else if (relayDev?.gatt?.connected) toast('The host took the Bluetooth link back'); relayStop(); } }
    else if (m.type==='share') renderShare(m);
    else if (m.type==='qr') showQr(m);
    else if (m.type==='guest'){ toast(`${m.name} joined`); notify('Guest joined', `${m.name} joined your Carta`, 'guest'); }
  };
  ws.onclose = () => {
    relayStop();
    setLink(asGuest ? 'Offline' : 'Bridge closed', false);
    if (asGuest){ if (!leaving) guestNote('The host stopped sharing or closed Sport Remote. Reload to try again.'); }
    else {
      toast('Desktop bridge stopped. Reconnecting when it\'s back…');
      // reload once the bridge is running again (e.g. after an update restarted it)
      const wait = setInterval(() => fetch('/bridge', {cache:'no-store'}).then(r => r.ok && (clearInterval(wait), location.reload())).catch(() => {}), 2000);
    }
  };
}
function onBridgeStatus(m){
  const labels = {scanning:'Searching…', connecting:'Connecting…', connected:'Connected', reconnecting:'Reconnecting…', waiting:'Waiting for Carta', disconnected:'Disconnected', error:'Error'};
  const viaMe = m.via && relayDev?.gatt?.connected;
  setLink(m.state==='connected' && m.via ? (viaMe ? `Via this ${DEV_KIND}` : `Via ${m.via}`) : (labels[m.state] || m.state), m.state==='connected');
  $('reclaimRow').classList.toggle('hidden', !(m.state==='connected' && m.via));
  if (m.via) $('viaName').textContent = m.via;
  const prevState = bridgeState;
  bridgeState = m.state;
  const busy = ['scanning','connecting','waiting','reconnecting'].includes(m.state);
  // while the bridge is looking for the Carta, the button stops the search
  $('btnConnect').textContent = busy ? 'Stop searching' : 'Connect';
  $('connectNote').textContent = busy ? (m.message || 'Looking for your Carta… press V 5× to turn it on.') : 'Power on your CARTA Sport (press the V button 5×), keep it close, then connect.';
  if (document.body.classList.contains('guest')){
    // guests can ask the host's PC to connect, but not stop it searching
    $('btnDemo').classList.add('hidden');
    $('btnConnect').classList.toggle('hidden', busy);
    $('connectNote').textContent = busy ? 'Waiting for the host\'s Carta to turn on…' : 'The host\'s Carta isn\'t connected.';
    // out of the PC's range? a guest who can control sessions can carry the link from here
    const canRelay = guest && guest.role==='control' && m.state!=='connected';
    $('btnRelay').textContent = `Connect from this ${DEV_KIND}`;
    $('btnRelay').classList.toggle('hidden', !(canRelay && navigator.bluetooth));
    $('relayNote').classList.toggle('hidden', !canRelay);
    $('relayNote').textContent = navigator.bluetooth
      ? `If the Carta is near you, connect it from this ${DEV_KIND} and the link runs through here for everyone.`
      : (DEV_KIND==='PC' ? 'To connect the Carta from this PC, open the link in Chrome, Edge or Opera.'
                         : `To connect the Carta from this ${DEV_KIND}, open the link in ${/iPhone|iPad|Macintosh/.test(navigator.userAgent) ? 'Bluefy or the Focus V V Browser' : 'Chrome'}.`);
    // the host lost the Carta: bring guests to the screen with the hand-off button
    if (m.state!=='connected' && !relayDev){
      if (prevState==='connected' && canRelay && navigator.bluetooth){
        toast(`The host lost the Carta. Near it? Tap "Connect from this ${DEV_KIND}".`);
        if (navigator.vibrate) navigator.vibrate(200);
      }
      showConnect();
    }
  }
  if (m.state==='connected'){ $('devName').textContent = m.name || 'CARTA SPORT'; showApp(); syncClock(); bridge.send(JSON.stringify({type:'info'})); autoHistory(guest ? 4000 : 2500); }
  if (m.state==='error') toast(m.message);
}

let bridgeState = null;
async function connect(){
  if (bridge){
    const busy = ['scanning','connecting','waiting','reconnecting'].includes(bridgeState);
    bridge.send(JSON.stringify({type: busy ? 'disconnect' : 'connect'})); return;
  }
  if (!navigator.bluetooth){ toast('Bluetooth not available in this browser'); return; }
  try{
    // Same filters as the official app: the Sport advertises Device Information (180A), not its own service
    dev = await navigator.bluetooth.requestDevice({
      filters:[{services:[SVC]},{services:[DEVICE_INFO]}],
      optionalServices:[SVC,'battery_service','device_information','user_data'],
    });
    dev.addEventListener('gattserverdisconnected', onDisconnect);
    wantConnected = true;
    await openGatt();
  }catch(e){ if (e.name!=='NotFoundError') toast('Connect failed: '+e.message); }
}

async function openGatt(){
  setLink('Connecting…', false);
  const server = await dev.gatt.connect();
  const svc = await server.getPrimaryService(SVC);
  chr = await svc.getCharacteristic(WRITE);
  const n = await svc.getCharacteristic(NOTIFY);
  n.addEventListener('characteristicvaluechanged', e => onFrame(new Uint8Array(e.target.value.buffer)));
  await n.startNotifications();
  $('devName').textContent = dev.name || 'CARTA SPORT';
  showApp();
  setLink('Connected', true);
  syncClock();
  readInfoWeb(server);
  autoHistory(2500);
}
// Web Bluetooth path: standard info characteristics (some, like serial, are blocked by browsers)
async function readInfoWeb(server){
  const txt = v => new TextDecoder().decode(v.buffer).replace(/\0/g,'').trim();
  // queued with the writes: Web Bluetooth rejects overlapping GATT operations
  const tryRead = (svc, ch, key) => (writeQ = writeQ.catch(()=>{}).then(async () => {
    try{ const sv = await server.getPrimaryService(svc); INFO[key] = txt(await (await sv.getCharacteristic(ch)).readValue()); }catch{}
  }));
  await tryRead('device_information','model_number_string','model');
  await tryRead('device_information','software_revision_string','firmware');
  await tryRead('device_information','hardware_revision_string','hardware');
  await tryRead('device_information','manufacturer_name_string','manufacturer');
  await tryRead('user_data',0x2A8A,'userSerial');
  await tryRead('user_data',0x2A90,'colorCode');
  renderStats();
}

async function onDisconnect(){
  setLink('Reconnecting…', false);
  for (let i=0; wantConnected && i<6; i++){
    try{ await openGatt(); return; }catch{ await new Promise(r=>setTimeout(r, 1000 + i*1000)); }
  }
  if (wantConnected) setLink('Disconnected', false);
}

function send(bytes){
  const data = new Uint8Array(bytes);
  if (demo) { demo.handle(data); return Promise.resolve(); }
  if (bridge) { bridge.send(JSON.stringify({type:'write', data:[...data]})); return Promise.resolve(); }
  return bleWrite(data);
}
function bleWrite(data){
  if (!chr) { toast('Not connected'); return Promise.reject(new Error('not connected')); }
  // serialize writes: Web Bluetooth rejects overlapping GATT operations
  // Browsers differ: Focus V's V Browser has no chr.properties (the flag sits on the
  // characteristic itself, which the official app also checks), and some Bluefy versions lack
  // writeValueWithoutResponse. Like the official app, pass a plain ArrayBuffer (V Browser can
  // reject typed arrays), and retry a couple of times before reporting a failure.
  const buf = data.buffer.slice(data.byteOffset, data.byteOffset + data.byteLength);
  const noResp = !!(chr.writeWithoutResponse || (chr.properties && chr.properties.writeWithoutResponse));
  const write = useResp => !useResp && noResp && typeof chr.writeValueWithoutResponse === 'function'
    ? chr.writeValueWithoutResponse(buf) : chr.writeValue(buf);
  const wait = ms => new Promise(r => setTimeout(r, ms));
  writeQ = writeQ.catch(()=>{}).then(() => write(false)
    .catch(() => wait(150).then(() => write(true)))
    .catch(() => wait(400).then(() => write(false))));
  return writeQ.catch(e => {
    const why = e && (e.message || e.name) ? `${e.name||''} ${e.message||''}`.trim() : String(e ?? 'no reason given');
    toast(`Write failed (${why}). Try again`); throw e;
  });
}

// The clock sync also makes the device send its session and LED presets
function syncClock(){
  const d = new Date(), y = d.getUTCFullYear();
  send([0xDD,0x0C,hi(y),lo(y),d.getUTCMonth()+1,d.getUTCDate(),d.getUTCHours(),d.getUTCMinutes(),0,0,0,0xDD]);
}

/* ---------- Commands ---------- */
function sessionCmd(action, extra=0, override={}){
  if (!S) return;
  appPickAt = Date.now();
  const unit = S.unit==='C' ? UNIT_C : UNIT_F;
  let fT=S.flowerTemp, cT=S.concTemp, fD=S.flowerDur, cD=S.concDur, fR=S.flowerRank, cR=S.concRank;
  if (override.mode==='flower'){ fT=override.temp; fD=override.dur; fR=matchRank('flower',fT,fD); }
  if (override.mode==='concentrate'){ cT=override.temp; cD=override.dur; cR=matchRank('concentrate',cT,cD); }
  return send([0xCC,0x10,hi(fT),lo(fT),hi(cT),lo(cT),unit,hi(fD),lo(fD),hi(cD),lo(cD),fR,cR,action,extra,0xCC]);
}
// byte 4 is the device-wide light/screen brightness (status byte 13 low nibble). The official app
// forces 8 (or 2 with power saving); we keep whatever is set. Per-preset LED brightness/speed are
// stored by the Sport but have no visible effect.
function settingsCmd({powerOff=false, unit, lock, vibration, powerSave, ledRank, brightness}={}){
  if (!S) return;
  unit = unit ?? S.unit; lock = lock ?? S.locked; vibration = vibration ?? S.vibration;
  powerSave = powerSave ?? S.powerSave; ledRank = ledRank ?? S.ledRank;
  brightness = brightness ?? (S.brightness || 8);
  return send([0x11,0x0C, powerOff?0xAF:0, unit==='C'?UNIT_C:UNIT_F, brightness,
               S.flowerRank, S.concRank, ledRank, lock?0xAF:0, vibration, powerSave?1:0, 0x11]);
}

/* ---------- Helpers ---------- */
const presetsFor = m => (S && PRESETS[m+S.unit]) || [];
const rankOf = m => m==='flower' ? S.flowerRank : S.concRank;
function matchRank(m,temp,dur){ return presetsFor(m).findIndex(p => p.temp===temp && p.dur===dur) + 1; }
// what the device will actually run for a mode: the active preset slot, or the custom slot (rank 0)
function curDevice(m){
  const p = presetsFor(m)[rankOf(m)-1];
  if (p) return {...p};
  return m==='flower' ? {temp:S.flowerTemp,dur:S.flowerDur} : {temp:S.concTemp,dur:S.concDur};
}
function limits(m){
  const L = LIMITS[m], C = S && S.unit==='C';
  return { t: C ? L.tF.map(f2c) : L.tF, d: L.dur };
}
function curSet(m){
  if (pending && pending.mode===m) return pending;
  if (!S) return { temp: limits(m).t[0], dur: limits(m).d[0] };
  return curDevice(m);
}
// Escape text before it goes into HTML. Device names/info can come from a guest's relay or a
// look-alike Bluetooth device, so never trust them.
const esc = t => String(t).replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const rgbHex = c => '#'+c.map(v=>v.toString(16).padStart(2,'0')).join('');
const hexRgb = h => [1,3,5].map(i=>parseInt(h.slice(i,i+2),16));

/* ---------- UI ---------- */
function showApp(){ $('connectView').classList.add('hidden'); $('appView').classList.remove('hidden'); }
function showConnect(){ $('appView').classList.add('hidden'); $('connectView').classList.remove('hidden'); closeSheets(); }
function setLink(t,on){ $('linkTxt').textContent=t; $('linkDot').classList.toggle('on',on); }
let toastT; function toast(m, ms=2600){ const t=$('toast'); t.textContent=m; t.classList.add('show'); clearTimeout(toastT); toastT=setTimeout(()=>t.classList.remove("show"),ms); }
function setHTML(el, html){ if (el.dataset.html !== html){ el.innerHTML = html; el.dataset.html = html; } } // keep taps from landing on a node that was just replaced

function renderControls(){
  const L = limits(mode), v = curSet(mode), u = S ? S.unit : 'F';
  // Lock to the attached atomizer so the wrong mode can't be picked; both unlock when none is attached
  const att = S && S.atomizer!=='none' ? S.atomizer : null;
  document.querySelectorAll('#modeSeg button').forEach(b => {
    b.classList.toggle('sel', b.dataset.mode===mode);
    b.disabled = !!att && b.dataset.mode!==att;
    b.title = b.disabled ? `A ${att} atomizer is attached` : '';
  });
  const tr=$('tRange'), dr=$('dRange');
  tr.min=L.t[0]; tr.max=L.t[1]; dr.min=L.d[0]; dr.max=L.d[1];
  if (document.activeElement!==tr) tr.value=v.temp;
  if (document.activeElement!==dr) dr.value=v.dur;
  $('tVal').textContent = `${v.temp}°`;
  $('dVal').textContent = fmtTime(+v.dur);
  renderPresets(v);
}

/* ---------- Presets ----------
   Tap a tile to use it. "Edit" turns tiles into editors; "Save as preset" appears when the
   current temp/time match no preset and lets you drop them into a slot. Saved to the device. */
let presetMode = 'use';   // 'use' | 'edit' | 'pick'
let peState = null;       // {mode, slot, temp, dur}
const pname = (m,i) => store.get(`pname.${m}.${i}`, '') || `P${i+1}`;
// Preset colors as the Carta shows them (from the official app): 1 blue, 2 yellow, 3 green, 4 purple, 5 red
const PCOL = [null, '#5AC8FA', '#FFCC00', '#34C759', '#AF52DE', '#FF2D55'];
let lastStatusAt = 0;     // when the last status frame arrived
let devPick = null;       // {mode, rank, at}: preset just changed with the button on the Carta
let appPickAt = 0;        // when this app last changed the session settings
// The highlighted preset: what's being edited here, else the slot the device reports
function activeRank(m, v){
  if (pending && pending.mode===m) return matchRank(m, +pending.temp, +pending.dur);
  return rankOf(m) || matchRank(m, +v.temp, +v.dur);
}
function renderPresets(v){
  const list = presetsFor(mode), r = S ? activeRank(mode, v) : 0;
  const flash = devPick && devPick.mode===mode && Date.now()-devPick.at < 1200 ? devPick.rank : 0;
  const tiles = list.length ? list.map((p,i)=>`<button class="${presetMode==='use' && r===i+1?'sel':''}${flash===i+1?' flash':''}" style="--pc:${PCOL[i+1]}" data-p="${i}" aria-label="${esc(pname(mode,i))}: ${p.temp} degrees, ${fmtTime(p.dur)}">
      <span class="pn">${esc(pname(mode,i))}</span><span class="pt">${p.temp}°</span><span class="pd">${fmtTime(p.dur)}</span></button>`).join('')
    : [1,2,3,4,5].map(i=>`<button disabled style="--pc:${PCOL[i]}"><span class="pn">P${i}</span><span class="pt">--</span><span class="pd">--</span></button>`).join('');
  setHTML($('ptiles'), tiles);
  $('ptiles').classList.toggle('editing', presetMode==='edit');
  $('ptiles').classList.toggle('picking', presetMode==='pick');
  const custom = list.length && !r && presetMode==='use';
  $('btnSaveCustom').classList.toggle('hidden', !custom);
  $('pheadLbl').textContent = presetMode==='edit' ? 'Tap a preset to edit' : presetMode==='pick' ? 'Tap a slot to replace' : custom ? 'Custom' : 'Presets';
  $('btnEditPresets').textContent = presetMode==='use' ? '✎ Edit' : presetMode==='edit' ? 'Done' : 'Cancel';
  $('btnEditPresets').classList.toggle('on', presetMode!=='use');
}
// 0x88 (flower) / 0x66 (concentrate): all 5 presets as [tempHi tempLo dur] in the current unit
function writePresets(m, list){
  const hdr = m==='flower' ? 0x88 : 0x66;
  send([hdr, 0x13, ...list.flatMap(p=>[hi(p.temp),lo(p.temp),p.dur]), S.unit==='C'?UNIT_C:UNIT_F, hdr]);
  PRESETS[m+S.unit] = list.map(p=>({...p}));
  delete PRESETS[m+(S.unit==='C'?'F':'C')];   // device recomputes the other unit
  setTimeout(syncClock, 800);                  // ask the device to resend its presets so we show what it stored
}
function savePreset(m, slot, temp, dur){
  const list = presetsFor(m).map(p=>({...p}));
  list[slot] = { temp, dur };
  writePresets(m, list);
  pending = null; edit(temp, dur);             // make it the active preset
  toast(`Saved to ${pname(m,slot)}`);
}
function openPresetEditor(slot){
  const p = presetsFor(mode)[slot]; if (!p) return;
  peState = { mode, slot, temp: p.temp, dur: p.dur };
  $('peTitle').textContent = `${mode==='flower'?'Flower':'Concentrate'} · preset ${slot+1}`;
  $('peName').value = store.get(`pname.${mode}.${slot}`, ''); $('peName').placeholder = `P${slot+1}`;
  renderPresetEditor(); openSheet('presetSheet');
}
function renderPresetEditor(){
  const L = limits(peState.mode), u = S ? S.unit : 'F';
  $('peTR').min=L.t[0]; $('peTR').max=L.t[1]; $('peDR').min=L.d[0]; $('peDR').max=L.d[1];
  $('peTR').value=peState.temp; $('peDR').value=peState.dur;
  $('peT').textContent = `${peState.temp}°${u}`; $('peD').textContent = fmtTime(peState.dur);
}
function peSet(temp, dur){
  const L = limits(peState.mode);
  peState.temp = Math.max(L.t[0], Math.min(L.t[1], Math.round(temp)));
  peState.dur  = Math.max(L.d[0], Math.min(L.d[1], Math.round(dur)));
  renderPresetEditor();
}

function render(){
  if (!S) return;
  const heating = S.remaining>0;
  if (S.atomizer!=='none' && mode!==S.atomizer){ mode = S.atomizer; pending = null; presetMode = 'use'; }  // follow atomizer swaps
  const runMode = S.atomizer==='none' ? mode : S.atomizer;
  const active = curDevice(runMode), tgt = active.temp;
  // Status bytes 6-7 are the live coil reading while heating up; the countdown holds until the
  // target is reached, then runs. (Idle, they hold the last reading, which goes stale.)
  const warming = heating && curve && !curve.done && curve.readyAt==null;
  const shown = heating ? active : curSet(mode);
  document.querySelectorAll('.unit').forEach(e => e.textContent = '°'+S.unit);
  $('liveTemp').textContent = S.temp;
  $('liveChip').classList.toggle('off', !warming);
  const st = $('state');
  st.textContent = warming ? 'Heating' : heating ? 'Ready' : (S.atomizer==='none' ? 'No atomizer' : 'Idle');
  st.className = 'state' + (warming ? ' hot' : heating ? ' ready' : '');
  const hr = heating ? rankOf(runMode) : activeRank(mode, shown);
  setHTML($('setLbl'), (hr && PCOL[hr] ? `<i class="pdot" style="background:${PCOL[hr]}"></i>` : '') + (heating ? 'Target' : 'Set'));
  $('setTemp').textContent = shown.temp;
  $('timeLine').textContent = heating ? `${fmtTime(S.remaining)} left` : fmtTime(+shown.dur);
  renderLastLine(heating);
  renderTimeouts();
  // Keep awake: like the official app's Snooze, re-send the current settings shortly before the
  // Carta's sleep countdown (×2.5 s) runs out
  if (keepAwake && !guest && !demo && S.remaining===0 && S.sleep>0 && S.sleep*2.5 <= 45 && Date.now()-lastSnooze > 20000){
    lastSnooze = Date.now(); settingsCmd({brightness: S.powerSave ? 2 : 8});
  }
  // progress: share of the session elapsed
  const total = (curve && !curve.done && curve.total) || active.dur || 1;
  const frac = warming ? S.temp/tgt : heating ? 1 - S.remaining/total : 0;   // heat-up, then time elapsed
  $('progBar').style.width = (Math.max(0,Math.min(1,frac))*100)+'%';
  $('prog').classList.toggle('hot', !!warming);
  $('factAtom').textContent = S.atomizer==='none' ? 'No atomizer' : (S.atomizer==='flower' ? 'Flower' : 'Concentrate') + ' atomizer';
  $('factStatus').textContent = S.locked ? '🔒 Preset locked · 1 press starts' : S.sleep>0 && S.sleep*2.5<=60 ? `Sleeping in ${Math.round(S.sleep*2.5)}s` : S.charging ? '⚡ Charging' : 'Awake';
  if (S.battery <= 15 && !S.charging && !lowBattWarned){ lowBattWarned = true; notify('Carta battery low', `${S.battery}% left`, 'batt'); }
  if (S.battery > 25 || S.charging) lowBattWarned = false;
  $('bat').textContent = S.battery+'%'; $('batIcon').textContent = S.charging ? '⚡' : '🔋';
  $('setBat').textContent = S.battery+'%' + (S.charging?' · charging':'');
  $('tgLock').classList.toggle('on', S.locked);
  $('tgSave').classList.toggle('on', S.powerSave);
  if (document.activeElement!==$('vibRange')) $('vibRange').value = S.vibration;
  $('vibVal').textContent = S.vibration;
  document.querySelectorAll('#unitSeg button').forEach(b=>b.classList.toggle('sel', b.dataset.u===S.unit));
  $('btnStart').classList.toggle('hidden', heating);
  $('runRow').classList.toggle('hidden', !heating);
  $('btnStart').disabled = S.atomizer==='none';
  $('btnStart').textContent = S.atomizer==='none' ? 'Attach an atomizer' : c2Together() && S2.remaining===0 ? 'Start both' : `Start ${S.atomizer}`;
  renderControls();
  renderLights();
}

function renderLights(){
  if (!S) return;
  setHTML($('ledChips'), [1,2,3,4,5].map(n => {
    const p = LEDS[n], dots = p ? p.colors.map(c=>`<i style="background:${rgbHex(c)}"></i>`).join('') : '';
    return `<button data-led="${n}" class="${S.ledRank===n?'sel':''}">${n}<span class="dots">${dots}</span></button>`;
  }).join(''));
  const slot = ledEditSlot ?? S.ledRank;
  const p = LEDS[slot];
  const dim = p ? ledDim(slot) : null;
  if (dim && document.activeElement!==$('briRange')) $('briRange').value = dim.level;
  $('briVal').textContent = dim ? dim.level : '--';
  const editor = [$('patSeg'), $('briRange')];
  editor.forEach(e => e.closest('.set').style.opacity = p ? 1 : .4);
  $('ledNote').textContent = p ? `Editing preset ${slot}. Changes save to the device.` : 'Waiting for the device to send its light presets…';
  if (!p) return;
  document.querySelectorAll('#patSeg button').forEach(b => b.classList.toggle('sel', +b.dataset.p===p.pattern));
  setHTML($('swatches'), dim.full.map((c,i)=>`<label><input type="color" data-c="${i}" value="${rgbHex(c)}">${i+1}</label>`).join(''));
  // keep swatches in sync without rebuilding while the picker is open
  document.querySelectorAll('#swatches input').forEach((inp,i) => { if (document.activeElement!==inp) inp.value = rgbHex(dim.full[i]); });
}

/* ---------- Session tracking ----------
   Remembers when the current/last session started and ended, for the progress bar and the
   "last session" line (kept across reloads). */
let curve = store.get('lastCurve', null);
let fixing = null;   // early-ready fix in progress
let autoFix = store.get('autoFix', true);   // {start, end, target, unit, mode, dur, total, done}
function recordCurve(){
  const heating = S.remaining > 0, now = Date.now();
  if (heating && (!curve || curve.done)){
    const m = S.atomizer==='none' ? mode : S.atomizer;
    const retry = !!(fixing && now - fixing.at < 8000);
    if (retry) fixing = null;
    curve = { start: now, target: curDevice(m).temp, unit: S.unit, done: false, mode: m, dur: curDevice(m).dur,
              total: S.remaining, startRem: S.remaining, readyAt: null, retry, v: 2, samples: [], diag: diagOn ? [] : null, analytics: [] };
  }
  if (!curve || curve.done) return;
  curve.total = Math.max(curve.total || 0, S.remaining);   // +10 s extends it
  if (heating && curve.readyAt!=null && !curve.warned10 && S.remaining <= 10){ curve.warned10 = true; notify('10 seconds left', `${curve.target}°${curve.unit} session ending`, 'ten'); }
  if (heating){
    const t = (now - curve.start)/1000, last = curve.samples[curve.samples.length-1];
    if (!last || t - last[0] >= 0.3) curve.samples.push([+t.toFixed(1), S.temp]);
  }
  if (heating && curve.readyAt==null){
    if (S.remaining < curve.startRem){
      curve.readyAt = (now - curve.start)/1000;
      if (!(autoFix && !guest && !curve.retry && curve.readyAt <= 2.5)) onReady(curve);
      // Firmware bug: at start the Carta trusts its last saved reading instead of measuring the coil.
      // If that stale value is near the target it calls itself ready at once (countdown starts, ready
      // buzz) while the coil is still cooler. Cancelling makes it take a real reading; restart after.
      if (autoFix && !guest && !curve.retry && curve.readyAt <= 2.5){
        curve.early = true; fixing = { at: now, target: curve.target };
        sessionCmd(ACT_CANCEL, 0);
        toast('Carta skipped heat-up · taking a fresh reading…');
      }
    } else curve.startRem = Math.max(curve.startRem, S.remaining);
  }
  if (!heating){
    curve.done = true; curve.end = now;
    if (curve.early && fixing) setTimeout(() => {
      if (!S || S.remaining > 0) return;
      const hot = S.temp >= fixing.target - (S.unit==='C' ? 6 : 10);
      fixing.at = Date.now();
      sessionCmd(ACT_START, 0);   // same preset/values the device already holds
      toast(hot ? 'Coil really is hot · restarting' : `Coil was ${S.temp}° · restarting for a real heat-up`);
      notify('Skipped heat-up fixed', `The Carta called itself ready too early (coil was ${S.temp}°). Restarted for a real heat-up.`, 'early');
    }, 1300);
    if (curve.diag) saveDiag(curve);
    if (!curve.early && curve.readyAt!=null){ notify('Session finished', `${curve.target}°${curve.unit} · ${fmtTime(Math.round((now-curve.start)/1000))}`, 'done'); noteSessionEnded(curve.start); }
    const { diag, analytics, ...light } = curve;   // keep the stored copy small
    if (!curve.early) store.set('lastCurve', light);
  }
}
/* ---------- Notifications ----------
   Desktop notifications (Notification API; the app window maps them to system notifications).
   Only shown when the app isn't focused, so they don't double up with what's on screen. */
let notifyOn = store.get('notify', false), lowBattWarned = false;
function notify(title, body, tag){
  if (!notifyOn || typeof Notification === 'undefined' || Notification.permission !== 'granted') return;
  if (document.hasFocus() && !document.hidden) return;
  try { new Notification(title, { body, tag: 'carta-'+tag }); } catch {}
}
function onReady(c){
  notify('Ready to hit', `${c.target}°${c.unit} reached in ${fmtTime(Math.round(c.readyAt))}`, 'ready');
  // heat-up log: rate (°/s) from the first reading to the target tracks atomizer health over time
  const from = c.samples.length ? c.samples[0][1] : null;
  if (from!=null && c.readyAt > 1){
    const log = store.get('heatLog', []);
    log.push({ t: c.start, mode: c.mode, unit: c.unit, target: c.target, from, secs: +c.readyAt.toFixed(1) });
    store.set('heatLog', log.slice(-300));
  }
}
$('tgNotify').classList.toggle('on', notifyOn);
$('tgNotify').onclick = async () => {
  if (!notifyOn){
    if (typeof Notification === 'undefined'){ toast('Notifications aren\'t supported here'); return; }
    const perm = Notification.permission === 'granted' ? 'granted' : await Notification.requestPermission();
    if (perm !== 'granted'){ toast('Notifications were blocked'); return; }
  }
  notifyOn = !notifyOn; store.set('notify', notifyOn); $('tgNotify').classList.toggle('on', notifyOn);
  if (notifyOn) toast('You\'ll get a notification when the Carta is ready');
};
$('tgAuto').classList.toggle('on', store.get('autoConnect', true));
$('tgAuto').onclick = () => { const v = !store.get('autoConnect', true); store.set('autoConnect', v); $('tgAuto').classList.toggle('on', v); };

/* ---------- Keyboard shortcuts (remappable, can be turned off) ---------- */
const KEY_ACTIONS = [
  ['start','Start / cancel session',' '], ['add','Add 10 seconds','a'],
  ['p1','Preset 1','1'], ['p2','Preset 2','2'], ['p3','Preset 3','3'], ['p4','Preset 4','4'], ['p5','Preset 5','5'],
  ['tUp','Temperature up','ArrowUp'], ['tDown','Temperature down','ArrowDown'],
  ['dUp','Session longer','ArrowRight'], ['dDown','Session shorter','ArrowLeft'],
  ['lights','Open lights','l'], ['stats','Open stats','s'], ['settings','Open settings',','],
];
let keysOn = store.get('keysOn', true), keyCapture = null;
const keyMap = () => ({ ...Object.fromEntries(KEY_ACTIONS.map(([id,,k])=>[id,k])), ...store.get('keys', {}) });
const normKey = k => k.length === 1 ? k.toLowerCase() : k;
const keyName = k => !k ? 'none' : ({' ':'Space', ArrowUp:'↑', ArrowDown:'↓', ArrowLeft:'←', ArrowRight:'→'})[k] || (k.length===1 ? k.toUpperCase() : k);
function renderKeys(){
  const m = keyMap();
  $('keyList').innerHTML = KEY_ACTIONS.map(([id,label]) =>
    `<span>${label}</span><button class="kbd${keyCapture===id?' capture':''}${m[id]?'':' none'}" data-k="${id}">${keyCapture===id ? 'Press a key…' : esc(keyName(m[id]))}</button>`).join('');
  $('keyList').classList.toggle('off', !keysOn);
  $('tgKeys').classList.toggle('on', keysOn);
}
$('keyList').onclick = e => { const b = e.target.closest('[data-k]'); if (!b) return; keyCapture = keyCapture===b.dataset.k ? null : b.dataset.k; renderKeys(); };
$('tgKeys').onclick = () => { keysOn = !keysOn; store.set('keysOn', keysOn); keyCapture = null; renderKeys(); };
$('btnKeysReset').onclick = () => { store.set('keys', {}); keyCapture = null; renderKeys(); toast('Shortcuts reset'); };
function runKey(id){
  if (!S) return false;
  const v = curSet(mode), step = S.unit==='C' ? 1 : 5;
  switch (id){
    case 'start': S.remaining > 0 ? $('btnCancel').click() : $('btnStart').click(); break;
    case 'add': if (S.remaining > 0) $('btnAdd').click(); break;
    case 'tUp': edit(+v.temp + step, v.dur); break;
    case 'tDown': edit(+v.temp - step, v.dur); break;
    case 'dUp': edit(v.temp, +v.dur + 5); break;
    case 'dDown': edit(v.temp, +v.dur - 5); break;
    case 'lights': $('btnLights').click(); break;
    case 'stats': $('btnStats').click(); break;
    case 'settings': $('btnSettings').click(); break;
    default: { const i = /^p(\d)$/.exec(id); if (i){ const p = presetsFor(mode)[+i[1]-1]; if (p) edit(p.temp, p.dur); } }
  }
  return true;
}
document.addEventListener('keydown', e => {
  if (keyCapture){   // assigning a new key
    e.preventDefault();
    if (e.key !== 'Escape'){
      const k = (e.key==='Backspace' || e.key==='Delete') ? '' : normKey(e.key), keys = store.get('keys', {}), m = keyMap();
      if (k) for (const [id] of KEY_ACTIONS) if (id!==keyCapture && m[id]===k){ keys[id] = ''; toast(`${keyName(k)} moved from "${KEY_ACTIONS.find(a=>a[0]===id)[1]}"`); }
      keys[keyCapture] = k; store.set('keys', keys);
    }
    keyCapture = null; renderKeys(); return;
  }
  if (e.key === 'Escape'){ closeSheets(); return; }
  if (!keysOn || e.ctrlKey || e.metaKey || e.altKey || e.repeat && !/^Arrow/.test(e.key)) return;
  if (e.target.closest && e.target.closest('input, textarea, select, [contenteditable]')) return;
  if (document.querySelector('.sheet.show') || $('appView').classList.contains('hidden')) return;
  const k = normKey(e.key), m = keyMap(), id = Object.keys(m).find(a => m[a] && m[a] === k);
  if (id && runKey(id)) e.preventDefault();
});
// mouse clicks shouldn't leave focus on a button (Space would then also "press" it)
document.addEventListener('click', e => { const b = e.target.closest('button'); if (b && e.detail > 0) b.blur(); });
renderKeys();

/* Heating curve: live coil readings during heat-up (orange), then the held target once the
   Carta is ready (teal), with a marker where the countdown started. Last session stays dimmed. */
let hoverT = null;
const CPAD = { l: 34, r: 6, t: 6, b: 14 };
function curveSpan(c){
  const last = c.samples[c.samples.length-1][0];
  if (c.done) return Math.max(last, 5);
  // expected end: heat-up so far + remaining countdown (countdown holds until ready)
  return Math.max(last + (S ? S.remaining : 0), 20);
}
function drawCurve(){
  const svg = $('curve'), c = curve;
  const ok = c && c.v===2 && c.samples && c.samples.length > 1 && (!S || c.unit===S.unit);
  svg.classList.toggle('hidden', !ok);
  if (!ok){ $('curveTip').textContent = ''; return; }
  svg.classList.toggle('past', !!c.done);
  const W = svg.clientWidth || 300, H = svg.clientHeight || 84, base = H - CPAD.b, pts = c.samples;
  const tMax = curveSpan(c), vals = pts.map(p=>p[1]);
  const lo = Math.min(...vals, c.target), hiV = Math.max(...vals, c.target);
  const span = Math.max(hiV - lo, 20), yLo = lo - span*0.06, yHi = hiV + span*0.12;
  const X = t => CPAD.l + (W-CPAD.l-CPAD.r) * Math.min(t, tMax) / tMax;
  const Y = v => CPAD.t + (base-CPAD.t) * (1 - (v - yLo)/(yHi - yLo));
  const path = arr => arr.map((p,i)=>`${i?'L':'M'}${X(p[0]).toFixed(1)},${Y(p[1]).toFixed(1)}`).join('');
  const r = c.readyAt, warm = r==null ? pts : pts.filter(p=>p[0] <= r), held = r==null ? [] : pts.filter(p=>p[0] >= r);
  if (r!=null && warm.length && held.length) held.unshift(warm[warm.length-1]);
  let out = `<line class="grid" x1="${CPAD.l}" x2="${W-CPAD.r}" y1="${base}" y2="${base}"/>
    <line class="tgt" x1="${CPAD.l}" x2="${W-CPAD.r}" y1="${Y(c.target)}" y2="${Y(c.target)}"/>
    <text class="axis" x="${CPAD.l-5}" y="${Y(c.target)+3}" text-anchor="end">${c.target}°</text>
    <text class="axis" x="${CPAD.l-5}" y="${Math.min(base-2, Y(vals[0])+3)}" text-anchor="end">${vals[0]}°</text>
    <text class="axis" x="${CPAD.l}" y="${H-2}">0:00</text>
    <text class="axis" x="${W-CPAD.r}" y="${H-2}" text-anchor="end">${fmtTime(Math.round(tMax))}</text>
    <path class="heat" d="${path(warm)}"/>${held.length > 1 ? `<path class="line" d="${path(held)}"/>` : ''}`;
  if (r!=null) out += `<line class="rdy" x1="${X(r)}" x2="${X(r)}" y1="${CPAD.t}" y2="${base}"/><circle class="mark" cx="${X(r)}" cy="${Y(c.target)}" r="4"/>`;
  let tip = '';
  if (hoverT!=null){
    const p = pts.reduce((a,b)=>Math.abs(b[0]-hoverT)<Math.abs(a[0]-hoverT)?b:a);
    out += `<line class="xh" x1="${X(p[0])}" x2="${X(p[0])}" y1="${CPAD.t}" y2="${base}"/><circle class="mark" cx="${X(p[0])}" cy="${Y(p[1])}" r="4"/>`;
    tip = `<b>${p[1]}°</b> at ${fmtTime(Math.round(p[0]))}`;
  }
  svg.innerHTML = out;
  $('curveTip').innerHTML = tip || (r!=null ? `heat-up <b>${fmtTime(Math.round(r))}</b>` : '');
}
function curveHover(e){
  if (!curve || curve.v!==2 || !curve.samples || curve.samples.length<2) return;
  const rc = $('curve').getBoundingClientRect(), tMax = curveSpan(curve);
  hoverT = Math.max(0, Math.min(tMax, (e.clientX - rc.left - CPAD.l) / (rc.width - CPAD.l - CPAD.r) * tMax));
  drawCurve();
}
$('curve').addEventListener('pointermove', curveHover);
$('curve').addEventListener('pointerdown', curveHover);
$('curve').addEventListener('pointerleave', () => { hoverT = null; drawCurve(); });
window.addEventListener('resize', () => S && drawCurve());

function ago(ms){
  const m = Math.round(ms/60000);
  return m < 1 ? 'just now' : m < 60 ? `${m} min ago` : m < 1440 ? `${Math.round(m/60)} h ago` : `${Math.round(m/1440)} d ago`;
}
function renderLastLine(heating){
  drawCurve();
  const c = curve, el = $('lastLine');
  if (heating && c && !c.done && c.readyAt==null){ el.innerHTML = `Heating for ${fmtTime(Math.round((Date.now()-c.start)/1000))} · to <b>${c.target}°</b>`; return; }
  if (heating && c && !c.done){ el.innerHTML = `Started ${ago(Date.now()-c.start)} · ends in <b>${fmtTime(S.remaining)}</b>`; return; }
  if (c && c.done && c.end){
    el.innerHTML = `Last session <b>${c.target}°${c.unit}</b> · ${fmtTime(Math.round((c.end-c.start)/1000))} · ${ago(Date.now()-c.end)}`; return;
  }
  el.textContent = 'No sessions yet';
}

/* ---------- Diagnostics ----------
   When enabled, every frame received during a session is kept (with its time offset) along with
   the decoded analytics stream, so odd sessions can be inspected or shared. Last 10 are kept. */
let diagOn = store.get('diag', false);
function saveDiag(c){
  const list = store.get('diagSessions', []);
  list.push({ start: new Date(c.start).toISOString(), mode: c.mode, target: c.target, unit: c.unit, durationSet: c.dur,
              analytics: c.analytics, frames: c.diag });
  store.set('diagSessions', list.slice(-10));
  renderDiagCount();
}
function renderDiagCount(){ $('diagCount').textContent = `(${store.get('diagSessions', []).length} sessions)`; }
$('tgDiag').onclick = () => { diagOn = !diagOn; store.set('diag', diagOn); $('tgDiag').classList.toggle('on', diagOn);
  toast(diagOn ? 'Diagnostics will be recorded during sessions' : 'Diagnostics recording off'); };
$('btnDiagExport').onclick = () => {
  const list = store.get('diagSessions', []);
  if (!list.length){ toast('No diagnostics recorded yet'); return; }
  const blob = new Blob([JSON.stringify({ device: INFO, stats: STATS, sessions: list }, null, 1)], {type:'application/json'});
  const a = document.createElement('a'); a.href = URL.createObjectURL(blob);
  a.download = `carta-diagnostics-${new Date().toISOString().slice(0,10)}.json`; a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 2000);
};
$('tgDiag').classList.toggle('on', diagOn); renderDiagCount();
$('tgAutoFix').classList.toggle('on', autoFix);
$('tgAutoFix').onclick = () => { autoFix = !autoFix; store.set('autoFix', autoFix); $('tgAutoFix').classList.toggle('on', autoFix); };

/* ---------- Device stats, session log, calibration ---------- */
const STATS = {};   // counts, ohms, timeouts
const INFO = {};    // model, firmware, serial...
const LOGS = new Map();  // session log index -> entry
let logWant = 0, logT = null;
const u16 = (b,i) => (b[i]<<8)|b[i+1];
function decodeExtra(b){
  // 0xAA: session counters  flower, conc, then today/week/month for each
  if (b[0]===0xAA && b[1]===0x13 && b[18]===0xAA){
    const prevTotal = (STATS.flower||0) + (STATS.conc||0), total = u16(b,2) + u16(b,4);
    if (prevTotal && total > prevTotal){ lastNewLog = { index: total, at: Date.now() }; if (pendingClockRef) setClockRef(total, pendingClockRef.real); }
    Object.assign(STATS, { flower:u16(b,2), conc:u16(b,4), flowerToday:u16(b,6), concToday:u16(b,8),
      flowerWeek:u16(b,10), concWeek:u16(b,12), flowerMonth:u16(b,14), concMonth:u16(b,16) });
    if (historyWaiting) requestHistory();
    return true;
  }
  if (b[0]===0xCE && b[1]===7 && b[6]===0xCE){ STATS.flowerOhms=u16(b,2); STATS.concOhms=u16(b,4);
    return true; }   // atomizer resistance (mΩ)
  if (b[0]===0xD2 && b[1]===7 && b[6]===0xD2){ STATS.ledTimeout=u16(b,2); STATS.autoOff=u16(b,4); renderTimeouts(); return true; }    // seconds
  // 0xFC: one session-log entry; 0xFF: empty slot
  if (b[0]===0xFC && b.length>=18 && b[17]===0xFC){
    const k = b[6].toString(16).toUpperCase().padStart(2,'0');
    LOGS.set(u16(b,2), { index:u16(b,2), mode: k[0]==='A' ? 'flower' : 'concentrate', preset:+k[1]||0,
      when: Date.UTC(u16(b,7), b[9]-1, b[10], b[11], b[12]), dur:b[13], temp:u16(b,14), unit: b[16]===UNIT_C?'C':'F' });
    logProgress(); return true;
  }
  if (b[0]===0xFF && b[5]===0xFF){ LOGS.set(u16(b,2), null); logProgress(); return true; }
  // 0xDD from the device: real-time session analytics (temperature, TCR estimate, power, set-temp-reached)
  if (b[0]===0xDD && b.length>=17 && b[1]===0){
    if (curve && !curve.done) curve.analytics.push({ t: +((Date.now()-curve.start)/1000).toFixed(1), reached: b[2], temp:u16(b,3), tcr:u16(b,5), power:u16(b,7) });
    return true;
  }
  return false;
}
// The session counters (0xAA) are only sent after a clock sync, so refresh them first;
// otherwise sessions since connecting would be cut off.
let historyWaiting = null;
function loadHistory(){
  if (!S) return;
  $('btnHistory').textContent = 'Loading…'; $('btnHistory').disabled = true;
  historyWaiting = setTimeout(requestHistory, 3000);   // fall back to the counts we have
  syncClock();
}
function requestHistory(older){
  clearTimeout(historyWaiting); historyWaiting = null;
  const total = (STATS.flower||0) + (STATS.conc||0);
  if (!total){ toast('No sessions logged yet'); finishHistory(); return; }
  let from, to;
  if (older){ const min = Math.min(...LOGS.keys()); to = min-1; from = Math.max(1, min-100); if (to < 1){ toast('That\'s everything'); return; } }
  else { to = total; from = Math.max(1, total-99); LOGS.clear(); }
  logWant = LOGS.size + (to-from+1);
  $('btnHistory').textContent = 'Loading…'; $('btnHistory').disabled = true;
  // 0xFA = read log entries [from..to]. (0xFD would mark them as synced; never sent, so the official app still earns XP.)
  clearTimeout(logT); logT = setTimeout(finishHistory, 8000);   // set before sending: replies may arrive synchronously
  send([0xFA,7,hi(from),lo(from),hi(to),lo(to),0xFA]);
}
function logProgress(){
  if (!logWant) return;
  $('btnHistory').textContent = `Loading… ${LOGS.size}/${logWant}`;
  clearTimeout(logT); logT = setTimeout(finishHistory, LOGS.size >= logWant ? 50 : 1500);
}
function finishHistory(){
  logWant = 0; $('btnHistory').disabled = false; $('btnHistory').textContent = 'Reload sessions';
  renderHistory();
}
/* Clock correction: when a session watched live shows up in the device log, the difference between
   when it really started and the device's timestamp is the Carta's clock error. If it's more than a
   few minutes, history times are shifted by it. */
let pendingClockRef = null, lastNewLog = null;
function noteSessionEnded(real){
  autoHistory(4000);
  if (lastNewLog && Date.now() - lastNewLog.at < 5000) setClockRef(lastNewLog.index, real);
  else pendingClockRef = { real };
}
function setClockRef(index, real){ pendingClockRef = null; store.set('clockRef', { index, real }); }
function clockOffset(){
  const ref = store.get('clockRef', null), e = ref && LOGS.get(ref.index);
  if (e){ const off = ref.real - e.when; store.set('clockOff', Math.abs(off) > 180000 ? off : 0); }
  return store.get('clockOff', 0);
}
function fmtOffset(ms){ const m = Math.round(Math.abs(ms)/60000), h = Math.floor(m/60); return `${ms<0?'−':'+'}${h ? h+'h ' : ''}${m%60}m`; }
function renderHistory(){
  const off = clockOffset();
  const logs = [...LOGS.values()].filter(Boolean).map(l => ({...l, when: l.when + off})).sort((a,b)=>b.when-a.when);
  if (!logs.length){ toast('The device didn\'t return any sessions'); return; }
  $('histBox').classList.remove('hidden');
  const now = Date.now(), day = 864e5, midnight = new Date().setHours(0,0,0,0);
  $('hToday').textContent = logs.filter(l=>l.when>=midnight).length;
  $('hWeek').textContent  = logs.filter(l=>now-l.when < 7*day).length;
  $('hMonth').textContent = logs.filter(l=>now-l.when < 30*day).length;
  const avg = a => a.length ? Math.round(a.reduce((x,y)=>x+y,0)/a.length) : '--';
  const conc = logs.filter(l=>l.mode==='concentrate'), fl = logs.filter(l=>l.mode==='flower');
  const fav = {}; logs.forEach(l => { const k = l.preset ? `P${l.preset} (${l.mode==='flower'?'flower':'conc.'})` : 'Custom'; fav[k]=(fav[k]||0)+1; });
  const favTop = Object.entries(fav).sort((a,b)=>b[1]-a[1])[0];
  // day streaks: consecutive days with at least one session (from the loaded sessions)
  const dayN = t => Math.floor((new Date(t).setHours(0,0,0,0) - midnight) / day);   // 0 today, -1 yesterday…
  const active = new Set(logs.map(l => Math.round(dayN(l.when))));
  let cur = 0; for (let d = active.has(0) ? 0 : -1; active.has(d); d--) cur++;
  let best = 0, run = 0; [...active].sort((a,b)=>a-b).forEach((d,i,a) => { run = i && d===a[i-1]+1 ? run+1 : 1; best = Math.max(best, run); });
  const span = Math.min(30, 1 - Math.round(dayN(logs[logs.length-1].when)));
  const consistency = Math.round(100 * [...active].filter(d => d > -span).length / span);
  $('hSummary').innerHTML = [
    ['Loaded', `${logs.length} most recent`],
    ['Day streak', `${cur} day${cur===1?'':'s'} · best ${best}`],
    ['Consistency', `${consistency}% of the last ${span} day${span===1?'':'s'}`],
    conc.length && ['Avg concentrate', `${avg(conc.map(l=>l.temp))}°${conc[0].unit} · ${fmtTime(avg(conc.map(l=>l.dur)))}`],
    fl.length && ['Avg flower', `${avg(fl.map(l=>l.temp))}°${fl[0].unit} · ${fmtTime(avg(fl.map(l=>l.dur)))}`],
    ['Most used', favTop ? `${favTop[0]} · ${favTop[1]}×` : '--'],
    off && ['Clock fix', `times shifted ${fmtOffset(off)} (the Carta's clock is off)`],
  ].filter(Boolean).map(([k,v])=>`<span>${k}</span><span>${v}</span>`).join('');
  // sessions per day, last 14 days
  const days = [...Array(14)].map((_,i) => { const d0 = midnight - (13-i)*day; return { d0, n: logs.filter(l=>l.when>=d0 && l.when<d0+day).length }; });
  const svg = $('hBars'), W = svg.clientWidth || 320, H = 84, padB = 14, max = Math.max(1, ...days.map(d=>d.n));
  const bw = W/14, fmtD = t => new Date(t).toLocaleDateString(undefined,{month:'short',day:'numeric'});
  svg.innerHTML = days.map((d,i) => {
    const h = d.n ? Math.max(4, (H-padB-14)*d.n/max) : 2, x = i*bw + 2, y = H-padB-h;
    return `<rect class="${d.n?'':'zero'}" x="${x}" y="${y}" width="${bw-4}" height="${h}" rx="3"><title>${fmtD(d.d0)}: ${d.n} session${d.n===1?'':'s'}</title></rect>`
      + (d.n===max && d.n ? `<text x="${x+(bw-4)/2}" y="${y-3}" text-anchor="middle">${d.n}</text>` : '');
  }).join('') + `<text x="2" y="${H-2}">${fmtD(days[0].d0)}</text><text x="${W-2}" y="${H-2}" text-anchor="end">Today</text>`;
  // sessions by hour of day
  const hours = [...Array(24)].map((_,h) => logs.filter(l => new Date(l.when).getHours()===h).length);
  const hs = $('hHours'), HW = hs.clientWidth || 320, hmax = Math.max(1, ...hours), hb = HW/24;
  const hl = h => h===0 ? '12a' : h<12 ? h+'a' : h===12 ? '12p' : (h-12)+'p';
  hs.innerHTML = hours.map((n,h) => { const bh = n ? Math.max(4,(H-padB-14)*n/hmax) : 2, x = h*hb+1, y = H-padB-bh;
      return `<rect class="${n?'':'zero'}" x="${x}" y="${y}" width="${Math.max(2,hb-2)}" height="${bh}" rx="2"><title>${hl(h)}–${hl((h+1)%24)}: ${n} session${n===1?'':'s'}</title></rect>`; }).join('')
    + [0,6,12,18].map(h => `<text x="${h*hb+1}" y="${H-2}">${hl(h)}</text>`).join('');
  historyRows = logs;
  $('hList').innerHTML = logs.map(l => `<div><span>${new Date(l.when).toLocaleString(undefined,{month:'short',day:'numeric',hour:'numeric',minute:'2-digit'})}</span>`
    + `<span>${l.mode==='flower'?'🌿':'💧'} ${l.preset?'P'+l.preset:'Custom'}</span><span>${l.temp}°${l.unit} · ${fmtTime(l.dur)}</span></div>`).join('');
}
let historyRows = [];
$('btnOlder').onclick = () => { if (!S || !LOGS.size) return; $('btnHistory').disabled = true; requestHistory(true); };
$('btnCsv').onclick = () => {
  if (!historyRows.length){ toast('Load the history first'); return; }
  const rows = [['index','date','time','mode','preset','temperature','unit','duration_s']].concat(historyRows.map(l => {
    const d = new Date(l.when), pad = n => String(n).padStart(2,'0');
    return [l.index, `${d.getFullYear()}-${pad(d.getMonth()+1)}-${pad(d.getDate())}`, `${pad(d.getHours())}:${pad(d.getMinutes())}`, l.mode, l.preset ? 'P'+l.preset : 'custom', l.temp, l.unit, l.dur];
  }));
  const a = document.createElement('a');
  a.href = URL.createObjectURL(new Blob([rows.map(r=>r.join(',')).join('\n')], {type:'text/csv'}));
  a.download = `carta-sessions-${new Date().toISOString().slice(0,10)}.csv`; a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 2000);
};
/* Heat-up speed per session (°/s from the first reading to the target). Normalises warm vs cold
   starts; a sustained drop suggests dirty contacts or a worn atomizer. */
function renderHeat(){
  const unit = S ? S.unit : 'F', log = store.get('heatLog', []).filter(h => h.unit===unit && h.target > h.from + 20).slice(-30);
  const svg = $('heatChart'), W = svg.clientWidth || 320, H = 84, padB = 14, padT = 14;
  if (log.length < 2){ svg.innerHTML = `<text x="${W/2}" y="${H/2}" text-anchor="middle">Heat-ups are logged from each session; ${log.length} so far</text>`; $('heatNote').textContent = ''; return; }
  const rate = h => (h.target - h.from) / h.secs, rs = log.map(rate), max = Math.max(...rs) * 1.15;
  const X = i => 8 + (W-16) * (log.length===1 ? .5 : i/(log.length-1)), Y = v => padT + (H-padB-padT) * (1 - v/max);
  const avg = rs.reduce((a,b)=>a+b,0)/rs.length, u = '°'+unit;
  svg.innerHTML = `<line class="avg" x1="0" x2="${W}" y1="${Y(avg)}" y2="${Y(avg)}"/><text x="${W-2}" y="${Y(avg)-4}" text-anchor="end">avg ${avg.toFixed(1)}${u}/s</text>`
    + `<path class="trend" d="${rs.map((r,i)=>`${i?'L':'M'}${X(i).toFixed(1)},${Y(r).toFixed(1)}`).join('')}"/>`
    + log.map((h,i)=>`<circle class="dot" cx="${X(i)}" cy="${Y(rs[i])}" r="4"><title>${new Date(h.t).toLocaleString(undefined,{month:'short',day:'numeric',hour:'numeric',minute:'2-digit'})}: ${h.from}→${h.target}${u} in ${h.secs}s (${rs[i].toFixed(1)}${u}/s)</title></circle>`).join('')
    + `<text x="2" y="${H-2}">older</text><text x="${W-2}" y="${H-2}" text-anchor="end">latest</text>`;
  let note = `Heating at ${avg.toFixed(1)}${u}/s on average over ${log.length} sessions.`;
  if (log.length >= 8){
    const recent = rs.slice(-5).reduce((a,b)=>a+b,0)/5, before = rs.slice(0,-5).reduce((a,b)=>a+b,0)/(rs.length-5), ch = (recent-before)/before;
    note += ch < -0.15 ? ` Recent heat-ups are ${Math.round(-ch*100)}% slower than before. The atomizer contacts may need cleaning.` : ' Steady.';
  }
  $('heatNote').textContent = note;
}
function renderStats(){
  renderHeat();
  const has = v => v!=null && v!=='';
  if (has(STATS.conc)){
    $('stLife').textContent = (STATS.conc + STATS.flower).toLocaleString();
    $('stConc').textContent = STATS.conc.toLocaleString(); $('stFlower').textContent = STATS.flower.toLocaleString();
  }
  const ohm = v => has(v) ? (v/1000).toFixed(3)+' Ω' : '--';
  const mins = v => has(v) ? (v>=60 ? `${Math.round(v/60)} min` : `${v} s`) : '--';
  const rows = [
    ['Name', $('devName').textContent], ['Model', INFO.model], ['Color code', INFO.colorCode],
    ['Serial', INFO.serial || INFO.userSerial], ['Firmware', INFO.firmware], ['Hardware', INFO.hardware],
    ['Battery', S ? S.battery+'%' : null],
    ['Concentrate atomizer', ohm(STATS.concOhms)], ['Flower atomizer', ohm(STATS.flowerOhms)],
    ['Lights auto-off', mins(STATS.ledTimeout)], ['Device auto-off', mins(STATS.autoOff)],
  ].filter(([,v]) => has(v));
  $('devKv').innerHTML = rows.map(([k,v])=>`<span>${esc(k)}</span><span>${esc(v)}</span>`).join('');
}
$('btnHistory').onclick = loadHistory;
$('btnStats').onclick = () => { renderStats(); openSheet('statsSheet'); };
const wideMQ = matchMedia('(min-width:960px) and (min-height:560px)');
const isWide = () => wideMQ.matches;
function placeStats(){
  const body = $('statsBody');
  if (isWide()){ if (body.parentElement.id !== 'side'){ closeSheets(); $('side').appendChild(body); } }
  else if (body.parentElement.id !== 'statsSheet') $('statsSheet').appendChild(body);
  if (S) renderStats();
  if (LOGS.size) renderHistory();
}
wideMQ.addEventListener('change', placeStats); placeStats();
// charts are drawn to the panel's width; redraw when it changes (scrollbar appearing, window resize)
let statsRO; new ResizeObserver(() => { clearTimeout(statsRO); statsRO = setTimeout(() => { renderHeat(); if (LOGS.size) renderHistory(); }, 120); }).observe($('statsBody'));
// on wide screens the history is always visible, so load it on connect and after each session
let autoHistT;
function autoHistory(delay){ if (!isWide()) return; clearTimeout(autoHistT); autoHistT = setTimeout(() => { if (S && !logWant && !historyWaiting) loadHistory(); }, delay); }


let firstFrame = true;
function onFrame(b){
  if (diagOn && curve && !curve.done && curve.diag) curve.diag.push([Date.now()-curve.start, [...b].map(x=>x.toString(16).padStart(2,'0')).join('')]);
  if (decodePresets(b)){ if (S) render(); return; }
  if (decodeExtra(b)){ if (isWide() || $('statsSheet').classList.contains('show')) renderStats(); return; }
  if (LED_IN[b[0]]){ if (Date.now() > ledPendingUntil || !LEDS[LED_IN[b[0]]]) decodeLed(b); renderLights(); return; }
  const s = decodeStatus(b);
  if (!s) return;
  lastStatusAt = Date.now();
  const unitChanged = S && S.unit!==s.unit;
  // preset changed on the Carta itself (its V button), not by this app: follow it and point it out
  if (S && !firstFrame && Date.now()-appPickAt > 3000){
    const m = s.flowerRank!==S.flowerRank ? 'flower' : s.concRank!==S.concRank ? 'concentrate' : null;
    if (m){
      const rank = m==='flower' ? s.flowerRank : s.concRank;
      pending = null; presetMode = 'use';
      if (rank){ devPick = {mode:m, rank, at:Date.now()}; setTimeout(() => S && render(), 1300); }
    }
  }
  S = s;
  if (firstFrame || unitChanged){ setTimeout(renderStats, 0); firstFrame=false; if (s.atomizer!=='none') mode=s.atomizer; pending=null; }
  recordCurve();
  // drop local edits once the device reflects them (or after a timeout)
  if (pending){
    const dv = curDevice(pending.mode);
    if ((dv.temp===pending.temp && dv.dur===pending.dur) || Date.now()>pending.until) pending=null;
  }
  render();
}

/* session edits: update locally at once, push to device (debounced) so its screen matches */
let pushT;
function edit(temp, dur){
  const L = limits(mode);
  temp = Math.max(L.t[0], Math.min(L.t[1], Math.round(temp)));
  dur  = Math.max(L.d[0], Math.min(L.d[1], Math.round(dur)));
  pending = { mode, temp, dur, until: Date.now()+4000 };
  render();
  clearTimeout(pushT);
  pushT = setTimeout(()=>{ if (S && S.remaining===0) sessionCmd(ACT_SET,0,pending); }, 350);
}

/* LED edits: apply locally, write the slot after a short pause */
let ledT;
function editLed(change){
  const slot = ledEditSlot ?? S.ledRank, p = LEDS[slot];
  if (!p) return;
  Object.assign(p, change);
  ledPendingUntil = Date.now() + 2500;
  renderLights();
  clearTimeout(ledT); clearTimeout(ledRefreshT);
  ledT = setTimeout(() => ledCmd(slot, p), 300);
  // The Carta stores brightness/speed/animation but only applies them when a light preset is
  // selected (colors apply live). Re-select it, via a neighbouring slot so the change registers.
  if ('pattern' in change && S.ledRank === slot){
    const other = slot === 5 ? 4 : slot + 1;
    ledRefreshT = setTimeout(() => {
      settingsCmd({ledRank: other});
      setTimeout(() => settingsCmd({ledRank: slot}), 350);
    }, 700);
  }
}
let ledRefreshT;

/* ---------- Sheets ---------- */
function openSheet(id){ closeSheets(); $(id).classList.add('show'); $('scrim').classList.add('show'); }
function closeSheets(){ document.querySelectorAll('.sheet').forEach(s=>s.classList.remove('show')); $('scrim').classList.remove('show'); }
$('btnLights').onclick = () => { ledEditSlot = null; renderLights(); openSheet('lightsSheet'); };
$('btnSettings').onclick = () => { openSheet('settingsSheet'); if (bridge && !guest && !demo) shareSend({action:'status'}); };
$('scrim').onclick = closeSheets;
document.querySelectorAll('[data-close]').forEach(b => b.onclick = closeSheets);


/* ---------- Wire up ---------- */
$('btnConnect').onclick = connect;
$('btnDemo').onclick = () => { demo = new Demo(); showApp(); setLink('Demo', true); $('devName').textContent='DEMO'; syncClock(); autoHistory(1200); };
document.querySelectorAll('#modeSeg button').forEach(b => b.onclick = () => { mode=b.dataset.mode; pending=null; presetMode='use'; render(); });
$('tRange').oninput = e => edit(+e.target.value, curSet(mode).dur);
$('dRange').oninput = e => edit(curSet(mode).temp, +e.target.value);
document.querySelectorAll('[data-step]').forEach(b => {
  let rep;
  const fire = () => { const v=curSet(mode), d=+b.dataset.d;
    b.dataset.step==='t' ? edit(+v.temp + d*(S&&S.unit==='C'?1:5), v.dur) : edit(v.temp, +v.dur + d*5); };
  b.addEventListener('pointerdown', () => { fire(); rep=setTimeout(function r(){ fire(); rep=setTimeout(r,90); },400); });
  ['pointerup','pointerleave','pointercancel'].forEach(ev=>b.addEventListener(ev,()=>clearTimeout(rep)));
});
$('ptiles').onclick = e => {
  const t = e.target.closest('button[data-p]'); if (!t || !S) return;
  const i = +t.dataset.p, p = presetsFor(mode)[i];
  if (presetMode==='edit'){ openPresetEditor(i); return; }
  if (presetMode==='pick'){
    const v = curSet(mode);
    if (!confirm(`Replace ${pname(mode,i)} (${p.temp}° · ${fmtTime(p.dur)}) with ${v.temp}° · ${fmtTime(+v.dur)}?`)) return;
    presetMode = 'use'; savePreset(mode, i, +v.temp, +v.dur); return;
  }
  edit(p.temp, p.dur);
};
$('btnEditPresets').onclick = () => { presetMode = presetMode==='use' ? 'edit' : 'use'; renderControls(); };
$('btnSaveCustom').onclick = () => { presetMode = 'pick'; renderControls(); };
document.querySelectorAll('[data-pe]').forEach(b => {
  let rep;
  const fire = () => { const d=+b.dataset.d;
    b.dataset.pe==='t' ? peSet(peState.temp + d*(S&&S.unit==='C'?1:5), peState.dur) : peSet(peState.temp, peState.dur + d*5); };
  b.addEventListener('pointerdown', () => { fire(); rep=setTimeout(function r(){ fire(); rep=setTimeout(r,90); },400); });
  ['pointerup','pointerleave','pointercancel'].forEach(ev=>b.addEventListener(ev,()=>clearTimeout(rep)));
});
$('peTR').oninput = e => peSet(+e.target.value, peState.dur);
$('peDR').oninput = e => peSet(peState.temp, +e.target.value);
$('peSave').onclick = () => {
  const { mode: m, slot, temp, dur } = peState;
  const name = $('peName').value.trim();
  name ? store.set(`pname.${m}.${slot}`, name) : (()=>{ try{ localStorage.removeItem(`cs.pname.${m}.${slot}`) }catch{} })();
  closeSheets(); presetMode = 'use';
  savePreset(m, slot, temp, dur);
};
$('btnStart').onclick = () => {
  if (!S) return;
  if (S.atomizer!==mode){ toast(`Device has a ${S.atomizer} atomizer attached`); mode=S.atomizer; render(); return; }
  const v = curSet(mode);
  sessionCmd(ACT_START, 0, {mode, temp:+v.temp, dur:+v.dur});
  if (c2Together()) c2Start();
  navigator.vibrate?.(30);
};
// Cancel always stops both Cartas, whether or not they are linked.
$('btnCancel').onclick = () => { sessionCmd(ACT_CANCEL, 0); if (S2 && c2State==='connected') sessionCmd2(ACT_CANCEL, 0); };
$('btnAdd').onclick = () => {
  if (!S) return; const m=S.atomizer, v=curDevice(m);
  sessionCmd(ACT_ADD, 10, {mode:m, temp:v.temp, dur:v.dur+10});
};
// lights
$('ledChips').onclick = e => {
  const t = e.target.closest('button[data-led]'); if (!t || !S) return;
  const n = +t.dataset.led; ledEditSlot = n;
  if (S.ledRank!==n) settingsCmd({ledRank:n});
  renderLights();
};
$('patSeg').onclick = e => { const t=e.target.closest('button[data-p]'); if (t) editLed({pattern:+t.dataset.p}); };

$('briRange').oninput = e => {
  const slot = ledEditSlot ?? S.ledRank; if (!LEDS[slot]) return;
  $('briVal').textContent = e.target.value;
  setLedDim(slot, ledDim(slot).full, +e.target.value);
};
$('swatches').addEventListener('input', e => {
  const i = e.target.dataset.c; if (i==null) return;
  const slot = ledEditSlot ?? S.ledRank; if (!LEDS[slot]) return;
  const d = ledDim(slot), full = d.full.map(c=>c.slice()); full[+i] = hexRgb(e.target.value);
  setLedDim(slot, full, d.level);
});
// settings
$('tgLock').onclick = () => S && settingsCmd({lock:!S.locked});
/* Sleep / lights-off timeouts (0xD1, same layout the Carta reports in 0xD2): 1–30 min sleep,
   lights off no later than sleep. Like the official app, locked while power saving is on or the
   battery is at 20% or less. */
function renderTimeouts(){
  const has = STATS.autoOff != null && STATS.ledTimeout != null;
  const min = v => v == null ? '--' : `${Math.round(v/60)} min`;
  $('sleepVal').textContent = min(STATS.autoOff); $('ledVal').textContent = min(STATS.ledTimeout);
  const why = !S || !has ? 'Reading from the Carta…' : S.powerSave ? 'Turn off power saving to change these.' : S.battery <= 20 ? 'Charge above 20% to change these.' : '';
  document.querySelectorAll('[data-to]').forEach(b => b.disabled = !!why);
  $('toNote').textContent = why;
  $('tgAwake').classList.toggle('on', keepAwake);
}
document.querySelectorAll('[data-to]').forEach(b => b.onclick = () => {
  let sl = STATS.autoOff, led = STATS.ledTimeout; const d = +b.dataset.d * 60;
  if (b.dataset.to==='sleep'){ sl = Math.max(60, Math.min(1800, sl + d)); led = Math.min(led, sl); }
  else led = Math.max(60, Math.min(sl, led + d));
  STATS.autoOff = sl; STATS.ledTimeout = led; renderTimeouts();
  send([0xD1, 7, hi(led), lo(led), hi(sl), lo(sl), 0xD1]);
});
let keepAwake = store.get('keepAwake', false), lastSnooze = 0;
$('tgAwake').onclick = () => { keepAwake = !keepAwake; store.set('keepAwake', keepAwake); renderTimeouts(); };
$('tgSave').onclick = () => { if (!S) return; const on = !S.powerSave;
  if (on && S.brightness > 2) store.set('brightness', S.brightness);
  settingsCmd({powerSave:on, brightness: on ? 2 : store.get('brightness', 8)}); };
// After a change, make the Carta buzz once at the new level so it can be felt. There's no "test
// vibration" command, but toggling power saving there and back makes it buzz (found by testing).
let vibT;
$('vibRange').onchange = e => {
  const v = +e.target.value; clearTimeout(vibT);
  settingsCmd({vibration: v});
  if (!S || S.remaining > 0) return;   // don't fiddle with settings mid-session
  const ps = S.powerSave, userBri = ps ? store.get('brightness', 8) : (S.brightness || 8);
  vibT = setTimeout(() => {
    settingsCmd({vibration: v, powerSave: !ps, brightness: !ps ? 2 : userBri});
    setTimeout(() => settingsCmd({vibration: v, powerSave: ps, brightness: ps ? 2 : userBri}), 600);
  }, 400);
};
$('vibRange').oninput = e => $('vibVal').textContent = e.target.value;
document.querySelectorAll('#unitSeg button').forEach(b => b.onclick = () => S && S.unit!==b.dataset.u && settingsCmd({unit:b.dataset.u}));
// Same frame as the official app (brightness 8, or 2 with power saving). Don't drop the link
// ourselves: the official app waits for the Carta to shut down and disconnect on its own.
$('btnPowerOff').onclick = () => {
  if (!S || !confirm('Power off the device?')) return;
  wantConnected = false;
  settingsCmd({powerOff:true, brightness: S.powerSave ? 2 : 8});
  closeSheets(); toast('Powering off…');
  const t0 = Date.now();
  setTimeout(() => {
    const still = demo ? false : bridge ? bridgeState==='connected' : !!(dev && dev.gatt && dev.gatt.connected);
    if (still && lastStatusAt > t0 + 1000) toast('The Carta stayed on. Press its V button 5× to turn it off.');
  }, 7000);
};
$('btnDisconnect').onclick = () => { if (guest){ leaving = true; bridge.close(); guestNote('You left. Reload this page to rejoin.'); return; }
  wantConnected=false; if (dev?.gatt?.connected) dev.gatt.disconnect(); if (bridge && !demo) bridge.send(JSON.stringify({type:'disconnect'}));
  demo?.stop(); demo=null; S=null; firstFrame=true; showConnect(); };
document.addEventListener('visibilitychange', () => { if (!document.hidden && dev && wantConnected && !dev.gatt.connected) onDisconnect(); });

/* ---------- Relay: carry the host's Bluetooth link from this device ---------- */
// Guests who can control sessions can connect the Carta here when the host PC can't reach it.
// Frames go up to the host's bridge (which shares them with everyone) and the bridge sends the
// writes back down; this page's own buttons still go through the bridge and its permission checks.
let relayDev = null;
async function relayConnect(){
  try{
    relayDev = await navigator.bluetooth.requestDevice({filters:[{services:[SVC]},{services:[DEVICE_INFO]}], optionalServices:[SVC]});
    relayDev.addEventListener('gattserverdisconnected', relayDown);
    $('connectNote').textContent = 'Connecting…';
    const server = await relayDev.gatt.connect();
    const svc = await server.getPrimaryService(SVC);
    chr = await svc.getCharacteristic(WRITE);
    const n = await svc.getCharacteristic(NOTIFY);
    n.addEventListener('characteristicvaluechanged', e => {
      const v = e.target.value;
      if (bridge && bridge.readyState===1) bridge.send(JSON.stringify({type:'frame', data:[...new Uint8Array(v.buffer, v.byteOffset || 0, v.byteLength ?? v.buffer.byteLength)]}));
    });
    await n.startNotifications();
    bridge.send(JSON.stringify({type:'relay', action:'up', name: relayDev.name || 'CARTA SPORT', kind: DEV_KIND}));
    toast(`The Carta is connected through this ${DEV_KIND}. Keep this page open.`);
  }catch(e){
    if (e.name!=='NotFoundError') toast(`Couldn't connect: ${e.message || e.name}`);
    relayStop();
  }
}
function relayDown(){
  chr = null;
  if (bridge && bridge.readyState===1) bridge.send(JSON.stringify({type:'relay', action:'down'}));
}
function relayStop(){
  const d = relayDev; relayDev = null; chr = null;
  if (d && d.gatt && d.gatt.connected) d.gatt.disconnect();   // fires gattserverdisconnected -> relayDown
}
$('btnRelay').onclick = relayConnect;
$('btnReclaim').onclick = () => { bridge && bridge.send(JSON.stringify({type:'reclaim'})); toast('Taking the Carta back… keep it near this PC'); };

/* ---------- Sharing (desktop bridge only): invite links through a Cloudflare tunnel ---------- */
let SHARE = null, qrFor = null;
const shareSend = m => bridge && bridge.send(JSON.stringify({type:'share', ...m}));
function renderShare(m){
  SHARE = m;
  $('shareBox').classList.remove('hidden');
  $('tgShare').classList.toggle('on', m.running);
  $('shareStatus').textContent = m.running
    ? (m.url ? `Sharing is on. Send each guest their own link below (a new link can take a minute to start working). The address changes every time sharing is turned on, so send links again then.` : 'Starting the secure link…')
    : (m.error || 'Off. Nobody outside this PC can reach your Carta.');
  const exp = g => g.expired ? 'expired' : g.expires ? 'until ' + new Date(g.expires*1000).toLocaleDateString([], {month:'short', day:'numeric'}) : 'no expiry';
  $('guestList').innerHTML = m.guests.map(g => `<div class="g" data-g="${g.id}">
      <span class="dot${g.online ? ' on' : ''}" title="${g.online ? 'Online now' : 'Offline'}"></span>
      <span class="nm">${esc(g.name)}<span class="note">${g.role==='watch' ? 'Watch only' : 'Can start sessions'} · ${exp(g)}</span></span>
      ${g.link && !g.expired ? `<button class="ghost" data-a="copy">Copy link</button><button class="ghost" data-a="qr">QR</button>` : ''}
      <button class="ghost" data-a="remove" aria-label="Remove ${esc(g.name)}">✕</button></div>`).join('');
  if (qrFor && !m.guests.some(g => g.id===qrFor && g.link)) { qrFor = null; $('qrBox').classList.add('hidden'); }
}
function showQr(m){
  if (m.id !== qrFor) return;
  const g = SHARE.guests.find(x => x.id===m.id);
  $('qrBox').innerHTML = `<div class="qr">${m.svg}</div><div class="note">Scan to join as ${esc(g ? g.name : 'guest')}</div>`;
  $('qrBox').classList.remove('hidden');
}
async function copyText(t){
  try { await navigator.clipboard.writeText(t); return true; } catch {}
  const a = document.createElement('textarea'); a.value = t; document.body.appendChild(a); a.select();
  const ok = document.execCommand('copy'); a.remove(); return ok;
}
$('tgShare').onclick = () => {
  if (SHARE && SHARE.running){ if (confirm('Stop sharing? Guests are disconnected right away.')) shareSend({action:'stop'}); }
  else { shareSend({action:'start'}); $('shareStatus').textContent = 'Starting the secure link…'; }
};
$('btnGAdd').onclick = () => {
  const name = $('gName').value.trim();
  if (!name){ $('gName').focus(); toast('Give the guest a name first'); return; }
  shareSend({action:'add', name, role:$('gRole').value, days:+$('gDays').value});
  $('gName').value = '';
};
$('gName').onkeydown = e => { if (e.key==='Enter') $('btnGAdd').click(); };
$('guestList').onclick = async e => {
  const b = e.target.closest('button[data-a]'); if (!b) return;
  const id = b.closest('[data-g]').dataset.g, g = SHARE.guests.find(x => x.id===id); if (!g) return;
  if (b.dataset.a==='copy') toast(await copyText(g.link) ? `Link for ${g.name} copied` : 'Couldn\'t copy the link');
  else if (b.dataset.a==='qr'){
    if (qrFor===id){ qrFor = null; $('qrBox').classList.add('hidden'); return; }
    qrFor = id; shareSend({action:'qr', id});
  }
  else if (b.dataset.a==='remove' && confirm(`Remove ${g.name}? Their link stops working and they're disconnected.`)) shareSend({action:'remove', id});
};

/* ---------- Demo device: speaks the same byte protocol ---------- */
class Demo{
  constructor(){
    this.s = {atom:0x60, unit:UNIT_F, fR:0,cR:2, rem:0, temp:78, fT:380,cT:500, bat:82, fD:180,cD:45, lock:0,chg:0, vib:5,save:0, phase:0, led:1};
    this.leds = {1:[0xAA,0x13,[0,255,0],[255,0,0],[0,0,255],[255,255,0],[255,0,255]],
                 2:[0xAA,0x23,[0,255,255],[255,128,0],[128,0,255],[255,255,255],[0,128,255]],
                 3:[0xAA,0x33,[255,0,0],[255,64,0],[255,128,0],[255,192,0],[255,255,0]],
                 4:[0xAA,0x53,[0,66,169],[0,66,169],[0,66,169],[0,66,169],[255,0,255]],
                 5:[0xAA,0x53,[1,227,0],[16,221,0],[33,238,0],[9,234,0],[17,255,64]]};
    this.total = 1931;
    this.timer = setInterval(()=>this.tick(), 500);
    this.tick();
  }
  stop(){ clearInterval(this.timer); }
  sendLed(n){ const [a,b,...c]=this.leds[n], h=[0,0xEA,0xE9,0xE8,0xE7,0xE6][n]; onFrame(new Uint8Array([h,0x14,a,b,...c.flat(),h])); }
  handle(b){
    const s=this.s;
    if (b[0]===0xDD){
      const send = (h, list) => onFrame(new Uint8Array([h,0x12,...list.flatMap(([t,d])=>[hi(t),lo(t),d]),h]));
      const P = this.presets = this.presets || {};
      P.flower = P.flower || [[330,240],[350,240],[370,240],[390,240],[410,240]];
      P.conc   = P.conc   || [[465,95],[490,80],[525,95],[440,90],[580,45]];
      send(0x55, P.flower); send(0x33, P.conc);
      send(0x44, P.flower.map(([t,d])=>[f2c(t),d])); send(0x22, P.conc.map(([t,d])=>[f2c(t),d]));
      [1,2,3,4,5].forEach(n=>this.sendLed(n));
      onFrame(new Uint8Array([0xAA,0x13,0,12,hi(this.total),lo(this.total),0,0,0,3,0,1,0,9,0,2,0,40,0xAA]));
      onFrame(new Uint8Array([0xCE,7,2,0x80,2,8,0xCE]));
      onFrame(new Uint8Array([0xD2,7,2,0x58,2,0x58,0xD2]));
    }
    if (b[0]===0xCC){
      s.fT=(b[2]<<8)|b[3]; s.cT=(b[4]<<8)|b[5]; s.fD=(b[7]<<8)|b[8]; s.cD=(b[9]<<8)|b[10]; s.fR=b[11]; s.cR=b[12];
      const P=this.presets||{}, dur = s.atom===0xA0 ? (s.fR&&P.flower? P.flower[s.fR-1][1] : s.fD) : (s.cR&&P.conc? P.conc[s.cR-1][1] : s.cD);
      // Mimic the real firmware: it trusts its stale saved reading at start (early "ready" bug);
      // cancelling takes a fresh reading of the actual coil.
      if (b[13]===ACT_START){ s.phase=1; s.rem = dur; s.ready = s.temp >= this.target()-5; }
      if (b[13]===ACT_CANCEL){ s.phase=0; s.rem=0; s.temp = Math.round(s.real); }
      if (b[13]===ACT_ADD && s.phase) s.rem=Math.min(255,s.rem+b[14]);
    }
    if (b[0]===0xFA){   // session log: fake entries spread over the last few weeks
      const from=u16(b,2), to=u16(b,4);
      for (let i=from;i<=to;i++){
        const t = new Date(Date.now() - (to-i)*7.3*3600e3), fl = i%9===0, p = fl ? 1 : [2,2,3,0,2,5][i%6];
        const temp = fl ? 350 : [465,490,490,525,440,580][i%6];
        onFrame(new Uint8Array([0xFC,0x12,hi(i),lo(i),0,1,(fl?0xA0:0x60)|p,hi(t.getUTCFullYear()),lo(t.getUTCFullYear()),t.getUTCMonth()+1,t.getUTCDate(),t.getUTCHours(),t.getUTCMinutes(),fl?240:80,hi(temp),lo(temp),0x11,0xFC]));
      }
    }
    if ((b[0]===0x88 || b[0]===0x66) && b[1]===0x13){
      const list = [0,1,2,3,4].map(i=>[u16(b,2+i*3), b[4+i*3]]), toC = b[17]===UNIT_F ? f2c : (x=>x), toF = b[17]===UNIT_C ? c2f : (x=>x);
      this.presets = this.presets || {};
      this.presets[b[0]===0x88?'flower':'conc'] = list.map(([t,d])=>[toF(t),d]);
    }
    if (b[0]===0x11){
      if (b[3]!==s.unit){ const toC=b[3]===UNIT_C, cv=toC?f2c:c2f; s.fT=cv(s.fT); s.cT=cv(s.cT); s.temp=cv(s.temp); s.unit=b[3]; }
      s.lock=b[8]?1:0; s.vib=b[9]; s.save=b[10]; s.led=b[7]; s.bri=b[4];
      if (b[2]===0xAF){ toast('Demo: device powered off'); }
    }
    const slot = {0xEE:1,0xE1:2,0xE2:3,0xE3:4,0xE4:5}[b[0]];
    if (slot && b[1]===0x14){ this.leds[slot]=[b[2],b[3],...[0,1,2,3,4].map(i=>[b[4+i*3],b[5+i*3],b[6+i*3]])]; this.sendLed(slot); }
    this.tick();
  }
  target(){ const P=this.presets||{}, s=this.s; return s.atom===0xA0 ? (s.fR&&P.flower?P.flower[s.fR-1][0]:s.fT) : (s.cR&&P.conc?P.conc[s.cR-1][0]:s.cT); }
  tick(){
    const s=this.s, tgt=this.target(), room=s.unit===UNIT_C?26:78;
    if (s.real==null) s.real = s.temp;
    if (s.phase){
      s.real = Math.min(tgt, s.real + Math.max(2, (tgt-s.real)*0.2));       // the heater works either way
      if (!s.ready){ s.temp = Math.round(s.real); if (s.real >= tgt-3) s.ready = true; }
      else { s.temp = tgt; s.rem = Math.max(0, s.rem-0.5); if (!s.rem) s.phase = 0; }  // countdown only once "ready"
    } else s.real = Math.max(room, s.real - (s.real-room)*0.04);           // cools; reported value stays stale
    const r=Math.ceil(s.rem);
    onFrame(new Uint8Array([0x99,0x14,s.atom,s.unit,(s.fR<<4)|s.cR,r,hi(s.temp),lo(s.temp),hi(s.fT),lo(s.fT),hi(s.cT),lo(s.cT),
      s.bat,(s.led<<4)|(s.bri??8),s.fD,s.cD,(s.lock<<4)|s.chg,(s.vib<<4)|s.save,0,0x99]));
  }
}

/* ---------- Second Carta (PC bridge only) ----------
   The bridge can hold a second link; its frames arrive as frame2/status2 and writes go out as write2.
   Shows its temperature and presets, and with "Together" on, Start/Cancel act on both Cartas. */
const send2 = bytes => bridge && bridge.send(JSON.stringify({type:'write2', data:[...bytes]}));
const c2Together = () => c2Linked && !!S2 && c2State==='connected';
const presets2 = m => (S2 && PRESETS2[m+S2.unit]) || [];
const c2Mode = () => S2 && S2.atomizer!=='none' ? S2.atomizer : 'flower';
function c2Cur(m){
  const rank = m==='flower' ? S2.flowerRank : S2.concRank, p = presets2(m)[rank-1];
  return p ? {...p, rank} : {temp: m==='flower'?S2.flowerTemp:S2.concTemp, dur: m==='flower'?S2.flowerDur:S2.concDur, rank:0};
}
function syncClock2(){
  const d = new Date(), y = d.getUTCFullYear();
  send2([0xDD,0x0C,hi(y),lo(y),d.getUTCMonth()+1,d.getUTCDate(),d.getUTCHours(),d.getUTCMinutes(),0,0,0,0xDD]);
}
function sessionCmd2(action, extra=0, override={}){
  if (!S2) return;
  const unit = S2.unit==='C' ? UNIT_C : UNIT_F, rank = (m,t,d) => presets2(m).findIndex(p => p.temp===t && p.dur===d) + 1;
  let fT=S2.flowerTemp, cT=S2.concTemp, fD=S2.flowerDur, cD=S2.concDur, fR=S2.flowerRank, cR=S2.concRank;
  if (override.mode==='flower'){ fT=override.temp; fD=override.dur; fR=rank('flower',fT,fD); }
  if (override.mode==='concentrate'){ cT=override.temp; cD=override.dur; cR=rank('concentrate',cT,cD); }
  send2([0xCC,0x10,hi(fT),lo(fT),hi(cT),lo(cT),unit,hi(fD),lo(fD),hi(cD),lo(cD),fR,cR,action,extra,0xCC]);
}
function c2Start(){
  if (!S2) return;
  if (S2.atomizer==='none'){ toast('Second Carta has no atomizer attached'); return; }
  if (S2.remaining > 0) return;
  const m = S2.atomizer, v = c2Cur(m);
  sessionCmd2(ACT_START, 0, {mode:m, temp:v.temp, dur:v.dur});
}
function onStatus2(m){
  const first = $('c2Card').classList.contains('hidden');
  $('c2Card').classList.remove('hidden');   // only the PC host window receives status2
  if (first && m.state==='disconnected' && store.get('c2Want', false)) bridge.send(JSON.stringify({type:'connect2'}));
  const was = c2State;
  c2State = m.state; if (m.name) c2Name = m.name;
  if (m.state==='connected' && was!=='connected'){ setTimeout(syncClock2, 400); toast(`${c2Name || 'Second Carta'} connected`); }
  if (m.state!=='connected'){ S2 = null; if (was==='connected') toast('Second Carta disconnected'); }
  $('c2Note').textContent = m.state==='connected' ? '' : m.state==='disconnected' ? 'Turn on a second Carta, then Connect.'
    : m.message || (m.state==='scanning' ? 'Looking for a second Carta…' : m.state==='connecting' ? 'Connecting…' : '');
  render2();
}
function onFrame2(b){
  if (decodePresets(b, PRESETS2)){ render2(); return; }
  const s = decodeStatus(b);
  if (!s) return;
  if (s.remaining===0) c2MaxRem = 0; else c2MaxRem = Math.max(c2MaxRem, s.remaining);
  const startedOrStopped = !S2 || (S2.remaining===0) !== (s.remaining===0);
  S2 = s; render2();
  if (startedOrStopped && S) render();   // "Start both" label
}
function render2(){
  const on = c2State==='connected';
  $('c2Name').textContent = c2Name || 'Second Carta';
  $('c2Btn').textContent = on || c2State==='scanning' || c2State==='connecting' || c2State==='waiting' || c2State==='reconnecting' ? (on ? 'Disconnect' : 'Stop') : 'Connect';
  $('c2Link').classList.toggle('on', c2Linked); $('c2Link').setAttribute('aria-pressed', c2Linked);
  $('c2Body').classList.toggle('hidden', !(on && S2));
  if (!(on && S2)) return;
  const m = c2Mode(), v = c2Cur(m), running = S2.remaining > 0;
  $('c2Set').textContent = `${S2.atomizer==='none' ? '--' : v.temp}°${S2.unit}`;
  $('c2Now').textContent = `now ${S2.temp}°`;
  $('c2Bat').textContent = `${S2.charging ? '⚡' : '🔋'}${S2.battery}%`;
  $('c2State').textContent = S2.atomizer==='none' ? 'No atomizer' : !running ? 'Idle' : S2.remaining < c2MaxRem ? `Ready · ${fmtTime(S2.remaining)}` : 'Heating';
  const list = presets2(m);
  setHTML($('ptiles2'), list.length ? list.map((p,i)=>`<button class="${v.rank===i+1?'sel':''}" style="--pc:${PCOL[i+1]}" data-p2="${i}" aria-label="Second Carta ${esc(pname(m,i))}: ${p.temp} degrees">
      <span class="pn">${esc(pname(m,i))}</span><span class="pt">${p.temp}°</span><span class="pd">${fmtTime(p.dur)}</span></button>`).join('')
    : [1,2,3,4,5].map(i=>`<button disabled style="--pc:${PCOL[i]}"><span class="pn">P${i}</span><span class="pt">--</span><span class="pd">--</span></button>`).join(''));
  $('c2Go').textContent = running ? 'Cancel' : 'Start';
  $('c2Go').className = running ? 'danger' : 'ghost';
  $('c2Go').disabled = S2.atomizer==='none';
}
$('ptiles2').onclick = e => {
  const b = e.target.closest('[data-p2]'); if (!b || !S2) return;
  const m = c2Mode(), p = presets2(m)[+b.dataset.p2]; if (!p) return;
  sessionCmd2(ACT_SET, 0, {mode:m, temp:p.temp, dur:p.dur});
};
$('c2Btn').onclick = () => {
  const want = c2State==='disconnected';
  store.set('c2Want', want);   // reconnect it by itself after a reload or app restart
  bridge && bridge.send(JSON.stringify({type: want ? 'connect2' : 'disconnect2'}));
};
$('c2Link').onclick = () => { c2Linked = !c2Linked; store.set('c2Linked', c2Linked); render2(); if (S) render(); };
$('c2Go').onclick = () => S2 && (S2.remaining > 0 ? sessionCmd2(ACT_CANCEL, 0) : c2Start());
