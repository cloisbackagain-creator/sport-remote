#!/usr/bin/python3
"""Sport Remote in its own window (GTK 4 + WebKitGTK), instead of a browser tab.

Runs with the *system* Python, which has the GTK/WebKit bindings. It shows the UI served by the
bridge (sport_remote.py) on http://localhost:8766, forwards the page's notifications to the
desktop, and saves exported files (CSV, diagnostics) to ~/Downloads.
"""
import fcntl
import os
import signal
import socket
import subprocess
import sys
import time

import gi
gi.require_version("Gtk", "4.0")
gi.require_version("WebKit", "6.0")
from gi.repository import Gio, GLib, Gtk, WebKit  # noqa: E402

APP_ID = "app.sportremote.Window"
URL = "http://localhost:8766/"
HERE = os.path.dirname(os.path.realpath(__file__))


def bridge_up():
    try:
        socket.create_connection(("127.0.0.1", 8766), timeout=0.3).close()
        return True
    except OSError:
        return False


def start_bridge():
    """Start the bridge in the background (it quits by itself once no window is open)."""
    py = os.path.join(HERE, ".venv", "bin", "python")
    if not os.access(py, os.X_OK):
        return
    with open("/tmp/sport-remote-bridge.log", "ab") as log:
        subprocess.Popen([py, os.path.join(HERE, "sport_remote.py"), "--no-browser"], cwd=HERE,
                         stdin=subprocess.DEVNULL, stdout=log, stderr=log, start_new_session=True)


class SportRemote(Gtk.Application):
    def __init__(self):
        super().__init__(application_id=APP_ID, flags=Gio.ApplicationFlags.DEFAULT_FLAGS)

    def do_activate(self):
        # a second launch just raises the existing window
        if self.get_windows():
            self.get_windows()[0].present()
            return
        win = Gtk.ApplicationWindow(application=self, title="Sport Remote")
        win.set_default_size(1180, 780)

        view = WebKit.WebView()
        settings = view.get_settings()
        settings.set_enable_developer_extras("--debug" in sys.argv)
        view.connect("decide-policy", self.on_policy)
        view.connect("permission-request", self.on_permission)
        view.connect("show-notification", self.on_notification)
        view.connect("load-failed", self.on_load_failed)
        view.get_network_session().connect("download-started", self.on_download)
        view.load_uri(URL)
        # If the bridge stops while the window is open (crash, restart), start it again; the page
        # reloads by itself once it answers.
        GLib.timeout_add_seconds(3, self.keep_bridge)

        # A bare WebView has no browser shortcuts; add reload. Capture phase so the page can't swallow them.
        keys = Gtk.ShortcutController()
        keys.set_propagation_phase(Gtk.PropagationPhase.CAPTURE)
        for trigger, fn in (("F5", view.reload), ("<Control>r", view.reload),
                            ("<Control><Shift>r", view.reload_bypass_cache), ("<Shift>F5", view.reload_bypass_cache)):
            keys.add_shortcut(Gtk.Shortcut.new(Gtk.ShortcutTrigger.parse_string(trigger),
                                               Gtk.CallbackAction.new(lambda *_a, fn=fn: (fn(), True)[1])))
        win.add_controller(keys)

        # Closing the window quits the app (and with it, the page's link to the bridge),
        # even if WebKit is still holding something open.
        win.connect("close-request", self.on_close)

        win.set_child(view)
        win.present()

    def keep_bridge(self):
        now = time.monotonic()
        if not bridge_up() and now - getattr(self, "_started", 0) > 8:
            self._started = now
            start_bridge()
        return True

    def on_close(self, _win):
        # Exit right away. quit() + a timer wasn't enough: the main loop stopped, the timer never
        # fired, and WebKit teardown hung with the single-instance lock held, so new launches
        # only signalled the dead process and the app wouldn't open.
        os._exit(0)

    # This window only ever shows Sport Remote: refuse navigation to anything else, and popups.
    def on_policy(self, _view, decision, kind):
        if kind == WebKit.PolicyDecisionType.NEW_WINDOW_ACTION:
            decision.ignore()
            return True
        if kind == WebKit.PolicyDecisionType.NAVIGATION_ACTION:
            uri = decision.get_navigation_action().get_request().get_uri()
            if not (uri.startswith(URL) or uri.startswith("blob:" + URL.rstrip("/"))):
                decision.ignore()
                return True
        return False

    # The page asks for notification permission from its Settings toggle; allow it here.
    def on_permission(self, _view, request):
        if isinstance(request, WebKit.NotificationPermissionRequest):
            request.allow()
            return True
        return False

    def on_notification(self, _view, notification):
        n = Gio.Notification.new(notification.get_title() or "Sport Remote")
        n.set_body(notification.get_body() or "")
        self.send_notification(notification.get_tag() or None, n)
        return True

    def on_download(self, _session, download):
        def decide(dl, suggested):
            folder = GLib.get_user_special_dir(GLib.UserDirectory.DIRECTORY_DOWNLOAD) or os.path.expanduser("~")
            dl.set_destination(os.path.join(folder, suggested or "sport-remote-export"))
            return True
        download.connect("decide-destination", decide)

    # The bridge isn't answering (still starting, or it quit / crashed): start it if needed and
    # keep retrying, so the window never gets stuck on an error page.
    def on_load_failed(self, view, _event, uri, _error):
        now = time.monotonic()
        if not bridge_up() and now - getattr(self, "_started", 0) > 5:
            self._started = now
            start_bridge()
        GLib.timeout_add(700, lambda: (view.load_uri(uri), False)[1])
        return True


LOCK = os.path.join(os.environ.get("XDG_RUNTIME_DIR") or "/tmp", "sport-remote-window.lock")


def single_instance():
    """Only one window may run: extra windows would each send commands to the Cartas.
    GTK's own single-instance check didn't hold here, so use a lock file. A second launch
    asks the running window to come to the front, then exits."""
    fd = os.open(LOCK, os.O_RDWR | os.O_CREAT, 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        try:
            os.kill(int(os.pread(fd, 16, 0).decode().strip()), signal.SIGUSR2)
        except (ValueError, OSError):
            pass
        sys.exit(0)
    os.ftruncate(fd, 0)
    os.pwrite(fd, str(os.getpid()).encode(), 0)
    return fd   # keep open: the lock lasts as long as this process


if __name__ == "__main__":
    _lock = single_instance()
    app = SportRemote()
    # SIGUSR2, not SIGUSR1: WebKit uses SIGUSR1 for its garbage collector
    try:
        gi.require_version("GLibUnix", "2.0")
        from gi.repository import GLibUnix
        add_signal = GLibUnix.signal_add
    except (ImportError, ValueError):
        add_signal = GLib.unix_signal_add
    add_signal(GLib.PRIORITY_DEFAULT, signal.SIGUSR2,
                         lambda: (app.get_windows() and app.get_windows()[0].present(), True)[1])
    app.run([a for a in sys.argv if a != "--debug"])
    os._exit(0)
