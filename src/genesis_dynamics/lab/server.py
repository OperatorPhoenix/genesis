"""Single-user, loopback-only lab. A tab owns a session. No arbitrary file reads."""

import argparse
import json
import secrets
import threading
import webbrowser
from collections import OrderedDict
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import unquote, urlsplit

from .clock_trials import search_report, validate
from .discovery import controls, sweep
from .kernel import HERE, ROOT
from .receipt import publish
from .runtime import Lab, Universe, require
from .worlds import WORLDS

sessions = OrderedDict()
session_lock = threading.Lock()
MAP = ROOT / "work/relational_physics"


def request(a):
    cmd = a["action"]
    if cmd == "new":
        lab = Lab(**a.get("config", {}))
        sid = secrets.token_urlsafe(16)
        sessions[sid] = lab
        while len(sessions) > 8:
            sessions.popitem(last=False)
        return dict(
            lab.payload(), sid=sid, catalog=WORLDS, anchor=(MAP / "data.js").exists()
        )
    sid = a["sid"]
    require(sid in sessions, "Session expired. Reload the page.")
    sessions.move_to_end(sid)
    lab = sessions[sid]
    u = lab.u
    if cmd == "step":
        n = a["n"]
        require(type(n) == int and 1 <= n <= 4096, "Invalid batch")
        u.advance(n)
    elif cmd == "seek":
        u.seek(a["t"])
    elif cmd == "cut":
        from .microscope import inspect

        row = u.inspect(a["site"], a["channel"])["row"]
        require(
            isinstance(a["edges"], list) and len(a["edges"]) <= 16,
            "choose up to 16 edges",
        )
        return inspect(u.stepper, u.z, row, a["edges"], 8)
    elif cmd == "inspect":
        return u.inspect(a["site"], a["channel"])
    elif cmd == "edit":
        if lab.control is None or lab.at > u.tick:
            lab.fork()
        u.edit(a["site"], a["values"])
    elif cmd == "fork":
        lab.fork()
    elif cmd == "undo":
        require(lab.control is not None, "No control branch")
        lab.u = lab.control
        if lab.u.tick != u.tick:
            lab.u.seek(u.tick)
        lab.control = lab.at = None
    elif cmd == "export":
        return {
            "active": u.export(),
            "control": lab.control.export() if lab.control else None,
            "at": lab.at,
        }
    elif cmd == "restore":
        r = a["record"]
        restored = Universe.restore(r["active"])
        control = Universe.restore(r["control"]) if r.get("control") else None
        if control:
            require(
                control.config == restored.config
                and type(r["at"]) == int
                and 0 <= r["at"] <= min(control.end, restored.end),
                "Invalid control",
            )
        lab.u, lab.control, lab.at = restored, control, r["at"] if control else None
    elif cmd == "sweep":
        return publish("sweep", sweep())
    elif cmd == "controls":
        return publish("controls", controls())
    elif cmd == "architectures":
        return publish(cmd, search_report())
    elif cmd == "validate":
        return publish(cmd, validate())
    else:
        raise ValueError("Unknown action")
    return lab.payload()


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def reply(self, data, kind="application/json", code=200):
        self.send_response(code)
        self.send_header("Content-Type", kind + "; charset=utf-8")
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header(
            "Content-Security-Policy",
            "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; object-src 'none'; frame-ancestors 'none'",
        )
        self.end_headers()
        self.wfile.write(data)

    def local(self):
        return self.headers.get("Host") == f"127.0.0.1:{self.server.server_port}"

    def do_GET(self):
        if not self.local():
            return self.send_error(403)
        name = unquote(urlsplit(self.path).path)
        if name == "/":
            name = "/index.html"
        if name.startswith("/causal/"):
            from .microscope import archive_cut

            try:
                key, tick, site, channel = name[8:].split("/")
                return self.reply(
                    json.dumps(
                        archive_cut(key, int(tick), int(site), int(channel)),
                        allow_nan=False,
                    ).encode()
                )
            except (OSError, ValueError, IndexError, KeyError):
                return self.send_error(400)
        if name.startswith("/bench/"):
            from .bench import RUN, STORE, ledger

            key = name[7:]
            if not key:
                return self.reply(json.dumps(ledger()).encode())
            if key not in RUN or not (STORE / (key + ".json")).is_file():
                return self.send_error(404)
            return self.reply((STORE / (key + ".json")).read_bytes())
        if name.startswith("/archive/"):
            from .evidence import viewer

            try:
                payload = viewer(name[9:])
            except (OSError, ValueError, KeyError):
                return self.send_error(404)
            return self.reply(json.dumps(payload).encode())
        if name in (
            "/research.html",
            "/research.js",
            "/encounters.html",
            "/encounters.js",
            "/index.html",
            "/lab.css",
            "/lab.js",
            "/events.js",
        ):
            path = HERE / name[1:]
        elif name.startswith("/map/"):
            path = (MAP / name[5:]).resolve()
            if not path.is_relative_to(MAP.resolve()) or path.suffix not in (
                ".html",
                ".js",
                ".md",
                ".json",
                ".lean",
                ".py",
            ):
                return self.send_error(403)
        else:
            return self.send_error(404)
        if not path.is_file():
            return self.send_error(404)
        kind = {".js": "text/javascript", ".css": "text/css", ".html": "text/html"}.get(
            path.suffix, "text/plain"
        )
        self.reply(path.read_bytes(), kind)

    def do_POST(self):
        if (
            not self.local()
            or self.path != "/api"
            or self.headers.get("Origin") != "http://" + self.headers["Host"]
        ):
            return self.send_error(403)
        try:
            n = int(self.headers.get("Content-Length", "0"))
            require(
                0 < n < 1000000
                and self.headers.get_content_type() == "application/json",
                "Expected JSON replay under 1 MB",
            )
            payload = json.loads(self.rfile.read(n))
            with session_lock:
                result = request(payload)
            self.reply(
                json.dumps(result, allow_nan=False, separators=(",", ":")).encode()
            )
        except (
            ValueError,
            KeyError,
            TypeError,
            IndexError,
            AttributeError,
            OverflowError,
            RecursionError,
        ) as e:
            self.reply(json.dumps({"error": str(e)}).encode(), code=400)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--open", action="store_true")
    parser.add_argument("--discover", action="store_true")
    parser.add_argument("--architectures", action="store_true")
    parser.add_argument("--archive", action="store_true")
    opts = parser.parse_args()
    if opts.architectures:
        print(
            json.dumps(
                [
                    publish("architectures", search_report()),
                    publish("validate", validate()),
                ],
                indent=2,
            )
        )
        return
    if opts.discover:
        print(
            json.dumps(
                {
                    "sweep": publish("sweep", sweep()),
                    "controls": publish("controls", controls()),
                },
                indent=2,
            )
        )
        return
    with ThreadingHTTPServer(("127.0.0.1", opts.port), Handler) as http:
        url = f"http://127.0.0.1:{http.server_port}/"
        if opts.archive:
            url += "encounters.html"
        print("GENESIS • " + url, flush=True)
        if opts.open:
            threading.Timer(0.3, webbrowser.open, args=(url,)).start()
        try:
            http.serve_forever()
        except KeyboardInterrupt:
            pass
