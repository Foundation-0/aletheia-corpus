#!/usr/bin/env python3
"""Crystal Lattice Research Hub — loopback HTTP server (stdlib only).

    python3 -I -B server.py [--port 8787] [--db PATH] [--stage PATH] [--rclone-remote R]

Read API:  GET  /api/state, /api/priors?slice_id=&task_class=, /api/backup/status,
                /api/export/preview?slice_id=
Write API: POST /api/slices/assign, /api/stop_signal, /api/stop_signal/resolve,
                /api/backup/run, /api/pheromones/tick
Security: binds 127.0.0.1 only, Host + Origin allow-list, JSON-only POST bodies,
strict CSP, no external assets.
"""
from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent / "tools"
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import fluid_cell_backup as fcb  # noqa: E402
import spliceware_orchestrator as so  # noqa: E402

STATIC = HERE / "static"
MIME = {".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8",
        ".css": "text/css; charset=utf-8"}
MAX_BODY = 64 * 1024
LANES = (("EXPLORING", "Exploring Lead"), ("PENDING", "Pending Verification"),
         ("PROVEN", "Proven / Quorum-Crystallized"), ("KILLED", "Killed Mirage / Obstruction"))
CSP = ("default-src 'none'; script-src 'self'; style-src 'self'; connect-src 'self'; "
       "img-src 'self' data:; base-uri 'none'; form-action 'none'; frame-ancestors 'none'")


class Hub:
    def __init__(self, db_path, stage, remote="") -> None:
        self.store = so.Store(db_path)
        self.db_path = Path(db_path)
        self.stage = Path(stage)
        self.remote = remote
        self.debouncer = fcb.Debouncer(self._backup, delay_ms=1500)

    def _backup(self) -> dict:
        return fcb.run_backup(self.db_path, self.stage, remote=self.remote,
                              seq=self.store.last_seq())

    def state(self) -> dict:
        views = [self.store.slice_view(s) for s in self.store.list_slices()]
        vectors = {}
        for v in views:
            vec = vectors.setdefault(v["vector"], {"vector": v["vector"], "slices": 0,
                                                   "waggle_ev": Fraction(0), "open_stops": 0,
                                                   "workers": set(), "cells": []})
            vec["slices"] += 1
            vec["waggle_ev"] += so.q(v["waggle_ev"])
            vec["open_stops"] += v["open_stops"]
            vec["cells"].append(v["cell_sha256"][:12])
            for a in v["assignments"]:
                vec["workers"].add(a["assignment_kind"])
        vec_out = []
        for vec in sorted(vectors.values(), key=lambda x: (-x["waggle_ev"], x["vector"])):
            vec_out.append({**vec, "waggle_ev": so.qs(vec["waggle_ev"]),
                            "workers": sorted(vec["workers"])})
        return {
            "schema": so.SCHEMA_VERSION, "last_seq": self.store.last_seq(),
            "chain_ok": self.store.verify_chain(),
            "lanes": [{"id": lid, "title": t, "cards": [v for v in views if v["lane"] == lid]}
                      for lid, t in LANES],
            "vectors": vec_out,
            "policy": {"profiles": sorted(so.CLI_PROFILES), "assignment_kinds": so.ASSIGNMENT_KINDS,
                       "task_classes": so.TASK_CLASSES},
            "backup": self.backup_status(),
            "events": self.store.recent_events(25),
        }

    def backup_status(self) -> dict:
        st = fcb.read_status(self.stage)
        return {"backup_target": st.get("backup_target", "NONE"), "utc": st.get("utc"),
                "seq": st.get("seq"), "manifest_sha256": (st.get("manifest_sha256") or "")[:16],
                "reason": st.get("reason", ""), "items": len(st.get("items") or []),
                "last_error": self.debouncer.last_error, "hub_seq": self.store.last_seq()}

    def priors(self, slice_id, task_class) -> dict:
        sl = self.store.get_slice(slice_id)
        if not sl:
            raise so.PolicyError("UNKNOWN_SLICE", slice_id)
        prof = so.eligible_profiles(sl)
        blocked = {}
        for p in so.CLI_PROFILES:
            if p not in prof:
                try:
                    so.check_cli_allowed(p, sl)
                except so.PolicyError as e:
                    blocked[p] = e.code
        w = self.store.get_priors(task_class, sorted(set(prof.values())))
        lo, hi = so.prior_bounds(len(w))
        return {"slice_id": slice_id, "task_class": task_class, "eligible_profiles": prof,
                "blocked_profiles": blocked, "weights": {f: so.qs(v) for f, v in sorted(w.items())},
                "bounds": [so.qs(lo), so.qs(hi)], "ml_sensitive": so.ml_sensitive(*so.slice_policy_texts(sl))}

    def export_preview(self, slice_id) -> dict:
        sl = self.store.get_slice(slice_id)
        if not sl:
            raise so.PolicyError("UNKNOWN_SLICE", slice_id)
        v = self.store.slice_view(sl)
        ok = v["lane"] == "PROVEN"
        return {"slice_id": slice_id, "allowed": ok,
                "code": "READY_FOR_PI_APPROVAL" if ok else v["quorum"]["reason"],
                "quorum": v["quorum"], "cell_sha256": sl["cell_sha256"],
                "axiom_tier": sl["axiom_tier"], "r5": v["r5_kill"],
                "oracle_3x_i": bool(sl["oracle_3x_i"]),
                "note": "Preview only: no GitHub call is made. Publication needs PI approval "
                        "and the scrubbed mirror tool."}

    def mutated(self) -> None:
        self.debouncer.trigger()


class Handler(BaseHTTPRequestHandler):
    server_version = "CrystalLatticeHub/1"
    hub: Hub = None  # set by make_server

    def log_message(self, fmt, *args):  # quiet
        return

    def _allowed_host(self) -> bool:
        host = (self.headers.get("Host") or "").rsplit(":", 1)[0]
        return host in ("127.0.0.1", "localhost")

    def _send(self, code: int, body: bytes, ctype: str) -> None:
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Content-Security-Policy", CSP)
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _json(self, code: int, obj) -> None:
        self._send(code, json.dumps(obj, sort_keys=True).encode(), "application/json")

    def _err(self, e: Exception) -> None:
        if isinstance(e, so.PolicyError):
            code = 403 if e.code in ("GROK_DISABLED", "HARD_NO_CLAUDE_ON_ML_OR_INFERENCE",
                                     "MONOCULTURE_REJECTED") else (
                404 if e.code.startswith("UNKNOWN_SLICE") else 400)
            self._json(code, {"ok": False, "code": e.code, "detail": e.detail})
        else:
            self._json(400, {"ok": False, "code": "BAD_REQUEST", "detail": type(e).__name__})

    def do_GET(self):
        if not self._allowed_host():
            return self._json(421, {"ok": False, "code": "BAD_HOST"})
        u = urlparse(self.path)
        qs = {k: v[0] for k, v in parse_qs(u.query).items()}
        try:
            if u.path == "/api/state":
                return self._json(200, self.hub.state())
            if u.path == "/api/priors":
                return self._json(200, self.hub.priors(qs.get("slice_id", ""),
                                                       qs.get("task_class", "lean_algebra")))
            if u.path == "/api/backup/status":
                return self._json(200, self.hub.backup_status())
            if u.path == "/api/export/preview":
                return self._json(200, self.hub.export_preview(qs.get("slice_id", "")))
        except Exception as e:  # mapped to structured error
            return self._err(e)
        name = {"/": "index.html", "/index.html": "index.html", "/app.js": "app.js",
                "/style.css": "style.css"}.get(u.path)
        if not name:
            return self._json(404, {"ok": False, "code": "NOT_FOUND"})
        p = STATIC / name
        return self._send(200, p.read_bytes(), MIME[p.suffix])

    def do_POST(self):
        if not self._allowed_host():
            return self._json(421, {"ok": False, "code": "BAD_HOST"})
        origin = self.headers.get("Origin")
        if origin is not None:
            o = urlparse(origin)
            if o.hostname not in ("127.0.0.1", "localhost"):
                return self._json(403, {"ok": False, "code": "BAD_ORIGIN"})
        if not (self.headers.get("Content-Type") or "").startswith("application/json"):
            return self._json(415, {"ok": False, "code": "JSON_REQUIRED"})
        try:
            n = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            n = -1
        if n < 0 or n > MAX_BODY:
            return self._json(413, {"ok": False, "code": "BODY_TOO_LARGE"})
        try:
            body = json.loads(self.rfile.read(n) or b"{}")
            path = urlparse(self.path).path
            if path == "/api/slices/assign":
                res = self.hub.store.assign(body)
            elif path == "/api/stop_signal":
                res = {"ok": True, "sha256": self.hub.store.add_stop_signal(body)}
            elif path == "/api/stop_signal/resolve":
                self.hub.store.resolve_stop(str(body.get("sha256") or ""))
                res = {"ok": True}
            elif path == "/api/pheromones/tick":
                res = {"ok": True, "edges": self.hub.store.tick_evaporation()}
            elif path == "/api/backup/run":
                st = self.hub._backup()
                return self._json(200, {"ok": True, **self.hub.backup_status(),
                                        "manifest_sha256": st["manifest_sha256"]})
            else:
                return self._json(404, {"ok": False, "code": "NOT_FOUND"})
        except Exception as e:
            return self._err(e)
        self.hub.mutated()
        return self._json(200, res)


def make_server(db, stage, host="127.0.0.1", port=8787, remote=""):
    if host not in ("127.0.0.1", "localhost"):
        raise SystemExit("refusing to bind a non-loopback address")
    hub = Hub(db, stage, remote)
    handler = type("BoundHandler", (Handler,), {"hub": hub})
    srv = ThreadingHTTPServer((host, port), handler)
    srv.daemon_threads = True
    return srv, hub


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description="Crystal Lattice Research Hub")
    ap.add_argument("--port", type=int, default=8787)
    ap.add_argument("--db", default=None)
    ap.add_argument("--stage", default=None)
    ap.add_argument("--rclone-remote", default="")
    a = ap.parse_args(argv)
    db = Path(a.db) if a.db else so.default_db_path()
    stage = Path(a.stage) if a.stage else fcb.default_stage_dir()
    srv, _hub = make_server(db, stage, port=a.port, remote=a.rclone_remote)
    print(f"Crystal Lattice Research Hub on http://127.0.0.1:{a.port}/  (db: {db.name})")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()
    return 0


if __name__ == "__main__":
    sys.exit(main())
