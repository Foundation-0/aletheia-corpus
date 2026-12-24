#!/usr/bin/env python3
"""Check the Interp-Suite frontend: files, offline safety, v1 integrity, demo data, then headless page loads.

Uses no model, no GPU and no visible window. Prints the same text on every passing run.
"""
import ast
import hashlib
import json
import os
import re
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

HERE = Path(__file__).resolve().parent
APP, V1 = HERE / "app", HERE.parent / "lpi302_interp_panel_v1"
ROUTES = ["health", "models", "model/load", "geometry", "hooks", "patch/snapshot", "pace", "run", "control", "events", "capture/save", "captures"]
GROUP_ROUTES = [  # the nine weight-group calls, as api_client.js writes them
    "call('GET', `/api/groups${", "call('POST', '/api/groups', ", "call('GET', `/api/groups/${id(g)}`)", "call('PATCH', `/api/groups/${id(g)}`, ", "call('DELETE', `/api/groups/${id(g)}`)",
    "call('POST', `/api/groups/${id(g)}/notes`, ", "call('PATCH', `/api/groups/${id(g)}/notes/${id(n)}`, ", "call('DELETE', `/api/groups/${id(g)}/notes/${id(n)}`)", "call('GET', `/api/groups/export?format=${",
]
IDENTITY = "const { identity } = await import(process.argv[1]); console.log(JSON.stringify(identity('smollm2-360m', JSON.parse(process.argv[2]), null)));"
REMOTE = re.compile(r"(?:https?:)?//(?!www\.w3\.org/)[a-z0-9-]+(?:\.[a-z0-9-]+)+|unpkg|jsdelivr|googleapis", re.I)
BROWSER_LIMIT_S = 240  # each script normally takes 5 to 20 s
passed = 0


def check(ok, what):
    global passed
    if not ok:
        raise AssertionError(what)
    passed += 1


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


class Static(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def ours(mark):
    """Processes, in any session, whose command line or environment carries this run's temp folder."""
    found = []
    for d in Path("/proc").iterdir():
        if d.name.isdigit() and int(d.name) != os.getpid():
            try:
                if mark in (d / "cmdline").read_bytes() + (d / "environ").read_bytes():
                    found.append(int(d.name))
            except OSError:
                pass  # exited meanwhile, or not ours to read
    return found


def node(script, *args):
    """Run one browser script; whatever happens, leave no process behind."""
    with tempfile.TemporaryDirectory(prefix="suitecheck_") as tmp:
        env = {**os.environ, "TMPDIR": tmp, "CUDA_VISIBLE_DEVICES": "", "HF_HUB_OFFLINE": "1"}
        p = subprocess.Popen([shutil.which("node"), str(HERE / script), *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env, start_new_session=True)
        try:
            out, err = p.communicate(timeout=BROWSER_LIMIT_S)
            end = time.monotonic() + 5
            while ours(tmp.encode()) and time.monotonic() < end:
                time.sleep(0.1)
            left = ours(tmp.encode())
        finally:
            for pid in ours(tmp.encode()):
                try:
                    os.kill(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            p.wait()
            p.stdout.close()
            p.stderr.close()
    return script, out, err, left


def result(future):
    script, out, err, left = future.result()
    check(not left, f"{script} left processes {left}")
    check(bool(out.strip()), f"{script}: {err[-500:]}")
    return json.loads(out)


def check_v1():
    pins = dict(re.findall(r"\| `([^`]+)` \| `([0-9a-f]{64})` \|", (V1 / "RECEIPT_PANEL_V1.md").read_text()))
    check(len(pins) == 16, "v1 receipt")
    for name, want in pins.items():
        check(sha(V1 / name) == want, f"v1 file changed: {name}")
        if name.startswith("app/"):
            check(sha(APP / "insight" / name[4:]) == want, f"copy differs: {name}")
    check(sha(HERE / "insight_regression.mjs") == pins["smoke_headless.mjs"], "regression script differs")
    print("PASS v1: 16 original files match their receipt; the copied app is byte-identical")


def check_static():
    tree = ast.parse(Path(__file__).read_text())
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)), "bare assert in the verifier")
    code = [APP / "index.html", APP / "styles.css", *sorted((APP / "js").glob("*.js"))]
    check(len(code) == 10, "expected 10 suite files")
    insight = [APP / "insight/index.html", APP / "insight/styles.css", *sorted((APP / "insight/js").glob("*.js"))]
    for p in code + insight:
        check(not REMOTE.search(p.read_text()), f"remote address in {p.relative_to(APP)}")
    for p in code:
        if p.suffix == ".js":
            check(subprocess.run([shutil.which("node"), "--check", str(p)], capture_output=True).returncode == 0, f"syntax: {p.name}")
    client = "".join(p.read_text() for p in code if p.name != "sim_backend.js")
    for r in ROUTES:
        check(f"/api/{r}" in client, f"client never calls /api/{r}")
    check("/replay" in client, "client never replays a capture")
    api = (APP / "js/api_client.js").read_text()
    for r in GROUP_ROUTES:
        check(r in api, f"client lacks group call {r}")
    print(f"PASS static: {len(code)} suite files and {len(insight)} v1 files, 0 remote addresses, 0 bare asserts, {len(ROUTES) + 1} API routes and {len(GROUP_ROUTES)} weight-group calls used")


def check_data():
    geo, cap = (json.loads((APP / f"data/demo_{n}_smollm2.json").read_text()) for n in ("geometry", "capture"))
    check(geo["schema"] == "weight_geometry_v1" and cap["schema"] == "interp_capture_v2", "demo schemas")
    check(geo["model_id"] == cap["model_id"] == "smollm2-360m" and cap["source"] == "live", "demo source")
    ids = {n["id"] for n in geo["nodes"]}
    check(len(geo["nodes"]) == len(ids) == geo["basis"]["node_count"] == 2576, "geometry node count")
    check(all(len(n[k]) == 3 and all(-1 <= v <= 1 for v in n[k]) for n in geo["nodes"] for k in ("xyz", "layer_xyz")), "coordinates outside -1..1")
    layers = cap["n_layers"]
    curves = [cap["ripple_by_layer"], cap["kl_by_layer"], cap["logit_lens"], cap["trajectories"]["steered_xyz"], cap["trajectories"]["baseline_xyz"]]
    check(layers == geo["n_layers"] == 32 and all(len(c) == layers for c in curves), "capture layers")
    check(all(i in ids for op in cap["hook_program"]["ops"] for i in op["target"]["node_ids"]), "capture edits a node missing from the geometry")
    check(abs(sum(t["total_kl"] for t in cap["tokens"]) / len(cap["tokens"]) - cap["mean_kl"]) < 1e-5, "capture mean KL")
    print(f"PASS data: {len(ids)} real SmolLM2 weight nodes; real capture, mean KL {cap['mean_kl']:.4f}, all edited nodes present")


def check_groups():
    """The browser's group identity against hashlib, with the nodes shuffled and repeated."""
    cap = json.loads((APP / "data/demo_capture_smollm2.json").read_text())
    ids = [i for op in cap["hook_program"]["ops"] for i in op["target"]["node_ids"]]
    want = sorted(set(ids))
    p = subprocess.run([shutil.which("node"), "--input-type=module", "-e", IDENTITY, (APP / "js/groups.js").as_uri(), json.dumps(ids[::-1] + ids[:3])], capture_output=True, text=True, timeout=30)
    check(p.returncode == 0, f"group identity: {p.stderr[-500:]}")
    got = json.loads(p.stdout)
    check(got["node_ids"] == want, "group node order")
    check(got["fingerprint_sha256"] == hashlib.sha256(f"smollm2-360m|{','.join(want)}".encode()).hexdigest(), "group fingerprint")
    check(got["summary"]["node_count"] == len(want) == sum(len(t["indices"]) for t in got["targets"]), "group node count")
    print(f"PASS groups: the browser's SHA-256 fingerprint of {len(want)} real nodes matches hashlib, in any order")


def browser_runs():
    """The two browser scripts share nothing, so they run side by side, each with its own server."""
    server = ThreadingHTTPServer(("127.0.0.1", 0), partial(Static, directory=str(APP)))
    port, thread = server.server_address[1], threading.Thread(target=server.serve_forever)
    thread.start()
    try:
        root = Path.home() / ".local/share/mise/installs/playwright/latest/node_modules/playwright"
        with ThreadPoolExecutor(2) as pool:
            smoke = pool.submit(node, "smoke_suite_headless.mjs")
            regression = pool.submit(node, "insight_regression.mjs", f"http://127.0.0.1:{port}/insight/", str(root), shutil.which("chromium"))
        return result(smoke), result(regression), port
    finally:
        server.shutdown()
        server.server_close()
        thread.join()


def main():
    check_v1()
    check_static()
    check_data()
    check_groups()
    out, v1, port = browser_runs()
    bad = [k for k, v in out["checks"].items() if not v]
    check(out["mode"] == "offline" and not (bad or out["errors"] or out["failed"] or out["outside"]), f"smoke: {bad} {out['errors']} {out['failed']} {out['outside']}")
    print(f"PASS suite: {len(out['checks'])} of {len(out['checks'])} browser checks; 0 console or page errors, 0 failed or outside requests")
    check(not any(v1[k] for k in ("errors", "page_errors", "failed", "empty", "outside", "overflow", "bad_text")) and v1["webgl"] and v1["linked"] and v1["playback"], f"v1 regression: {v1}")
    check(v1["stories"] == 5 and v1["steps"] == 18, "v1 story count")
    print(f"PASS Interp-Insight: v1's own test on the copy: {v1['stories']} stories, {v1['steps']} steps, {v1['controls']} control presses, {v1['graphics']} graphics checked, 0 empty, 0 errors")
    with socket.socket() as s:
        check(s.connect_ex(("127.0.0.1", port)) != 0, "test port still open")
    print(f"PASS cleanup: 0 processes left, port closed\nALL PASS: {passed} checks")


if __name__ == "__main__":
    sys.exit(main())
