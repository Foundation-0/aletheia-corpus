#!/usr/bin/env python3
"""Check the panel from its files up to a real page load. Standard library only, plus node and headless Chromium.

Output holds no times, ports or paths, so it is identical in every interpreter mode.
"""
import array
import base64
import copy
import hashlib
import json
import math
import re
import shutil
import subprocess
import sys
import threading
import urllib.request
from functools import partial
from html.parser import HTMLParser
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

HERE = Path(__file__).resolve().parent
APP = HERE / "app"
SCRATCH = HERE.parent
MISSING = object()
INTERNAL = re.compile(r"\b(?:LPI|SOP|CS|EXP|AUDIT|KG)-")
REMOTE = re.compile(r"(?:https?:)?//(?!127\.0\.0\.1)[a-z0-9-]+(?:\.[a-z0-9-]+)+|unpkg|jsdelivr|googleapis|cdnjs", re.I)
passed = 0


def check(ok, what):
    global passed
    if not ok:
        raise AssertionError(what)
    passed += 1


def refuse(token):
    raise AssertionError(f"non-finite number {token}")


def load(raw):
    return json.loads(raw, parse_constant=refuse)


def walk(node, parts, soft=False):
    """Follow a slash path. `*` maps over a list, and below it a missing key reads as null."""
    for n, part in enumerate(parts):
        if part == "*":
            return [walk(x, parts[n + 1:], True) for x in node]
        if isinstance(node, list):
            node = node[int(part)]
        else:
            node = node.get(part, MISSING)
            if node is MISSING:
                if soft:
                    return None
                raise AssertionError(f"missing key {'/'.join(parts)}")
    return node


def leaves(node):
    if isinstance(node, dict):
        return sum(map(leaves, node.values()))
    if isinstance(node, list):
        return sum(map(leaves, node))
    return 1


def finite(node):
    if isinstance(node, dict):
        return all(map(finite, node.values()))
    if isinstance(node, list):
        return all(map(finite, node))
    return not isinstance(node, float) or math.isfinite(node)


def copies(bundle, prov, src):
    total = 0
    for dest, name, path in prov:
        want, got = walk(src[name], path.split("/")), walk(bundle, dest.split("/"))
        if json.dumps(got) != json.dumps(want):
            raise AssertionError(f"{dest} differs from {name}:{path}")
        total += leaves(got)
    return total


def fidelity():
    bundle = load((APP / "data/panel_bundle.json").read_bytes())
    prov = load((HERE / "panel_provenance.json").read_bytes())
    check(finite(bundle), "the bundle holds a non-finite number")
    src = {}
    for name, s in bundle["sources"].items():
        path = SCRATCH / s["file"]
        if name == "tokenizer":
            path = Path.home() / ".cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-360M/snapshots" / s["file"]
        raw = path.read_bytes()
        check(len(raw) == s["bytes"] and hashlib.sha256(raw).hexdigest() == s["sha256"], f"source {name} changed")
        src[name] = json.loads(raw)
    check(len({p[0] for p in prov}) == len(prov), "duplicate provenance entries")
    values = copies(bundle, prov, src)
    check(True, "copied values")
    print(f"PASS fidelity: {len(prov)} fields and {values} values equal {len(src)} hashed sources; 0 missing keys, 0 NaN or Infinity")

    # Everything that was encoded or summed rather than copied, recomputed here from the sources.
    cloud, layers = bundle["cloud"], src["geometry"]["layers"]
    q = array.array("b", base64.b64decode(cloud["neuron_b64"]))
    heads = array.array("f", base64.b64decode(cloud["heads_f32"]))
    if sys.byteorder != "little":
        heads.byteswap()
    worst, at = 0.0, 0
    for l, layer in enumerate(layers):
        top = cloud["neuron_max"][l]
        for point in layer["neurons"]:
            for v in point:
                worst = max(worst, abs(math.copysign(math.sqrt(abs(v) / top), v) - q[at] / 127))
                at += 1
    check(at == len(q) and worst <= 0.5 / 127 + 1e-9, "neuron coordinates")
    check(list(heads) == [v for layer in layers for p in layer["heads"] for v in p], "head coordinates")
    for row in bundle["wire"]:
        for kind in ("int8", "fp16", "json"):
            want = sum(r["zoom"][str(row["zoom"])]["sizes"][kind][0] for r in src["wire"]["results"])
            check(row[kind] == want, "data-rate totals")
    names = {i: t for t, i in src["tokenizer"]["model"]["vocab"].items()}
    names.update({a["id"]: a["content"] for a in src["tokenizer"].get("added_tokens", [])})
    keep = [*range(33, 127), *range(161, 173), *range(174, 256)]
    table = {chr(b): b for b in keep}
    table.update({chr(256 + n): b for n, b in enumerate(b for b in range(256) if b not in keep)})
    words = 0
    for name, r in bundle["replay"].items():
        for i, text in r["text"].items():
            raw = names[int(i)]
            check(text in (raw, bytes(table.get(c, 63) for c in raw).decode("utf-8", "replace")), f"token text {name}/{i}")
            words += 1
    accounted = {p[0].split("/")[0] for p in prov} | {"schema", "sources", "wire"}
    check(set(bundle) == accounted, "a bundle section has no provenance")
    print(f"PASS encoded: {at} neuron coordinates within half a step, {len(heads)} head coordinates exact, {words} token texts, data-rate totals")

    # The comparison must be able to fail: corrupt one number, then drop one key.
    bad = copy.deepcopy(bundle)
    bad["parallel"]["qwen2.5-0.5b"]["endpoints"]["only_L1"]["bos_protected"]["mean_kl"] += 1e-9
    gone = copy.deepcopy(bundle)
    del gone["models"]["me5-small"]["postnorm"]
    for broken in (bad, gone):
        try:
            copies(broken, prov, src)
        except AssertionError:
            check(True, "tamper")
        else:
            raise AssertionError("a corrupted bundle was accepted")
    print("PASS tamper: 2 of 2 corrupted bundles rejected")
    return bundle


class Page(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids, self.links, self.text = [], [], []

    def handle_starttag(self, tag, attrs):
        for k, v in attrs:
            if k == "id":
                self.ids.append(v)
            if k in ("src", "href"):
                self.links.append(v)
            if k in ("aria-label", "title", "placeholder", "alt"):
                self.text.append(v)

    def handle_data(self, data):
        self.text.append(data)


def static(scripts):
    node = shutil.which("node")
    check(node is not None, "node is not installed")
    for p in scripts:
        r = subprocess.run([node, "--check", str(p)], capture_output=True, text=True)
        check(r.returncode == 0, f"syntax error in {p.name}: {r.stderr}")
    print(f"PASS syntax: node --check accepts {len(scripts)} of {len(scripts)} modules")

    html = (APP / "index.html").read_text()
    page = Page()
    page.feed(html)
    check(len(set(page.ids)) == len(page.ids), "duplicate element ids")
    check(not INTERNAL.search(" ".join(page.text)), "internal id in page text")
    links = [(APP, x) for x in page.links if not x.startswith("data:")]
    code = {p: p.read_text() for p in scripts}
    css = (APP / "styles.css").read_text()
    links += [(APP, x) for x in re.findall(r"url\(['\"]?([^)'\"]+)", css)]
    made = set(page.ids)
    for p, s in code.items():
        links += [(p.parent, x) for x in re.findall(r"from '([^']+)'", s)]
        links += [(APP, x) for x in re.findall(r"fetch\('([^']+)'", s)]
        made |= set(re.findall(r'id="([\w-]+)"', s)) | set(re.findall(r"chart\('([\w-]+)'", s))
    for base, x in links:
        check((base / x).is_file(), f"broken link {x}")
    refs = {x for s in code.values() for x in re.findall(r"(?:\$|getElementById)\('([\w-]+)'\)", s)}
    check(refs <= made, f"missing elements {sorted(refs - made)}")
    for name, s in [("index.html", html), ("styles.css", css), *((p.name, s) for p, s in code.items())]:
        check(not REMOTE.search(s), f"remote address in {name}")
        check(not INTERNAL.search(s), f"internal id in {name}")
    print(f"PASS offline: 0 remote addresses, 0 internal ids, {len(links)} links resolve, {len(refs)} element references resolve")


class Quiet(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def served(scripts):
    files = ["index.html", "styles.css", "data/panel_bundle.json", *(f"js/{p.name}" for p in scripts)]
    kinds = {".html": {"text/html"}, ".css": {"text/css"}, ".json": {"application/json"}, ".js": {"text/javascript", "application/javascript"}}
    server = ThreadingHTTPServer(("127.0.0.1", 0), partial(Quiet, directory=str(APP)))
    thread = threading.Thread(target=server.serve_forever)
    thread.start()
    url = f"http://127.0.0.1:{server.server_address[1]}/"
    try:
        for f in files:
            with urllib.request.urlopen(url + f, timeout=10) as r:
                body = r.read()
                want = (APP / f).read_bytes()
                check(r.status == 200 and body == want and int(r.headers["Content-Length"]) == len(want), f"bad response for {f}")
                check(r.headers.get_content_type() in kinds[Path(f).suffix], f"wrong type for {f}")
        print(f"PASS served: {len(files)} of {len(files)} files return 200 with the right type and exact bytes")
        headless(url)
    finally:
        server.shutdown()
        server.server_close()
        thread.join()
    check(not thread.is_alive(), "the test server is still running")
    print("PASS shutdown: test server stopped")


def headless(url):
    root = Path.home() / ".local/share/mise/installs/playwright/latest/node_modules/playwright"
    chromium = shutil.which("chromium")
    if chromium is None or not root.is_dir():
        print("SKIP headless: no Playwright with Chromium here, so the page was not executed")
        return
    r = subprocess.run([shutil.which("node"), str(HERE / "smoke_headless.mjs"), url, str(root), chromium],
                       capture_output=True, text=True, timeout=150)
    check(bool(r.stdout.strip()), f"headless check gave no result: {r.stderr[-800:]}")
    out = json.loads(r.stdout)
    for k in ("errors", "page_errors", "failed", "empty", "outside", "overflow", "bad_text"):
        check(out[k] == [], f"headless {k}: {out[k]}")
    for k in ("webgl", "linked", "playback"):
        check(out[k] is True, f"headless {k} failed")
    check(out["stories"] == 5 and r.returncode == 0, "not every story ran")
    print(f"PASS headless: 0 console errors, 0 page errors, 0 failed or 404 requests, 0 outside requests; {out['stories']} stories, {out['steps']} steps, "
          f"{out['controls']} control presses across 6 models; {out['graphics']} visible canvases and charts, 0 empty; 3D view, linked selection and playback work")


def main():
    scripts = sorted((APP / "js").glob("*.js"))
    check(len(scripts) == 7, "expected 7 modules")
    fidelity()
    static(scripts)
    served(scripts)
    print(f"ALL PASS: {passed} checks")


if __name__ == "__main__":
    main()
