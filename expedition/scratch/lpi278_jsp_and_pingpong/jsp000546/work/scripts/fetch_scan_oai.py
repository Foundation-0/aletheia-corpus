"""Fetch pinned openai/math Lean modules into a fresh dir, check git blob SHA-1 vs lock, scan for sorry/axiom/native_decide."""
import json, re, sys, time
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1
from pathlib import Path
from urllib.request import urlopen

lock_path, dest = Path(sys.argv[1]), Path(sys.argv[2])
lock = json.loads(lock_path.read_text())
commit = lock["commit"]
mods = lock["modules"]

def blob(b):
    return sha1(b"blob %d\0" % len(b) + b).hexdigest()

def get(name):
    rel = name.replace(".", "/") + ".lean"
    url = f"https://raw.githubusercontent.com/openai/math/{commit}/lean/{rel}"
    for k in range(4):
        try:
            with urlopen(url, timeout=60) as r:
                return name, rel, r.read()
        except OSError:
            time.sleep(2 ** k)
    return name, rel, None

def strip(src):
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return "\n".join(re.sub(r"--.*$", "", l) for l in src.splitlines())

res = {"ok": 0, "bad_hash": [], "missing": [], "sorry": [], "axiom": [], "native_decide": [], "unsafe": [], "lines": 0}
with ThreadPoolExecutor(8) as ex:
    for name, rel, data in ex.map(get, list(mods)):
        if data is None:
            res["missing"].append(name); continue
        out = dest / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
        exp = mods[name]
        exp = exp if isinstance(exp, str) else exp.get("sha", exp.get("blob", ""))
        if blob(data) == exp: res["ok"] += 1
        else: res["bad_hash"].append(name)
        s = strip(data.decode("utf8", "replace"))
        res["lines"] += data.count(b"\n")
        if re.search(r"\bsorry\b", s): res["sorry"].append(name)
        if re.search(r"^\s*(private\s+|protected\s+)?axiom\b", s, re.M): res["axiom"].append(name)
        if "native_decide" in s: res["native_decide"].append(name)
        if re.search(r"\b(unsafe|implemented_by|extern)\b", s): res["unsafe"].append(name)
print(json.dumps(res, indent=1))
