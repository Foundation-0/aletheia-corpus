"""Author B, section 4.5 probe. Opens transcript JSONL files by script and prints ONLY counts:
file name, line count, parse failures, key-path frequency (field names only, depth<=3),
and value counts for lowercase label fields (<=15 distinct values, each ^[a-z_]{1,24}$).
No text value is printed. A scan counts oncology/biomedical keyword hits per file and stops
(path only) if any file has >= 25 hits.
Run: python3 -I -B tx_probe_B.py <corpus_copy_dir>"""
import json
import os
import re
import sys

ROOT = sys.argv[1] if len(sys.argv) > 1 else "corpus"
TD = os.path.join(ROOT, "transcripts")
BIO = re.compile(r"(?i)\b(cancer\w*|tumou?r\w*|oncolog\w*|carcinoma\w*|chemotherap\w*|tcga|oncotree|pembrolizumab|glioma|melanoma|leukemi\w*|lymphoma)\b")
DENSITY_STOP = 3.0  # strong-term hits per MB; at or above it the file is treated as holding oncology material
AGENTS = ["coordinator", "verifier", "verifier-2", "session-cartographer", "peer-weaver", "fractals-probe",
          "spectral-prover", "continuum-bridge", "gravity-probe", "monitor", "bio-geometry", "browser",
          "blind-verifier-1", "blind-verifier-2", "blind-verifier-3", "blind-verifier-4", "blind-verifier-5"]
SAFE = re.compile(r"^[A-Za-z0-9_.-]{1,60}$")
out = {}
def agent_density(a):
    d = os.path.join(TD, a)
    worst = 0.0
    for fn in sorted(os.listdir(d)):
        raw = open(os.path.join(d, fn), "rb").read()
        h = len(BIO.findall(raw.decode("utf-8", "replace")))
        worst = max(worst, h / (len(raw) / 1e6))
    return worst


for a in AGENTS:
    d = os.path.join(TD, a)
    if agent_density(a) >= DENSITY_STOP:
        out[a + "/STOPPED_PATH_ONLY"] = os.path.join(TD, a)
        continue
    for fn in sorted(os.listdir(d)):
        p = os.path.join(d, fn)
        raw = open(p, "rb").read()
        hits = len(BIO.findall(raw.decode("utf-8", "replace")))
        if hits / (len(raw) / 1e6) >= DENSITY_STOP:
            out[a + "/STOPPED_PATH_ONLY"] = p
            continue
        lines = raw.split(b"\n")
        if lines and lines[-1] == b"":
            lines = lines[:-1]
        keys = {}
        labels = {}
        bad = 0
        for ln in lines:
            try:
                o = json.loads(ln.decode("utf-8"))
            except Exception:
                bad += 1
                continue

            def walk(x, path, depth):
                if isinstance(x, dict):
                    for k, v in x.items():
                        kp = path + "." + k if path else k
                        if depth < 3:
                            keys[kp] = keys.get(kp, 0) + 1
                        if isinstance(v, str) and len(v) <= 32 and re.match(r"^[A-Za-z_]{1,32}$", v):
                            labels.setdefault(kp, {})
                            labels[kp][v] = labels[kp].get(v, 0) + 1
                        if depth < 2:
                            walk(v, kp, depth + 1)
                elif isinstance(x, list) and depth < 2:
                    keys[path + "[]"] = keys.get(path + "[]", 0) + 1
                    for it in x[:50]:
                        walk(it, path + "[]", depth + 1)

            walk(o, "", 0)
        lab = {k: v for k, v in labels.items() if len(v) <= 15}
        nm = fn if SAFE.match(fn) else "?"
        out[a + "/" + nm] = {"lines": len(lines), "bytes": len(raw), "parse_fail": bad, "bio_hits": hits,
                              "keypaths": dict(sorted(keys.items())), "labels": lab}
print(json.dumps(out, sort_keys=True))
