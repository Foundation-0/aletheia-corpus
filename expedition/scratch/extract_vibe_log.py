#!/usr/bin/env python3
"""Reusable deterministic extractor for vibe/muse JSON audit logs -> clean markdown summary."""
import hashlib, json, os, sys
from pathlib import Path

HOME = os.path.expanduser("~")
log_p = Path(sys.argv[1])
out_p = Path(sys.argv[2])
title = sys.argv[3] if len(sys.argv) > 3 else log_p.stem

raw = log_p.read_text(encoding="utf-8", errors="replace")
sha = hashlib.sha256(log_p.read_bytes()).hexdigest()
idx = raw.find("[")
msgs = json.loads(raw[idx:]) if idx != -1 else []
asst = []
for m in msgs if isinstance(msgs, list) else []:
    if isinstance(m, dict) and m.get("role") == "assistant":
        c = m.get("content")
        if isinstance(c, str) and c.strip():
            asst.append(c.strip())
        elif isinstance(c, list):
            t = "\n".join(p["text"] for p in c if isinstance(p, dict) and isinstance(p.get("text"), str)).strip()
            if t:
                asst.append(t)
body = (asst[-1] if asst else raw[-4000:]).replace(HOME, "$HOME")
out_p.parent.mkdir(parents=True, exist_ok=True)
out_p.write_text(f"# {title}\n\n- Source log: `{str(log_p).replace(HOME, '$HOME')}` (`sha256:{sha[:16]}`)\n\n{body}\n", encoding="utf-8")
out_sha = hashlib.sha256(out_p.read_bytes()).hexdigest()
print(f"OUT={out_p.name} sha={out_sha[:16]} chars={len(body)}")
for ln in [l.strip() for l in body.splitlines() if l.strip()][:16]:
    print(ln[:150])
