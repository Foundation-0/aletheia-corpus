#!/usr/bin/env python3
"""Independent R4 static checks on hypothesis_witness.py and claims_lock.py I3 diff."""
from __future__ import annotations

import ast
import hashlib
import json
from pathlib import Path
import re
import sys

PUBLISH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine")
TARGET = PUBLISH / "aletheia" / "hypothesis_witness.py"
PATHS = [PUBLISH / "aletheia" / "hypothesis_witness.py",
         PUBLISH / "aletheia" / "claims_lock.py",
         PUBLISH / "aletheia" / "cli.py",
         PUBLISH / "tests" / "test_hypothesis_witness_i3.py"]

out = {}
for path in PATHS:
    data = path.read_bytes()
    text = data.decode("utf-8")
    tree = ast.parse(text)
    bare = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    home = re.findall(r"/home/[A-Za-z0-9_.-]+|/root/|file:///", text)
    out[path.relative_to(PUBLISH).as_posix()] = {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "lines": text.count("\n"),
        "bare_asserts": bare,
        "home_paths": home,
        "crlf": b"\r" in data,
        "float_literals": [n.value for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)],
    }
out["pycache_dirs_in_publish"] = [str(p.relative_to(PUBLISH)) for p in PUBLISH.rglob("__pycache__")]
out["guard_active"] = bool(__import__("os").environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE"))
print(json.dumps(out, indent=1, ensure_ascii=False))
