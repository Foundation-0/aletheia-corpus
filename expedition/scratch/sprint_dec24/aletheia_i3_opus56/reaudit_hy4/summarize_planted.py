#!/usr/bin/env python3
"""Summarize planted-fault JSON receipts."""
from __future__ import annotations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
for mode in ("source", "lean"):
    d = json.loads((HERE / f"planted_{mode}_json.log").read_text(encoding="utf-8"))
    print(mode, {k: v for k, v in d.items() if k not in ("faults", "controls")})
    print("  controls:", [(c["fault"], c["outcome"]) for c in d["controls"]])
    print("  faults:", [(f["fault"], f["outcome"]) for f in d["faults"]])
