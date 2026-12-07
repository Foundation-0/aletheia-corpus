#!/usr/bin/env python3
"""Extract final markdown result from a Claude stream-json audit log."""
from __future__ import annotations

import json
import sys
from pathlib import Path


def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit("Usage: extract_claude_jsonl.py <in.jsonl> <out.md>")
    src, dst = Path(sys.argv[1]), Path(sys.argv[2])
    res = ""
    for line in src.read_text(encoding="utf-8", errors="replace").splitlines():
        try:
            obj = json.loads(line)
            if obj.get("type") == "result":
                res = str(obj.get("result", ""))
        except Exception:
            pass
    dst.write_text(res.strip() + "\n", encoding="utf-8")
    print(f"WROTE {dst.name} ({len(res)} B)")
    for ln in res.splitlines():
        if any(k in ln.upper() for k in ("VERDICT", "SEVERITY", "PROMOTE", "CRITICAL", "HIGH")):
            print(ln[:150])


if __name__ == "__main__":
    main()
