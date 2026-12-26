#!/usr/bin/env python3
"""Extract final assistant markdown report from Claude stream-json log."""
import hashlib
import json
import sys
from pathlib import Path


def main() -> int:
    if len(sys.argv) != 3:
        raise RuntimeError("Usage: extract_opus55_report.py <in.log> <out.md>")
    in_path = Path(sys.argv[1])
    out_path = Path(sys.argv[2])
    result_text = None
    last_assistant_text = None
    for line in in_path.read_text(encoding="utf-8", errors="replace").splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        if obj.get("type") == "result" and isinstance(obj.get("result"), str) and obj["result"].strip():
            result_text = obj["result"]
        elif obj.get("type") == "assistant":
            msg = obj.get("message", {})
            parts = []
            for blk in msg.get("content", []):
                if isinstance(blk, dict) and blk.get("type") == "text":
                    parts.append(blk.get("text", ""))
            joined = "".join(parts).strip()
            if joined:
                last_assistant_text = joined
    final = result_text or last_assistant_text
    if not final:
        raise RuntimeError(f"No assistant result found in {in_path}")
    out_path.write_text(final.rstrip() + "\n", encoding="utf-8")
    digest = hashlib.sha256(out_path.read_bytes()).hexdigest()[:16]
    lines = final.splitlines()
    print(f"OK out={out_path.name} lines={len(lines)} bytes={out_path.stat().st_size} sha256={digest}")
    for i, ln in enumerate(lines, 1):
        if ln.startswith("#"):
            print(f"L{i}: {ln[:120]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
