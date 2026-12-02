#!/usr/bin/env python3
"""Extract final Markdown text from a Muse JSONL run log."""
from __future__ import annotations

import json
import sys
from pathlib import Path


def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit("Usage: extract_muse_jsonl.py <in.jsonl> <out.md>")
    src, dst = Path(sys.argv[1]), Path(sys.argv[2])
    chunks: list[str] = []
    terminal_text = ""
    for line in src.read_text(encoding="utf-8", errors="replace").splitlines():
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except Exception:
            continue
        pt = obj.get("payload_type")
        p = obj.get("payload") or {}
        if pt == "run.output.delta":
            t = p.get("text")
            if isinstance(t, str):
                chunks.append(t)
        elif pt == "run.terminal.completed":
            for key in ("final_text", "text", "output_text", "message"):
                val = p.get(key)
                if isinstance(val, str) and val.strip():
                    terminal_text = val
                    break
    text = ("".join(chunks)).strip() or terminal_text.strip()
    if not text:
        raise SystemExit(f"ERROR: no output extracted from {src}")
    dst.write_text(text + "\n", encoding="utf-8")
    print(f"WROTE {dst.name} ({len(text)} B)")
    for ln in text.splitlines():
        if any(k in ln.upper() for k in ("VERDICT", "SEVERITY", "PROMOTE", "CRITICAL", "HIGH")):
            print(ln[:150])


if __name__ == "__main__":
    main()
