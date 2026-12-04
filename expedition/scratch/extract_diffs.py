#!/usr/bin/env python3
"""Extract PR file patches and branch counts into scratch/diffs for bounded reading."""
from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any


def load_json(path: Path) -> Any:
    raw = path.read_text(encoding="utf-8", errors="replace")
    idx_obj = raw.find("{")
    idx_arr = raw.find("[")
    starts = [i for i in (idx_obj, idx_arr) if i >= 0]
    start = min(starts)
    decoder = json.JSONDecoder()
    obj, _ = decoder.raw_decode(raw[start:])
    return obj


def dump_patches(label: str, src: Path, out_dir: Path) -> None:
    files = load_json(src)
    target = out_dir / label
    target.mkdir(parents=True, exist_ok=True)
    for idx, f in enumerate(files, 1):
        fn = f["filename"]
        safe = fn.replace("/", "__")
        patch = f.get("patch") or "(no patch text returned)"
        header = f"FILE: {fn}\nSTATUS: {f.get('status')} +{f.get('additions')}/-{f.get('deletions')}\n\n"
        (target / f"{idx:02d}_{safe}.patch").write_text(header + patch + "\n", encoding="utf-8")


def main(argv: list[str]) -> int:
    steps = Path(argv[1])
    out_dir = Path(argv[2])
    for label, step in (("math0_77", "23"), ("aletheia_145", "24"), ("cave_38", "25")):
        dump_patches(label, steps / step / "output.txt", out_dir)
    for label, step in (("math0_branches", "19"), ("aletheia_branches", "20"), ("cave_branches", "21")):
        branches = load_json(steps / step / "output.txt")
        names = [b["name"] for b in branches]
        print(f"{label}: count={len(names)} -> {', '.join(names[:8])}{' ...' if len(names) > 8 else ''}")
        (out_dir / f"{label}.txt").write_text("\n".join(names) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
