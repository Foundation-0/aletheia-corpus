#!/usr/bin/env python3
"""Driver for SubQ Savant 4M passes via opencode run --format json."""
from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bundle-dir", required=True)
    ap.add_argument("--prompt-file", required=True)
    ap.add_argument("--extra-file", action="append", default=[])
    ap.add_argument("--out-md", required=True)
    ap.add_argument("--out-meta", required=True)
    ap.add_argument("--out-log", required=True)
    ap.add_argument("--model", default="opencode/subq-savant-1.4-free")
    ap.add_argument("--timeout", type=int, default=880)
    ap.add_argument("--max-chunks", type=int, default=0, help="0 = all *.md chunks")
    args = ap.parse_args()

    bdir = Path(args.bundle_dir)
    chunks = sorted(bdir.glob("*.md"))
    if args.max_chunks > 0:
        chunks = chunks[: args.max_chunks]

    prompt_text = Path(args.prompt_file).read_text("utf-8")
    cmd = ["opencode", "run", "--model", args.model, "--archived", "--format", "json"]
    attached: list[str] = []
    for c in chunks:
        cmd += ["-f", str(c)]
        attached.append(str(c))
    for ef in args.extra_file:
        cmd += ["-f", str(Path(ef).resolve())]
        attached.append(str(Path(ef).resolve()))
    cmd.append(prompt_text)

    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=args.timeout,
            cwd=str(bdir),
        )
        timed_out = False
    except subprocess.TimeoutExpired as exc:
        dt = time.monotonic() - t0
        out_s = exc.stdout.decode("utf-8", "replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err_s = exc.stderr.decode("utf-8", "replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        Path(args.out_log).write_text(out_s + "\n---STDERR---\n" + err_s, "utf-8")
        print(f"TIMEOUT after {dt:.2f}s")
        return 124

    dt = time.monotonic() - t0
    Path(args.out_log).write_text(proc.stdout + ("\n---STDERR---\n" + proc.stderr if proc.stderr else ""), "utf-8")

    text_parts: list[str] = []
    step_finishes: list[dict] = []
    tool_uses: list[dict] = []
    errors: list[dict] = []
    session_id = None

    for ln in proc.stdout.splitlines():
        s = ln.strip()
        if not s.startswith("{"):
            continue
        try:
            ev = json.loads(s)
        except ValueError:
            continue
        if not session_id and ev.get("sessionID"):
            session_id = ev["sessionID"]
        etype = ev.get("type")
        part = ev.get("part") if isinstance(ev.get("part"), dict) else {}
        if etype == "text" and isinstance(part.get("text"), str):
            text_parts.append(part["text"])
        elif etype == "step_finish":
            step_finishes.append(part)
        elif etype == "tool_use":
            tool_uses.append({"tool": part.get("tool"), "state": part.get("state", {}).get("status") if isinstance(part.get("state"), dict) else None})
        elif etype == "error":
            errors.append(ev)

    full_md = "\n\n".join(text_parts).strip() + "\n"
    Path(args.out_md).write_text(full_md, "utf-8")
    md_bytes = Path(args.out_md).read_bytes()
    md_sha = hashlib.sha256(md_bytes).hexdigest()

    total_in = sum((sf.get("tokens") or {}).get("input", 0) for sf in step_finishes)
    total_out = sum((sf.get("tokens") or {}).get("output", 0) for sf in step_finishes)
    total_reas = sum((sf.get("tokens") or {}).get("reasoning", 0) for sf in step_finishes)
    total_cache_r = sum(((sf.get("tokens") or {}).get("cache") or {}).get("read", 0) for sf in step_finishes)
    total_cost = sum(sf.get("cost", 0) or 0 for sf in step_finishes)

    meta = {
        "model": args.model,
        "returncode": proc.returncode,
        "elapsed_s": round(dt, 2),
        "session_id": session_id,
        "attached_count": len(attached),
        "attached_total_bytes": sum(Path(p).stat().st_size for p in attached),
        "steps": len(step_finishes),
        "tool_uses_count": len(tool_uses),
        "tool_uses": tool_uses[:20],
        "errors_count": len(errors),
        "errors": errors[:5],
        "tokens_input": total_in,
        "tokens_output": total_out,
        "tokens_reasoning": total_reas,
        "tokens_cache_read": total_cache_r,
        "cost_usd": total_cost,
        "out_md_bytes": len(md_bytes),
        "out_md_lines": len(full_md.splitlines()),
        "out_md_sha256": md_sha,
        "stderr_preview": proc.stderr[:500],
    }
    Path(args.out_meta).write_text(json.dumps(meta, indent=2) + "\n", "utf-8")
    print(json.dumps({k: v for k, v in meta.items() if k not in ("tool_uses", "errors", "stderr_preview")}, indent=2))
    if errors:
        print("ERRORS:", json.dumps(errors[:3])[:600])
    if proc.stderr:
        print("STDERR:", proc.stderr[:400])
    return proc.returncode


if __name__ == "__main__":
    raise SystemExit(main())
