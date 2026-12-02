#!/usr/bin/env python3
"""Deterministic extractor for Muse NDJSON audit logs -> clean markdown summary."""
import hashlib
import json
import os
import sys
from pathlib import Path

HOME = os.path.expanduser("~")


def extract_muse(log_path: Path, out_path: Path, title: str | None = None) -> None:
    raw = log_path.read_text(encoding="utf-8", errors="replace")
    sha = hashlib.sha256(log_path.read_bytes()).hexdigest()
    events = []
    for ln in raw.splitlines():
        ln = ln.strip()
        if not ln:
            continue
        try:
            obj = json.loads(ln)
            if isinstance(obj, dict):
                events.append(obj)
        except json.JSONDecodeError:
            pass

    terminal_ev = None
    delta_chunks: list[str] = []
    usage_ev = None

    for ev in events:
        pt = ev.get("payload_type")
        p = ev.get("payload")
        if not isinstance(p, dict):
            continue
        if pt == "run.output.delta" and isinstance(p.get("text"), str):
            delta_chunks.append(p["text"])
        elif pt == "run.terminal.completed":
            terminal_ev = p
        elif pt == "run.usage":
            usage_ev = p

    delta_text = "".join(delta_chunks)
    term_text = (
        terminal_ev.get("text", "")
        if isinstance(terminal_ev, dict) and isinstance(terminal_ev.get("text"), str)
        else ""
    )
    body = (term_text or delta_text).strip().replace(HOME, "$HOME")

    term_status = terminal_ev.get("terminal") if isinstance(terminal_ev, dict) else None
    term_reason = terminal_ev.get("reason") if isinstance(terminal_ev, dict) else None
    calls_info = {
        k: usage_ev.get(k)
        for k in ("calls", "completed_calls", "failed_calls", "cancelled_calls")
        if isinstance(usage_ev, dict)
    }

    has_verdict = "OVERALL VERDICT:" in body
    has_defects = "DEFECTS:" in body
    parity = (term_text.strip() == delta_text.strip()) if (term_text and delta_text) else False

    heading = title or log_path.stem
    out_path.parent.mkdir(parents=True, exist_ok=True)
    header = (
        f"# {heading}\n\n"
        f"- Source log: `{str(log_path).replace(HOME, '$HOME')}` (`sha256:{sha[:16]}`)\n"
        f"- Terminal status: `{term_status}` (reason: `{term_reason}`, `term_vs_delta_parity={parity}`, `calls={calls_info}`)\n\n"
    )
    out_path.write_text(header + body + "\n", encoding="utf-8")
    out_sha = hashlib.sha256(out_path.read_bytes()).hexdigest()
    print(f"OUT={out_path.name} sha={out_sha} sha16={out_sha[:16]} chars={len(body)}")
    print(f"TERMINAL={term_status} REASON={term_reason} PARITY={parity} CALLS={calls_info}")
    print(f"HAS_VERDICT={has_verdict} HAS_DEFECTS={has_defects}")


if __name__ == "__main__":
    extract_muse(
        Path(sys.argv[1]),
        Path(sys.argv[2]),
        sys.argv[3] if len(sys.argv) > 3 else None,
    )
