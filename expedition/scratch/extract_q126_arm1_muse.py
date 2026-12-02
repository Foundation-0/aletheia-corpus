#!/usr/bin/env python3
"""Deterministic extractor for Muse NDJSON audit logs -> clean markdown summary."""
from __future__ import annotations

import collections
import hashlib
import json
import os
import sys
from pathlib import Path

HOME = os.path.expanduser("~")


def extract_muse(log_path: Path, out_path: Path, title: str | None = None) -> None:
    raw = log_path.read_text(encoding="utf-8", errors="replace")
    sha = hashlib.sha256(log_path.read_bytes()).hexdigest()
    events: list[dict] = []
    non_json = 0
    for ln in raw.splitlines():
        ln = ln.strip()
        if not ln:
            continue
        try:
            obj = json.loads(ln)
            if isinstance(obj, dict):
                events.append(obj)
            else:
                non_json += 1
        except json.JSONDecodeError:
            non_json += 1

    pt_counts = collections.Counter(ev.get("payload_type") for ev in events)
    terminal_events: list[tuple[str, dict]] = []
    delta_chunks: list[str] = []
    usage_ev = None

    for ev in events:
        pt = ev.get("payload_type")
        p = ev.get("payload")
        if not isinstance(p, dict):
            continue
        if pt == "run.output.delta" and isinstance(p.get("text"), str):
            delta_chunks.append(p["text"])
        elif isinstance(pt, str) and pt.startswith("run.terminal."):
            terminal_events.append((pt, p))
        elif pt == "run.usage":
            usage_ev = p

    delta_text = "".join(delta_chunks)
    term_pt = terminal_events[-1][0] if terminal_events else None
    terminal_ev = terminal_events[-1][1] if terminal_events else None

    term_text = ""
    if isinstance(terminal_ev, dict):
        for key in ("text", "final_text", "output_text", "message"):
            val = terminal_ev.get(key)
            if isinstance(val, str) and val.strip():
                term_text = val
                break

    body = (term_text or delta_text).strip().replace(HOME, "$HOME")

    term_status = terminal_ev.get("terminal") if isinstance(terminal_ev, dict) else None
    term_reason = terminal_ev.get("reason") if isinstance(terminal_ev, dict) else None
    calls_info = {
        k: usage_ev.get(k)
        for k in ("calls", "completed_calls", "failed_calls", "cancelled_calls")
        if isinstance(usage_ev, dict) and k in usage_ev
    }

    has_verdict = "OVERALL VERDICT:" in body
    has_defects = "DEFECTS" in body
    parity = (term_text.strip() == delta_text.strip()) if (term_text and delta_text) else False

    heading = title or log_path.stem
    out_path.parent.mkdir(parents=True, exist_ok=True)
    header = (
        f"# {heading}\n\n"
        f"- Source log: `{str(log_path).replace(HOME, '$HOME')}` (`sha256:{sha[:16]}`)\n"
        f"- Terminal status: `{term_status}` (event: `{term_pt}`, reason: `{term_reason}`, `term_vs_delta_parity={parity}`, `calls={calls_info}`)\n\n"
    )
    out_path.write_text(header + body + "\n", encoding="utf-8")
    out_sha = hashlib.sha256(out_path.read_bytes()).hexdigest()
    print(f"OUT={out_path} sha={out_sha} sha16={out_sha[:16]} chars={len(body)}")
    print(f"EVENTS={len(events)} NON_JSON={non_json}")
    print(f"TERMINAL_EVENTS={[(pt, {k: v for k, v in p.items() if k != 'text'}) for pt, p in terminal_events]}")
    print(f"TERMINAL={term_status} REASON={term_reason} PARITY={parity} CALLS={calls_info}")
    print(f"HAS_VERDICT={has_verdict} HAS_DEFECTS={has_defects}")
    print(f"PAYLOAD_TYPES={dict(pt_counts)}")


if __name__ == "__main__":
    extract_muse(
        Path(sys.argv[1]),
        Path(sys.argv[2]),
        sys.argv[3] if len(sys.argv) > 3 else None,
    )
