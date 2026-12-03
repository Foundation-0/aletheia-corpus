#!/usr/bin/env python3
"""Extract final assistant audit text from Muse NDJSON event stream."""
import hashlib
import json
import sys
from pathlib import Path

SRC = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BLIND_AUDIT_Q126_ARM1_R2_MUSE.json")
DST = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/S258_Q126_ARM1_R2_BLIND_AUDIT_SUMMARY.md")


def main() -> int:
    raw = SRC.read_bytes()
    src_sha = hashlib.sha256(raw).hexdigest()
    events = []
    skipped = []
    for i, line in enumerate(raw.decode("utf-8", errors="replace").splitlines(), 1):
        s = line.strip()
        if not s:
            continue
        if not s.startswith("{"):
            skipped.append((i, s[:120]))
            continue
        events.append(json.loads(s))

    print(f"src_sha256={src_sha[:16]} full={src_sha}")
    print(f"events_count={len(events)} skipped_lines={skipped}")

    pt_counts = {}
    for ev in events:
        pt = ev.get("payload_type", "<none>")
        pt_counts[pt] = pt_counts.get(pt, 0) + 1
    print(f"payload_types={pt_counts}")

    # Inspect terminal events
    for ev in events[-5:]:
        pt = ev.get("payload_type")
        pl = ev.get("payload", {})
        if isinstance(pl, dict):
            preview = {
                k: (v if len(str(v)) < 160 else f"<{type(v).__name__} len={len(str(v))}>")
                for k, v in pl.items()
            }
        else:
            preview = str(pl)[:160]
        print(f"TAIL seq={ev.get('sequence')} pt={pt} payload={preview}")

    # Find assistant text candidates across payload_types
    candidates = []
    for ev in events:
        pt = ev.get("payload_type", "")
        pl = ev.get("payload", {})
        if not isinstance(pl, dict):
            continue
        # Check common keys in Muse payloads
        for k in ("final_text", "output_text", "text", "content", "message", "assistant_text", "response"):
            val = pl.get(k)
            if isinstance(val, str) and val.strip():
                if "OVERALL VERDICT" in val or "DEFECTS" in val or "terminal" in pt or "assistant" in pt or "message" in pt:
                    candidates.append((ev.get("sequence"), pt, k, val.strip()))
            elif isinstance(val, list):
                parts = []
                for item in val:
                    if isinstance(item, dict) and isinstance(item.get("text"), str):
                        parts.append(item["text"])
                    elif isinstance(item, str):
                        parts.append(item)
                joined = "".join(parts).strip()
                if joined and ("OVERALL VERDICT" in joined or "DEFECTS" in joined or "assistant" in pt or "message" in pt):
                    candidates.append((ev.get("sequence"), pt, k, joined))
        # Also concatenate delta events if needed
        if isinstance(pl.get("delta"), str):
            pass

    # If no single event had it, reconstruct from text deltas per turn
    if not any("OVERALL VERDICT" in c[3] for c in candidates):
        # Print keys of assistant/delta payload types to inspect
        seen_pt = set()
        for ev in events:
            pt = ev.get("payload_type", "")
            if pt not in seen_pt:
                seen_pt.add(pt)
                pl = ev.get("payload", {})
                if isinstance(pl, dict):
                    print(f"SCHEMA pt={pt} keys={list(pl.keys())}")

    # Also check delta aggregation by turn / message
    delta_chunks = []
    for ev in events:
        pt = ev.get("payload_type", "")
        pl = ev.get("payload", {})
        if isinstance(pl, dict) and ("delta" in pt or "text" in pt):
            for k in ("delta", "text", "content"):
                if isinstance(pl.get(k), str):
                    delta_chunks.append((ev.get("sequence"), pt, pl.get(k)))
                    break

    print(f"candidates_count={len(candidates)} delta_chunks={len(delta_chunks)}")
    for seq, pt, k, txt in candidates[-5:]:
        print(f"CAND seq={seq} pt={pt} key={k} len={len(txt)} has_verdict={'OVERALL VERDICT' in txt}")

    chosen = None
    for c in reversed(candidates):
        if "OVERALL VERDICT" in c[3] and "DEFECTS" in c[3]:
            chosen = c
            break
    if chosen is None and candidates:
        chosen = candidates[-1]

    if chosen is None:
        print("No direct candidate; checking last terminal payload fully:")
        for ev in reversed(events):
            if "terminal" in str(ev.get("payload_type", "")):
                print(json.dumps(ev, indent=2)[:2000])
                break
        return 1

    seq, pt, k, body = chosen
    terminal_events = [ev for ev in events if ev.get("payload_type") == "run.terminal.completed"]
    term_status = "run.terminal.completed" if terminal_events else "UNKNOWN"
    if "[REDACTED_SECRET:unix_home_path]" in body:
        print("NOTE: replacing [REDACTED_SECRET:unix_home_path] with $HOME in extracted body")
        body = body.replace("[REDACTED_SECRET:unix_home_path]", "$HOME")

    md = (
        "# BLIND_AUDIT_Q126_ARM1_R2_MUSE\n\n"
        f"- Source log: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_Q126_ARM1_R2_MUSE.json` (`sha256:{src_sha[:16]}`)\n"
        f"- Terminal status: `{term_status}` (events: `{len(events)}`, extracted `seq={seq}`, `payload_type={pt}`, `key={k}`)\n\n"
        f"{body}\n"
    )
    DST.write_text(md, encoding="utf-8")
    dst_sha = hashlib.sha256(DST.read_bytes()).hexdigest()
    print(f"WROTE {DST} bytes={len(md.encode('utf-8'))} sha256={dst_sha[:16]} full={dst_sha}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
