"""Forensic parser for ext_astra_cm_asd_allr.log (JSONL trace)."""
import json
from pathlib import Path
from collections import Counter

LOG_PATH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_astra_cm_asd_allr.log")

def shorten(text, limit=260):
    if text is None:
        return ""
    s = " ".join(text.split())
    if len(s) <= limit:
        return s
    return s[:limit] + f"... [+{len(s) - limit} chars]"

def main():
    raw_lines = LOG_PATH.read_text(encoding="utf-8", errors="replace").splitlines()
    print(f"File bytes: {LOG_PATH.stat().st_size}, total lines: {len(raw_lines)}")
    type_counts = Counter()
    item_type_counts = Counter()
    events = []
    for idx, line in enumerate(raw_lines, 1):
        s = line.strip()
        if not s.startswith("{"):
            print(f"L{idx:03d} [NON-JSON]: {shorten(s, 180)}")
            continue
        obj = json.loads(s)
        ev_type = obj.get("type", "?")
        type_counts[ev_type] += 1
        if ev_type == "item.completed":
            item = obj.get("item", {})
            itype = item.get("type", "?")
            item_type_counts[itype] += 1
            events.append((idx, item))
        elif ev_type not in ("item.started", "item.updated"):
            extra = {k: v for k, v in obj.items() if k != "type"}
            print(f"L{idx:03d} [{ev_type}]: {shorten(json.dumps(extra), 220)}")

    print("\nEvent type counts:", dict(type_counts))
    print("Completed item counts:", dict(item_type_counts))
    print("\n--- CHRONOLOGICAL COMPLETED ITEMS ---")
    for idx, item in events:
        iid = item.get("id", "?")
        itype = item.get("type", "?")
        if itype == "agent_message":
            phase = item.get("phase", "")
            text = item.get("text", "")
            print(f"\nL{idx:03d} [{iid} agent_message phase={phase} len={len(text)}]:")
            print("  " + shorten(text, 700))
        elif itype == "command_execution":
            cmd = item.get("command", "")
            rc = item.get("exit_code")
            out = item.get("aggregated_output", "")
            print(f"L{idx:03d} [{iid} cmd rc={rc} out_len={len(out)}]: {shorten(cmd, 240)}")
            if out:
                lines = [ln for ln in out.splitlines() if ln.strip()]
                if len(lines) <= 6:
                    for ln in lines:
                        print(f"    | {shorten(ln, 200)}")
                else:
                    for ln in lines[:3]:
                        print(f"    | {shorten(ln, 200)}")
                    print(f"    | ... ({len(lines) - 5} lines omitted) ...")
                    for ln in lines[-2:]:
                        print(f"    | {shorten(ln, 200)}")
        elif itype == "web_search":
            q = item.get("query", "")
            action = item.get("action", {})
            print(f"L{idx:03d} [{iid} web_search]: query={shorten(q, 180)} action={shorten(json.dumps(action), 220)}")
        elif itype == "mcp_tool_call":
            srv = item.get("server", "")
            tool = item.get("tool", "")
            args = item.get("arguments", {})
            err = item.get("error")
            print(f"L{idx:03d} [{iid} mcp {srv}.{tool} err={err}]: args={shorten(json.dumps(args), 200)}")
        else:
            print(f"L{idx:03d} [{iid} {itype}]: {shorten(json.dumps(item), 240)}")

if __name__ == "__main__":
    main()
