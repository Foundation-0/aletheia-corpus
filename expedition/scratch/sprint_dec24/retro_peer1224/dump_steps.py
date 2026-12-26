#!/usr/bin/env python3
"""Dump full JSON record of selected transcript steps for audit."""
import json, sys
P = "[REDACTED_SECRET:unix_home_path]/.gemini/antigravity-cli/brain/e0430754-5639-4194-91e2-3172eb96863c/.system_generated/logs/transcript_full.jsonl"
want = set(int(x) for x in sys.argv[1].split(","))
with open(P, encoding="utf-8", errors="replace") as f:
    for lineno, line in enumerate(f, 1):
        try:
            o = json.loads(line)
        except Exception:
            continue
        s = o.get("step_index")
        if s in want:
            txt = f"=== step={s} line={lineno} ts={o.get('created_at')} src={o.get('source')} type={o.get('type')} ===\n"
            if isinstance(o.get("content"), str):
                txt += "--- CONTENT ---\n" + o["content"] + "\n"
            if isinstance(o.get("thinking"), str) and o["thinking"].strip():
                txt += "--- THINKING ---\n" + o["thinking"] + "\n"
            for j, tc in enumerate(o.get("tool_calls") or []):
                txt += f"--- TOOL_CALL {j} ({tc.get('name')}) ---\n"
                args = tc.get("args") or tc.get("arguments") or tc
                if isinstance(args, dict):
                    for k, v in args.items():
                        txt += f"[arg {k}]\n{json.dumps(v, ensure_ascii=False, indent=2) if not isinstance(v,str) else v}\n"
                else:
                    txt += json.dumps(args, ensure_ascii=False, indent=2) + "\n"
            with open(f"[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224/step_{s}.txt", "w", encoding="utf-8") as g:
                g.write(txt)
            print(f"wrote step_{s}.txt ({len(txt)} bytes)")
