#!/usr/bin/env python3
"""Stateful multi-turn Neon <-> GPT-6.3 Astra collaborative messaging bridge."""
import argparse
import json
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

BASE = Path.home() / "Projects" / "expedition" / "scratch" / "lpi171_neon_astra_collab"


def extract_thread_id(jsonl_text: str) -> str | None:
    for line in jsonl_text.splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            obj = json.loads(line)
        except json.JSONDecodeError:
            continue
        for k in ("thread_id", "session_id"):
            if isinstance(obj.get(k), str) and obj[k]:
                return obj[k]
        if isinstance(obj.get("thread"), dict) and obj["thread"].get("id"):
            return obj["thread"]["id"]
    return None


def main() -> int:
    ap = argparse.ArgumentParser(description="Send one live turn to persistent GPT-6.3 Astra peer")
    ap.add_argument("--pair", required=True, help="Pair slug (e.g. duo-symbol, duo-frontier)")
    ap.add_argument("--model", default="gpt-6.3-astra")
    ap.add_argument("--effort", default="xhigh", choices=["medium", "high", "xhigh", "ultra"])
    ap.add_argument("--timeout", type=int, default=420)
    ap.add_argument("--cwd", default=str(Path.home() / "Projects" / "expedition"))
    ap.add_argument("--msg-file", help="Path to Neon's message file")
    ap.add_argument("--msg", help="Inline message text from Neon")
    args = ap.parse_args()

    pair_dir = BASE / args.pair
    pair_dir.mkdir(parents=True, exist_ok=True)
    state_file = pair_dir / "state.json"
    dialogue_file = pair_dir / f"DIALOGUE_{args.pair}.md"

    if args.msg_file:
        msg = Path(args.msg_file).read_text(encoding="utf-8").strip()
    elif args.msg:
        msg = args.msg.strip()
    else:
        msg = sys.stdin.read().strip()
    if not msg:
        print("ERROR: empty message", file=sys.stderr)
        return 2

    state = json.loads(state_file.read_text(encoding="utf-8")) if state_file.exists() else {"turn": 0, "thread_id": None}
    turn = int(state.get("turn", 0)) + 1
    thread_id = state.get("thread_id")

    last_msg_file = pair_dir / f"astra_turn_{turn}.md"
    raw_log = pair_dir / f"astra_turn_{turn}.jsonl"

    common = [
        "--json",
        "-o", str(last_msg_file),
        "-m", args.model,
        "-c", f'model_reasoning_effort="{args.effort}"',
        "--skip-git-repo-check",
        "--dangerously-bypass-approvals-and-sandbox",
    ]
    if thread_id:
        cmd = ["codex", "exec", "resume", *common, thread_id, "-"]
        mode = f"resume:{thread_id}"
    else:
        cmd = ["codex", "exec", *common, "-"]
        mode = "new"

    ts_start = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    proc = subprocess.run(
        cmd,
        input=msg,
        text=True,
        capture_output=True,
        cwd=args.cwd,
        timeout=args.timeout,
    )
    raw_log.write_text(proc.stdout + "\n---STDERR---\n" + proc.stderr, encoding="utf-8")

    new_tid = extract_thread_id(proc.stdout) or thread_id
    reply = last_msg_file.read_text(encoding="utf-8").strip() if last_msg_file.exists() else ""
    if not reply:
        # Fallback: extract last agent_message from JSONL
        for line in reversed(proc.stdout.splitlines()):
            try:
                obj = json.loads(line)
                item = obj.get("item", {})
                if item.get("type") == "agent_message" and item.get("text"):
                    reply = item["text"].strip()
                    break
            except Exception:
                continue

    if proc.returncode != 0 and not reply:
        print(f"[astra_chat] ERROR rc={proc.returncode} mode={mode} stderr={proc.stderr[:400]}", file=sys.stderr)
        return proc.returncode or 1

    state.update({"turn": turn, "thread_id": new_tid, "model": args.model, "effort": args.effort, "last_ts": ts_start})
    state_file.write_text(json.dumps(state, indent=2) + "\n", encoding="utf-8")

    with dialogue_file.open("a", encoding="utf-8") as f:
        f.write(f"\n---\n## Turn {turn} ({ts_start}) — NEON -> ASTRA ({mode})\n\n{msg}\n\n")
        f.write(f"### Turn {turn} — ASTRA ({args.model}/{args.effort}, tid={new_tid}) -> NEON\n\n{reply}\n")

    print(f"[astra_chat] pair={args.pair} turn={turn} mode={mode} tid={new_tid} reply_bytes={len(reply)} saved={last_msg_file}")
    print(reply)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
