#!/usr/bin/env python3
"""One-shot pure-stdlib extraction: 4 blinded audit session logs -> verdict summaries.

Handles JSON-array session exports (vibe) and JSONL event streams (muse), picks the
final auditor message, normalizes raw home paths to $HOME, writes one summary MD per
log, and prints each final verdict block plus the SHA-256 of every saved summary.
"""
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
JOBS = [
    ("M2-v2", "scratch/M2_V2_R2_AUDIT_vibe.log", "verification/reports/M2_V2_R2_AUDIT_SUMMARY.md"),
    ("M3", "scratch/M3_R2_AUDIT_vibe.log", "verification/reports/M3_R2_AUDIT_SUMMARY.md"),
    ("M4", "scratch/M4_R2_AUDIT_vibe.log", "verification/reports/M4_R2_AUDIT_SUMMARY.md"),
    ("M5", "scratch/M5_BLIND_AUDIT_muse.log", "verification/reports/M5_BLIND_AUDIT_SUMMARY.md"),
]
HOME_RE = re.compile(r"/home/[A-Za-z0-9_.\-]+")
MARK_RE = re.compile(r"^\s*(?:-\s*)?`?(?:R2_)?AUDIT_VERDICT:|^\s*DEFECTS:|^\s*Statuses:", re.M)


def normalize(text):
    return HOME_RE.sub("$HOME", text)


def final_assistant_text(raw):
    lines = raw.splitlines()
    start = next(i for i, l in enumerate(lines) if l.lstrip()[:1] in ("[", "{"))
    body = "\n".join(lines[start:])
    if body.lstrip().startswith("["):
        entries = json.loads(body)
        msgs = [e for e in entries if e.get("type") == "message" and e.get("role") == "assistant"]
        texts = ["\n".join(c.get("text", "") for c in e.get("content", []) if c.get("type") == "text")
                 for e in msgs]
    else:
        texts = []
        for line in body.splitlines():
            if not line.strip():
                continue
            rec = json.loads(line)
            payload = rec.get("payload") or {}
            if rec.get("payload_type") == "run.terminal.completed" and payload.get("text"):
                texts.append(payload["text"])
    for text in reversed(texts):
        if MARK_RE.search(text):
            return text
    raise SystemExit("no final auditor message with a verdict marker found")


def verdict_block(text):
    return text[MARK_RE.search(text).start():].strip()


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    hashes = []
    for track, log_rel, out_rel in JOBS:
        log = ROOT / log_rel
        text = normalize(final_assistant_text(log.read_text(encoding="utf-8")))
        if str(Path.home()) in text:
            raise SystemExit(f"raw home path survived normalization: {log_rel}")
        out = ROOT / out_rel
        header = (f"# {track} blinded audit summary ({out.stem})\n\n"
                  f"Source log: `$HOME/Projects/expedition/{log_rel}` (SHA-256 `{sha256(log)}`).\n"
                  f"Final auditor message extracted verbatim; raw home paths normalized to `$HOME`.\n\n")
        out.write_text(header + text.rstrip() + "\n", encoding="utf-8")
        hashes.append((out_rel, sha256(out)))
        print(f"===== {track} | {log_rel} | final verdict block =====")
        print(verdict_block(text))
        print()
    print("===== SHA-256 of saved summaries =====")
    for rel, digest in hashes:
        print(f"{digest}  {rel}")


if __name__ == "__main__":
    main()
