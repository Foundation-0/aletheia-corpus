#!/usr/bin/env python3
"""Extract EIM-1 records from the session transcript (read-only).

usage: transcript_extract.py TRANSCRIPT_FULL OUT_TXT
Writes one block per matching record: '### L<line> step=<n> <source>/<type> <time>'.
"""
import json
import re
import sys

PAT = re.compile(
    r"EIM-?1|eim1|Sonnet for Another|daughter[- _]poetry|Daughter|Linnaeus|KG-?335|LPI-?33[58]",
    re.I,
)


def body(rec):
    parts = []
    for key in ("content", "thinking"):
        if rec.get(key):
            parts.append(f"[{key}] {rec[key]}")
    if rec.get("tool_calls"):
        parts.append("[tool_calls] " + json.dumps(rec["tool_calls"], ensure_ascii=False))
    return "\n".join(parts)


def main(src, dst):
    n = 0
    with open(src, encoding="utf-8") as f, open(dst, "w", encoding="utf-8") as out:
        for line_no, line in enumerate(f, 1):
            rec = json.loads(line)
            text = body(rec)
            if not PAT.search(text) or rec.get("created_at", "") < "2026-12-23":
                continue
            n += 1
            out.write(
                f"### L{line_no} step={rec.get('step_index')} {rec.get('source')}/{rec.get('type')} "
                f"{rec.get('created_at')} len={len(text)}\n{text}\n\n"
            )
    print(n)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
