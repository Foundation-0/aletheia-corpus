#!/usr/bin/env python3
"""List formula spans seen in transcript records but in no corpus file (read-only).

usage: transcript_formulas.py RECORDS_TXT CORPUS_FILE...
"""
import re
import sys

SPAN = re.compile(r"\$\$?([^$\n]{4,200})\$\$?|`([^`\n]{4,160})`")
MATHY = re.compile(r"=|≤|≥|\\le|\\ge|<|>|\\ln|\\log|\\sum|\\max|\\min|\\frac|\\varphi|\\pi|\^|→|\\sqrt|≈|\\approx")
SKIP = re.compile(r"/home/|\.py|\.md|\.json|\.lean|http|sha|SHA|--|\bgit\b|session|python|export |^\s*\{|\\n|toolAction")


def norm(s):
    return re.sub(r"[\s\\`$*]+", "", s)


def main(records, corpus_paths):
    corpus = norm("".join(open(p, encoding="utf-8", errors="replace").read() for p in corpus_paths))
    seen = {}
    head = ""
    for line in open(records, encoding="utf-8"):
        if line.startswith("### L"):
            head = line.split()[1]
            continue
        for m in SPAN.finditer(line):
            s = m.group(1) or m.group(2)
            if not MATHY.search(s) or SKIP.search(s):
                continue
            k = norm(s)
            if k and k not in corpus and k not in seen:
                seen[k] = (head, s)
    for head, s in seen.values():
        print(head, s)
    print(len(seen), file=sys.stderr)


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2:])
