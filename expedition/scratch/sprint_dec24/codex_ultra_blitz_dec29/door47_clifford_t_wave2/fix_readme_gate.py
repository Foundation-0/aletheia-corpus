#!/usr/bin/env python3
"""Transform staged README.md to pass verify_apros_gate.py --dupes --strict.

1. Replace em-dash table cell markers with the word none.
2. Convert every inline http(s) link to reference style so each URL
   appears exactly once (in the appended definitions).
3. Split paragraph blocks over 420 characters at line or sentence
   boundaries with blank lines.
"""

import re
import sys
from pathlib import Path

MAX = 420
TARGET = Path(sys.argv[1])

text = TARGET.read_text(encoding="utf-8")

# 1. em dash cells -> none
assert text.count("\u2014") == 35, text.count("\u2014")
text = text.replace("\u2014", "none")
text = text.replace(
    "A dash means no applicable figure located.",
    "An entry of none means no applicable figure was located.",
)

# 2. inline http links -> reference style
urls = {}


def repl(m):
    label_text, url = m.group(1), m.group(2)
    if url not in urls:
        urls[url] = "s%d" % (len(urls) + 1)
    return "[%s][%s]" % (label_text, urls[url])


text = re.sub(r"\[([^\[\]]+)\]\((https?://[^\s)]+)\)", repl, text)

defs = "\n\n".join("[%s]: %s" % (urls[u], u) for u in urls)
text = text.rstrip() + "\n\n## Source links\n\n" + defs + "\n"

# 3. split over-long blocks
SENT_SPLIT = re.compile(r"(?<=[.!?])\s+(?=[A-Z$`*])")


def split_line(line, prefix=""):
    """Split one long line at sentence boundaries into <=MAX pieces."""
    pieces = []
    rest = line
    while len(prefix) + len(rest) > MAX:
        cut = -1
        for m in SENT_SPLIT.finditer(rest):
            if len(prefix) + m.start() <= MAX - 40:
                cut = m.start()
            else:
                break
        if cut <= 0:
            # fall back to the last space within the limit
            limit = MAX - len(prefix) - 1
            cut = rest.rfind(" ", 0, limit)
            if cut <= 0:
                raise ValueError("cannot split: " + rest[:80])
        pieces.append(prefix + rest[:cut])
        rest = rest[cut:].lstrip()
        prefix = "  " if line.lstrip().startswith("* ") else ""
    pieces.append(prefix + rest)
    return pieces


blocks = text.split("\n\n")
out_blocks = []
in_fence = False
for block in blocks:
    fences = len(re.findall(r"^\s*```", block, re.M))
    if fences % 2 == 1:
        in_fence = not in_fence
    if fences or in_fence:
        out_blocks.append(block)
        continue
    lines = block.split("\n")
    is_table = all(l.lstrip().startswith("|") for l in lines)
    if is_table or len(block) <= MAX:
        out_blocks.append(block)
        continue
    # split at line boundaries first
    chunks = []
    cur = ""
    for line in lines:
        candidate = (cur + "\n" + line) if cur else line
        if len(candidate) <= MAX:
            cur = candidate
        else:
            if cur:
                chunks.append(cur)
            cur = line
    if cur:
        chunks.append(cur)
    final = []
    for chunk in chunks:
        if len(chunk) <= MAX:
            final.append(chunk)
        else:
            # single over-long line (or line group): split each line
            sub = []
            for line in chunk.split("\n"):
                if len(line) <= MAX:
                    sub.append(line)
                else:
                    sub.extend(split_line(line))
            # regroup sub lines into <=MAX chunks
            cur2 = ""
            for line in sub:
                candidate = (cur2 + "\n" + line) if cur2 else line
                if len(candidate) <= MAX:
                    cur2 = candidate
                else:
                    final.append(cur2)
                    cur2 = line
            if cur2:
                final.append(cur2)
    out_blocks.extend(final)

new_text = "\n\n".join(out_blocks)
if not new_text.endswith("\n"):
    new_text += "\n"
TARGET.write_text(new_text, encoding="utf-8")
print("urls:", len(urls))
print("blocks:", len(blocks), "->", len(out_blocks))
