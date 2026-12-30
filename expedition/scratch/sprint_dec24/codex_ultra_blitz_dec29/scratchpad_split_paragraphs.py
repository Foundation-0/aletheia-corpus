#!/usr/bin/env python3
"""Split over-long prose blocks (A8) at sentence boundaries, text-preserving."""
import re
import sys
from pathlib import Path

LIMIT = 400  # safety margin under the 420 gate limit
SENT_SPLIT = re.compile(r'(?<=[.!?])\s+(?=[A-Z0-9*$"(\[])')


def split_text(text):
    """Split one long line into sentence units."""
    return [s for s in SENT_SPLIT.split(text) if s]


def pack(units, join):
    """Greedy-pack units into blocks each <= LIMIT chars."""
    blocks, cur = [], ''
    for u in units:
        candidate = u if not cur else cur + join + u
        if len(candidate) <= LIMIT:
            cur = candidate
        else:
            if cur:
                blocks.append(cur)
            # A single unit longer than LIMIT: hard-split at word boundaries.
            while len(u) > LIMIT:
                cut = u.rfind(' ', 0, LIMIT)
                if cut <= 0:
                    cut = LIMIT
                blocks.append(u[:cut])
                u = u[cut:].lstrip()
            cur = u
    if cur:
        blocks.append(cur)
    return blocks


def process(path):
    lines = path.read_text().splitlines()
    out = []
    i = 0
    n = len(lines)
    while i < n:
        line = lines[i]
        if not line.strip():
            out.append(line)
            i += 1
            continue
        # Collect the block of consecutive non-blank lines.
        j = i
        while j < n and lines[j].strip():
            j += 1
        block = lines[i:j]
        joined = '\n'.join(block)
        is_table = all(l.lstrip().startswith('|') for l in block)
        is_fence = any(l.lstrip().startswith('```') for l in block)
        is_heading = all(l.lstrip().startswith('#') for l in block)
        if is_table or is_fence or is_heading or len(joined) <= LIMIT:
            out.extend(block)
        else:
            # Split into units: each line is a unit; over-long lines split
            # at sentence boundaries first.
            units = []
            for l in block:
                if len(l) > LIMIT:
                    units.extend(split_text(l))
                else:
                    units.append(l)
            for b in pack(units, '\n'):
                out.extend(b.split('\n'))
                out.append('')
            if out and out[-1] == '':
                out.pop()
        i = j
    path.write_text('\n'.join(out) + '\n')


for name in sys.argv[1:]:
    process(Path(name))
    print('processed', name)
