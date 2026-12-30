"""Split over-long prose paragraphs at sentence boundaries into chunks under 400 chars."""
import re, sys
from pathlib import Path

LIMIT = 380
SENT = re.compile(r'(?<=[.!?])\s+(?=[A-Z*`(\[\d])')

def split_para(text):
    if len(text) <= LIMIT:
        return [text]
    # split into sentences
    parts = SENT.split(text)
    chunks, cur = [], ''
    for p in parts:
        if not cur:
            cur = p
        elif len(cur) + 1 + len(p) <= LIMIT:
            cur += ' ' + p
        else:
            chunks.append(cur)
            cur = p
    if cur:
        chunks.append(cur)
    return chunks

for path in sys.argv[1:]:
    p = Path(path)
    lines = p.read_text().splitlines()
    out, buf, fence = [], [], False
    def flush():
        if not buf:
            return
        block = '\n'.join(l for l, _ in buf)
        is_table = all(l.lstrip().startswith('|') for l, _ in buf)
        if is_table or len(block) <= LIMIT or fence:
            out.extend(l for l, _ in buf)
        else:
            first = buf[0][0]
            m = re.match(r'^(\s*(?:[-*]|\d+\.)\s+)', first)
            prefix = m.group(1) if m else ''
            chunks = split_para(block)
            for i, ch in enumerate(chunks):
                if i:
                    out.append('')
                if prefix:
                    out.append(prefix + ch)
                else:
                    out.append(ch)
        buf.clear()
    for n, l in enumerate(lines, 1):
        if re.match(r'^\s*```', l):
            flush()
            fence = not fence
            out.append(l)
            continue
        if fence:
            out.append(l)
            continue
        if not l.strip():
            flush()
            out.append('')
            continue
        buf.append((l, n))
    flush()
    p.write_text('\n'.join(out) + '\n')
    print('rewrote', path)
