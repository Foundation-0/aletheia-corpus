import sys
from pathlib import Path

for path in sys.argv[1:]:
    lines = Path(path).read_text().splitlines()
    print('===', path, '===')
    buf = []
    def flush():
        if not buf:
            return
        text = '\n'.join(l for l, _ in buf)
        is_table = all(l.lstrip().startswith('|') for l, _ in buf)
        if not is_table and len(text) > 420:
            print(f'LINE {buf[0][1]}..{buf[-1][1]} len={len(text)}')
            for l, n in buf:
                print(f'  {n}: {l}')
        buf.clear()
    for n, l in enumerate(lines, 1):
        if not l.strip():
            flush()
            continue
        buf.append((l, n))
    flush()
