"""Shared loader: static schedules and shuffled-phase medians from step0b_static_cp_async (read-only)."""
import csv
import hashlib
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
T0 = HERE.parent / 'eim1_visual_timing' / 'step0b_static_cp_async'
FIT_N = (1, 16, 64)


class CheckError(Exception):
    pass


def need(ok, msg):
    """Runtime check that survives -O (no bare asserts anywhere)."""
    if not ok:
        raise CheckError(msg)


def verify_inputs():
    """Pin every consumed input to the hashes recorded at acquisition time."""
    n = 0
    for line in (T0 / 'SHA256SUMS').read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        name = name.lstrip('*./')
        if name in ('programs.csv', 'samples.csv', 'instructions.csv', 'measured_static.csv', 'measured_fence.csv',
                    'depth.csv', 'speedups.csv', 'isolation/samples.csv', 'isolation/contrast.csv', 'generate.py'):
            need(hashlib.sha256((T0 / name).read_bytes()).hexdigest() == digest, 'changed input ' + name)
            n += 1
    need(n >= 8, f'only {n} inputs pinned')
    return n


def rows(name):
    with (T0 / name).open(newline='') as fh:
        yield from csv.DictReader(fh)


def ops_of(code, waits, b):
    """Rebuild the exact op stream R / wait K / W from the order string and the literal wait digits.

    Independent of generate.py: waits are placed by the prefix-completion rule and each literal is checked.
    """
    out, digits = [], iter(waits)
    r = w = done = 0
    for c in code:
        if c == 'R':
            need(r - w < b, 'slot reuse before sink')
            if r - done == 8:
                k = int(next(digits))
                out.append(('Q', k))
                done = r - k
            out.append(('R', r % b))
            r += 1
        else:
            need(w < r, 'sink before read')
            if done <= w:
                k = int(next(digits))
                out.append(('Q', k))
                done = r - k
                need(done > w, 'wait does not cover tile')
            out.append(('W', w % b))
            w += 1
    need(next(digits, None) is None and r == w, 'unused waits')
    return tuple(out)


def programs():
    out = []
    for x in rows('programs.csv'):
        p = dict(id=int(x['id']), arm=x['arm'], n=int(x['n']), b=int(x['b']), order=x['order'], param=int(x['param']),
                 read=int(x['read_bytes']), sink=int(x['sink_bytes']), kernel=int(x['kernel']))
        p['ops'] = ops_of(x['program'], x['waits'], p['b'])
        out.append(p)
    return out


def medians(kernels):
    """Shuffled-phase medians for the requested kernels only; other rows are never parsed into the result."""
    want, acc = set(kernels), {}
    for x in rows('samples.csv'):
        if x['phase'] == 'shuffle' and int(x['kernel']) in want:
            acc.setdefault(int(x['kernel']), []).append(int(x['cycles']))
    need(all(len(v) == 31 for v in acc.values()) and set(acc) == want, 'sample coverage')
    return {k: median(v) for k, v in acc.items()}
