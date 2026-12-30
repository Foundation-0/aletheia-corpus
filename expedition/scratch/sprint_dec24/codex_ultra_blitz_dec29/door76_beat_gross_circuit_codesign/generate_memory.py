"""Propose physical upper witnesses. The independent replay proves lower bounds."""
from pathlib import Path
import json
import sys
from distance import read, sector, run
from lift import options


def two(F, synd, opts):
    # Keep detector slices 0 and 1. The closing slice follows by total parity.
    n = max(synd).bit_length()
    L, R = {0: ()}, {0: ()}
    for i in sorted(F, key=lambda i: -len(opts[i])):
        if len(L) > len(R):
            L, R = R, L
        variants = {}
        for m, event in opts[i].items():
            variants[m ^ ((m ^ synd[i]) << n)] = (0, event)
            variants[m << n] = (1, event)
        L = {u ^ v: parts + (a,) for u, parts in L.items() for v, a in variants.items()}
    for x, left in L.items():
        if x in R:
            combined = left + R[x]
            return [sorted(a for j, a in combined if j == r) for r in range(2)]
    return None


def solve(c, ticks, p, side, rec):
    w, top = rec['interval']
    if w != top:
        raise ValueError('Needs exact one-round input')
    r = rec['projected_min']
    if r < w:
        cols, pair, times = sector(c, ticks, p, side)
        opts, _ = options(c, ticks, side, cols, pair, times)
        synd = [v[1] for v in cols]
        # Probe just the projected minimum in two rounds. If this does
        # not improve the witness, retain the single-round upper bound.
        # Completeness comes from the separate arbitrary-horizon checker.
        paths, _ = run(cols, r, 0)
        for path in paths:
            history = two(path, synd, opts)
            if history:
                for row in history:
                    if len({(t, tuple(q)) for t, q, _ in row}) != len(row):
                        raise ValueError('location collision')
                return dict(distance=r, rounds=history)
    return dict(distance=w, rounds=[rec['faults']])


def make(name):
    c, ticks, p = read(name)
    dist = json.loads(Path('results/distances', name + '.json').read_text())
    out = {}
    for side in 'XZ':
        a = out[side] = solve(c, ticks, p, side, dist[side])
        print(name, side, a['distance'], len(a['rounds']), flush=True)
    folder = Path('results/memory')
    folder.mkdir(exist_ok=True)
    (folder / (name + '.json')).write_text(json.dumps(out, indent=2) + '\n')


if __name__ == '__main__':
    for code in sys.argv[1:] or sorted(p.stem for p in Path('results/distances').glob('*.json')):
        make(code)
