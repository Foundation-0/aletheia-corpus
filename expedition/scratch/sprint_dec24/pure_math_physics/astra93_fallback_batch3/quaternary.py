"""Produce and verify exact primal witnesses for the unsplit GF(4) LP."""
from fractions import Fraction as F
import json
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] / 'codex_ultra_blitz_dec29'
SWEEP = ROOT / 'opus08_sub200_qldpc_f4_w188/trackB/hsplit_sweep_results.jsonl'


def check(test, message):
    if not test:
        raise ValueError(message)


def column(n, x):
    values = [1, 3*n-4*x]
    for j in range(1, n):
        v = (3*n-4*x-2*j)*values[j] - 3*(n-j+1)*values[j-1]
        check(v % (j+1) == 0, 'recurrence')
        values.append(v//(j+1))
    return values


def optimize(K, indices):
    # Packing LP from the zero vertex. Bland tie breaking.
    width = len(K)
    basis = list(range(width, width+len(indices)))
    rows = [[F(-col[j]) for col in K] + [F(j == l) for l in indices] + [F(1)]
            for j in indices]
    objective = [F(-1)]*width + [F(0)]*(len(indices)+1)
    while True:
        c = next((i for i, z in enumerate(objective[:-1]) if z < 0), None)
        if c is None:
            return {i: row[-1] for i, row in zip(basis, rows) if i < width and row[-1]}
        r = min((i for i, row in enumerate(rows) if row[c] > 0),
                key=lambda i: (rows[i][-1]/rows[i][c], basis[i]))
        pivot = [x/rows[r][c] for x in rows[r]]
        for row in rows + [objective]:
            if row[c]:
                row[:] = [a-row[c]*b for a, b in zip(row, pivot)]
        rows[r], basis[r] = pivot, c


def witness(n, k, d):
    total = 4**k-1
    # K[0] in each column represents the cap sum A <= total.
    norm = column(n, 0)
    K = [[F(-1, total)] + [F(x, y) for x, y in zip(column(n, i)[1:], norm[1:])]
         for i in range(d, n+1)]
    active = list(range(6))
    while True:
        x = optimize(K, active)
        check(sum(x.values()) == total and min(x.values()) > 0, (n, k, d, 'size'))
        bad = [j for j in range(1, n+1) if 1+sum(v*K[i][j] for i, v in x.items()) < 0]
        if not bad:
            break
        check(not set(active).intersection(bad), 'bad pivot')
        active.append(bad[0])
    A = {i+d: v for i, v in x.items()}
    # Independent convolution over every nonzero support column, all degrees.
    mac = [F(comb(n, j)*3**j) for j in range(n+1)]
    for i, v in A.items():
        plus = [comb(n-i, j)*3**j for j in range(n-i+1)]
        for l in range(i+1):
            mul = (-1)**l*comb(i, l)
            for j, p in enumerate(plus):
                mac[l+j] += v*(mul*p)
    check(min(mac) >= 0 and mac[0] == total+1, (n, k, d, 'MacWilliams'))
    print(n, k, d, ' '.join(f'{i}={v}' for i, v in sorted(A.items())), flush=True)


if __name__ == '__main__':
    entries = [json.loads(s, parse_float=str) for s in SWEEP.read_text().splitlines()]
    check(len(entries) == len({(r['n'], r['k']) for r in entries}) == 3490, 'coverage')
    cells = sorted((r['n'], r['k'], e['d']) for r in entries for e in r['exclusions']
                   if e['ordinary'] == 'feasible')
    check(len(cells) == 22, 'strict labels')
    for cell in cells:
        witness(*cell)
