"""Exact finite checks for the bank theorem, plus the recorded bank probes. Integers only."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import hashlib
import json
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, gcd
from statistics import median
from common import HERE, need

STEP0 = HERE.parent / 'eim1_visual_timing' / 'step0_sm86_calibration'


def degree(banks):
    return max(Counter(banks).values())


def separable(rows, mod):
    """rows[j][w] = u(w) + v(j) mod `mod`: the only maps reachable as [lane register + immediate]."""
    return all((r[w] - r[0] - rows[0][w] + rows[0][0]) % mod == 0 for r in rows for w in range(len(r)))


def main():
    n = 0
    for k in range(1, 7):
        M = 1 << k
        for s, W, c in product(range(2 * M), range(1, M + 1), (0, 1, 3)):
            d = degree((s * w + c) % M for w in range(W))
            need(d == -(-W * gcd(s, M) // M), 'fibre formula')
            need(W < M or (d == 1) == (s % 2 == 1), 'full warp needs an odd stride')
            n += 1
    print('T2.1 affine conflict degree = ceil(W gcd(s,2^k) / 2^k); full warp conflict-free iff s odd:', n, 'cases')

    n = 0
    for k, W, rows in ((1, 1, 2), (1, 2, 2), (2, 2, 2), (2, 3, 1), (2, 4, 1), (3, 3, 1)):
        M = 1 << k
        good = sum(all(len(set(m[r * W:(r + 1) * W])) == W for r in range(rows)) for m in product(range(M), repeat=rows * W))
        need(good == (factorial(M) // factorial(M - W)) ** rows, 'count')
        n += M ** (rows * W)
    print('T2.2 conflict-free iff every row is injective; count ((2^k)!/(2^k-W)!)^rows:', n, 'maps enumerated')

    n = 0
    for k in range(1, 8):
        M = 1 << k
        for h in range(M):
            free = separable([[w for w in range(M)], [w ^ h for w in range(M)]], M)
            need(free == (h in (0, M // 2)), 'xor mask')
            need(degree(w ^ h for w in range(M)) == 1, 'a lane-wise xor keeps the row conflict-free')
            n += 1
    print('T2.3 bank(w xor h) is reachable with zero ALU iff h in {0, 2^(k-1)}:', n, 'masks')

    # Compact storage, pitch P = 4, 4 banks, 4 lanes: every within-row arrangement of every row.
    perms, found, sep = list(permutations(range(4))), 0, 0
    for pis in product(perms, repeat=4):
        conflict_free = all(len({p[j] for p in pis}) == 4 for j in range(4))
        lane_free = all(p == pis[0] for p in pis)
        full = separable([[4 * w + pis[w][j] for w in range(4)] for j in range(4)], 1 << 30) if conflict_free or lane_free else False
        need(full == lane_free, 'zero ALU on compact storage forces identical rows')
        found += conflict_free
        sep += conflict_free and full
    need(found == 576 and sep == 0, 'latin squares')
    print('T2.4 compact P=4: 331776 layouts, 576 conflict-free (the Latin squares), 0 of them zero-ALU')

    n = 0
    for k in range(1, 6):
        for m in (k, k + 1, k + 2):
            P, M = 1 << m, 1 << k
            seen = set()
            for j in range(P):
                addr = [(w * P | w) ^ j for w in range(M)]
                need(degree(a % M for a in addr) == 1 and all(w * P <= a < (w + 1) * P for w, a in enumerate(addr)), 'one xor')
                seen.update(addr)
                n += 1
            need(len(seen) == P * M, 'storage bijection')
    print('T2.5 one XOR on a lane register is conflict-free with zero padding for P = 2^m >= 2^k:', n, 'columns')

    for k in range(1, 7):
        M = 1 << k
        for P in range(1, 4 * M):
            for W in (M // 2, M):
                p = next(p for p in range(M + 1) if degree((w * (P + p)) % M for w in range(W)) == 1)
                need(W < M or p == (P + 1) % 2, 'least padding')
                need(p <= 1, 'one word is always enough')
    print('T2.6 least padding for a full warp: 0 words if the pitch is odd, 1 word per row if even')

    blob = (STEP0 / 'sm86_bank_stride_probes.json').read_bytes()
    pins = dict(reversed(x.split(maxsplit=1)) for x in (STEP0 / 'SHA256SUMS').read_text().splitlines())
    pins = {a.lstrip('*./'): b for a, b in pins.items()}
    need(pins['sm86_bank_stride_probes.json'] == hashlib.sha256(blob).hexdigest(), 'probe hash')
    worst, base = F(0), None
    print('T2.7 recorded pointer chase, 1024 dependent loads. Law: cycles = 23650 + 2 * 1024 * (degree - 1)')
    for t in json.loads(blob)['trials']:
        s, off = t['id'], int(t['id'] in (31, 62))
        words = [(lane + off) * s for lane in range(32)]
        if t['mode'] == 'xor':
            words = [x ^ (x >> 5) ^ (x >> 10) for x in words]
        d, y = degree(x % 32 for x in words), median(t['samples'])
        law = 23650 + 2048 * (d - 1)
        e = F(law, y) - 1
        worst = max(worst, abs(e))
        if s in (1, 31, 32, 33, 34, 62):
            print(f"  stride {s:2d} {t['mode']:6s} degree {d:2d} measured {y / 1024:.3f} law {law / 1024:.3f} error {float(100 * e):+.3f}%")
    need(worst < F(1, 500), 'conflict law')
    print(f'  worst error over all 18 cells {float(100 * worst):.3f}%')


if __name__ == '__main__':
    main()
