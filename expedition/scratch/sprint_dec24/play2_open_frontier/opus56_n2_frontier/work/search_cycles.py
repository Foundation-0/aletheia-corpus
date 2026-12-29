"""Search B: weighted blow-ups of even cycles C_{2k} (and C_{2k} plus chords absent).

C_{2k} with 2k not divisible by 3 has chi'_s = 4 = floor(4^2/4) with fractional
value 2k/3 < 4: the integrality gap that any counterexample needs.  We blow up
cycle vertices with weights 1..WMAX and test theta in THETAS.
"""
import sys, itertools, time
from sci import colorable

KS = [int(x) for x in sys.argv[1].split(",")]
WMAX = int(sys.argv[2])
THETAS = set(int(x) for x in sys.argv[3].split(","))

t0 = time.time()
for L in KS:
    seen = set()
    tested = 0
    for w in itertools.product(range(1, WMAX + 1), repeat=L):
        # dihedral canonical form
        rots = [w[i:] + w[:i] for i in range(L)]
        rw = w[::-1]
        rots += [rw[i:] + rw[:i] for i in range(L)]
        cw = min(rots)
        if cw in seen:
            continue
        seen.add(cw)
        deg = [w[(i - 1) % L] + w[(i + 1) % L] for i in range(L)]
        th = max(deg[i] + deg[(i + 1) % L] for i in range(L))
        if th not in THETAS:
            continue
        k = th * th // 4
        m = sum(w[i] * w[(i + 1) % L] for i in range(L))
        if m <= k:
            continue
        base = [0]
        for i in range(L):
            base.append(base[-1] + w[i])
        E = []
        for i in range(L):
            j = (i + 1) % L
            for a in range(w[i]):
                for b in range(w[j]):
                    x, y = base[i] + a, base[j] + b
                    E.append((min(x, y), max(x, y)))
        tested += 1
        if not colorable(base[-1], E, k):
            print("COUNTEREXAMPLE", L, w, th, flush=True)
    print(f"C_{L}: tested {tested} weightings, {time.time()-t0:.0f}s", flush=True)
