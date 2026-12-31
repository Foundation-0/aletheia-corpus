import sys, time, itertools
from math import comb
import proto2 as P
D = int(sys.argv[1]); TM = int(sys.argv[2])
def cert_ov(ns, m, tm):
    subs = set()
    for t in range(2, min(len(ns), tm) + 1):
        for T in itertools.combinations(ns, t): subs.add(T)
    for T in sorted(subs):
        if sum(comb(n, 2) for n in T) > P.ub_overlap(T, m): return T
    return None
t0 = time.time()
for d in range(2, D + 1):
    mism = 0; tsz = {}; red = 0
    for N in range(d + 2, (comb(d + 2, 2) if d >= 3 else 7)):
        m = N - d - 1
        for ns in sorted(P.parts(N, N, 2), key=len):
            if sum(comb(x, 2) for x in ns) > comb(m + 1, 2): continue
            rp = any(P.status(d, x) for x in P.preds(ns))
            c = cert_ov(ns, m, TM)
            if rp:
                P.W[(d, ns)] = True
                if c is not None: mism += 1; print("CERT-ON-RIGID", d, ns, c)
            else:
                if c is None:
                    c2 = P.cert(ns, m)
                    if c2 is None: P.W[(d, ns)] = True; continue
                    red += 1; print("needs reducible/bigger T", d, ns, c2); P.W[(d, ns)] = False; continue
                P.W[(d, ns)] = False; tsz[len(c)] = tsz.get(len(c), 0) + 1
    print("d", d, "mismatch", mism, "Tsize-hist", tsz, "nonoverlap", red, "t", round(time.time() - t0, 1), flush=True)
