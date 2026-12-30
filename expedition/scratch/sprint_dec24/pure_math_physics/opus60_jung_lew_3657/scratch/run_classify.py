import random, sys
from math import comb
from classify import partitions, flex_certificate
from fl import dimS
from multiprocessing import Pool
def job(args):
    d, N = args
    rng = random.Random(N * 1000 + d); out = []
    m = N - d - 1
    for ns in partitions(N, minpart=2):
        if len(ns) < 2 or ns[0] > m: continue
        c = sum(comb(n, 2) for n in ns)
        if comb(m + 1, 2) - c < 0: continue
        regA = len(ns) < 2 or ns[0] + ns[1] <= m + 2
        S = dimS(ns, d, rng); s0 = comb(m + 1, 2) - c
        rigid = (S == s0)
        cert = None if rigid else flex_certificate(ns, d)
        out.append((d, ns, rigid, regA, cert))
    return out
if __name__ == "__main__":
    dmax = int(sys.argv[1])
    jobs = [(d, N) for d in range(2, dmax + 1) for N in range(d + 2, comb(d + 2, 2) + 1)]
    stats = {}
    with Pool(15) as pool:
        for res in pool.imap_unordered(job, jobs):
            for d, ns, rigid, regA, cert in res:
                st = stats.setdefault(d, [0, 0, 0, 0])
                st[0] += 1
                if not rigid:
                    st[1] += 1
                    if cert is None: st[2] += 1; print("NO-ELEM-CERT", d, ns, flush=True)
                    if regA: print("REGA-FLEX?!", d, ns, flush=True)
    for d in sorted(stats): print("d", d, "tuples(nonsingleton,Maxwell-ok)", stats[d][0], "flexible", stats[d][1], "uncertified", stats[d][2])
