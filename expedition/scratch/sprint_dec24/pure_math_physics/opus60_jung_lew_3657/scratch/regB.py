import random, sys
from math import comb
from fl import dimS, conj
from multiprocessing import Pool
def partitions(n, maxpart):
    if n == 0:
        yield (); return
    for f in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - f, f):
            yield (f,) + rest
def job(d):
    rng = random.Random(d); out = []; memo = {}
    for r in range(1, d - 1):
        z = d + 1 - r
        for rest in partitions(r, r):
            for n2 in range(max(rest[0], d + 1 - r), 200):
                for n1 in range(n2, 400):
                    N = n1 + n2 + r; m = N - d - 1
                    if n1 > m: break
                    if n1 + n2 > comb(z + 1, 2) + 6: break
                    ns = (n1, n2) + rest
                    c = sum(comb(n, 2) for n in ns); s0 = comb(m + 1, 2) - c
                    if s0 < 0: continue
                    S = dimS(ns, d, rng)
                    pred, arg = conj(ns, d, rng, memo)
                    br = n1 + n2 >= comb(z + 1, 2)
                    out.append((d, ns, S, s0, pred, arg, br))
                if n2 + n2 > comb(z + 1, 2) + 6: break
    return out
if __name__ == "__main__":
    ds = [int(x) for x in sys.argv[1:]]
    with Pool(len(ds)) as pool:
        for res in pool.imap_unordered(job, ds):
            nflex = 0
            for (d, ns, S, s0, pred, arg, br) in res:
                flag = []
                if S != pred: flag.append("CONJFAIL")
                if (S > s0) and br: flag.append("FLEX_DESPITE_BR")
                if (S == s0) and not br: flag.append("RIGID_DESPITE_noBR")
                if flag or S > s0:
                    print(d, ns, "S", S, "s0", s0, "pred", pred, arg, "BR" if br else "noBR", *flag, flush=True)
            print("done d", res[0][0] if res else None, len(res), flush=True)
