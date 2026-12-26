"""Wilson-hit control and Wilson-pair statistics from oracle-A hits (exact integers).

Usage: python3 -I wilson_pairs.py X HITS PMAX
1. Control: for every prime p <= sqrt(X-1) the hit (p-1, p) must be present,
   with v >= 2 exactly for the Wilson primes (5, 13, 563 below 2*10^13).
2. Statistic: for primes 5 <= p <= PMAX with p^3 <= X-1, count those whose
   (p-1)!+1 has a prime factor q with p < q < p^2 (Wilson pair criterion).
Exit 0 iff the control passes.
"""
import sys


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    i = 2
    while i * i <= n:
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
        i += 1
    return [i for i in range(n + 1) if s[i]]


def main():
    X, path, PMAX = int(sys.argv[1]), sys.argv[2], int(sys.argv[3])
    R = 1
    while (R + 1) * (R + 1) <= X - 1:
        R += 1
    wil = {}
    pairs = {}
    with open(path) as fh:
        for line in fh:
            n, q, v = (int(t) for t in line.split())
            if n == q - 1:
                wil[q] = v
            else:
                pairs.setdefault(n + 1, []).append(q)
    ps = primes_upto(R)
    bad = 0
    missing = [p for p in ps if p not in wil]
    extra = [q for q in wil if q > R]
    sq = sorted(p for p in wil if wil[p] >= 2)
    if missing or extra:
        bad = 1
    if sq != [5, 13, 563]:
        bad = 1
    print("wilson_hits_primes_le_%d=%d missing=%d extra_beyond=%d squares=%s" % (R, len(ps), len(missing), len(extra), sq))
    lim = min(PMAX, R)
    tot = 0
    good = 0
    for p in ps:
        if p < 5 or p > lim or p * p * p > X - 1:
            continue
        tot += 1
        if any(p < q < p * p for q in pairs.get(p, [])):
            good += 1
    print("primes_5_to_%d=%d with_q_in_(p,p^2)=%d" % (lim, tot, good))
    print("WILSON_CONTROL %s" % ("PASS" if bad == 0 else "FAIL"))
    raise SystemExit(bad)


if __name__ == "__main__":
    main()
