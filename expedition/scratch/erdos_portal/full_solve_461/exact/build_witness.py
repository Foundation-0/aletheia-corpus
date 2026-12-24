"""Turn exact_min output (beta for primes <= t/2) into an explicit integer witness n
with f(n,t) = F(t): large primes (t/2 < p < t) are placed greedily in the ruler model,
then n is assembled by CRT.  Pure integers, no floats."""
import sys, re
def primes_below(t):
    return [p for p in range(2, t) if all(p % d for d in range(2, int(p**0.5) + 1))]
def kcap(p, t):
    k, q = 0, 1
    while q <= t:
        q *= p; k += 1
    return k, q
def vcap(m, p, k):
    v = 0
    while v < k and m % p == 0:
        m //= p; v += 1
    return v
def classes(t, beta):
    vecs = []
    for x in range(1, t + 1):
        vecs.append(tuple(vcap(x + b, p, kcap(p, t)[0]) for p, b in sorted(beta.items())))
    return len(set(vecs))
def crt(res):
    n, M = 0, 1
    for r, q in res:
        # solve n' = n mod M, n' = r mod q
        k = ((r - n) * pow(M, -1, q)) % q
        n, M = n + M * k, M * q
    return n % M, M
def build(line):
    t = int(re.search(r"t=(\d+)", line).group(1))
    F = int(re.search(r" F=(\d+)", line).group(1))
    beta = {int(p): int(b) for p, b, q in re.findall(r" (\d+):(\d+)/(\d+)", line)}
    for p in primes_below(t):
        if p in beta:
            continue
        k, q = kcap(p, t)
        best = None
        for b in range(q):
            beta[p] = b
            c = classes(t, beta)
            if best is None or c < best[0]:
                best = (c, b)
        beta[p] = best[1]
    n, M = crt([(beta[p], kcap(p, t)[1]) for p in primes_below(t)])
    return t, F, n, classes(t, beta)
if __name__ == "__main__":
    for line in open(sys.argv[1]):
        if not line.startswith("t="):
            continue
        t, F, n, c = build(line)
        print(t, F, n, c, "OK" if c == F else "MISMATCH")
