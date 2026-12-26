import sys, time
from math import log, prod
from codom import nf_squarefree, primerange
ps = primerange(2, int(sys.argv[1]))
n = 1
for p in ps:
    n *= p
    if p < 5: continue
    t = time.time()
    b, S, k = nf_squarefree(n)
    L = log(n)
    print(f"y={p:4d} log n={L:8.2f} n/f={b} S={S} |S|={len(S)} A=log(n/f)/loglog n={log(b)/log(L):.3f} logR/(loglog)^2={log(b)/log(L)**2:.3f} t={time.time()-t:.1f}s k={k}", flush=True)
