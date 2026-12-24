#!/usr/bin/env python3
"""Driver A: build certificates (evenk_cert.py) and run exact modular search (msearch_A) over
[0, n_high] for each (t,k); every survivor of the modular filter is re-checked with exact bigints."""
import sys, json, subprocess
from math import prod
import evenk_cert, lam_bracket
BIN = sys.argv[1]; OUT = sys.argv[2]; t = int(sys.argv[3]); ks = [int(x) for x in sys.argv[4].split(",")]
P2 = 2305843009213693921
if not lam_bracket.isprime(P2) or not lam_bracket.isprime(2**61 - 1):
    raise SystemExit("prime check failed")
F = lambda a, k: prod(range(a + 1, a + k + 1))
res = []
for k in ks:
    c = evenk_cert.certificate(k, t)
    N = t * t; S = 40
    alo, ahi = lam_bracket.lam(N, k, S)
    if not (alo ** k <= N << (S * k) < ahi ** k):
        raise SystemExit("bracket failed")
    nh = max(c["n_high"], 0)
    p = subprocess.run([BIN, str(k), str(N), "0", str(nh), str(alo), str(ahi), str(S), str(P2)],
                       capture_output=True, text=True, check=True)
    surv = []
    for line in p.stdout.splitlines():
        if line.startswith("SURVIVOR"):
            d = dict(x.split("=") for x in line.split()[1:])
            n, m = int(d["n"]), int(d["m"])
            surv.append({"n": n, "m": m, "exact": F(m, k) == N * F(n, k) and m >= n + k})
    done = [l for l in p.stdout.splitlines() if l.startswith("DONE")]
    rec = {"t": t, "N": N, "k": k, "Y0": c["Y0"], "n_high": nh, "cert_points": c["cert_points"],
           "D": c["D"], "beta": c["beta"], "search_done": done[0] if done else None,
           "survivors": surv, "exact_solutions": [s for s in surv if s["exact"]]}
    res.append(rec)
    print(json.dumps({x: rec[x] for x in ("N", "k", "n_high", "search_done", "exact_solutions")}), flush=True)
json.dump(res, open(OUT, "w"), indent=1)
