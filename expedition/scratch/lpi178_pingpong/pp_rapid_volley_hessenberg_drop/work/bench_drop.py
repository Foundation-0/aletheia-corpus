import sys, time
sys.path.insert(0,".")
import mu_lib as M
for m in [16,17,18,19,20,22,25,30]:
    n=m**3+1; t=m*m
    t0=time.time()
    w=M.has_mu_ge_r2(n,t)
    print(f"m={m} n={n} t={t} has_mu_ge={w} time={round(time.time()-t0,2)}", flush=True)
