import sys, time
sys.path.insert(0,".")
import mu_lib as M

for n in [2,3,4,5,6,7,8,9,10,12,15,16,17,20,21,25,28,30,33,35,40,45,49,65]:
    t0=time.time()
    bm, bc = M.brute_mu(n)
    em, ew = M.exact_mu_r2(n)
    # verify witness direct
    if ew is not None:
        # normalize witness maybe direct check
        wmn = M.direct_min_norm(ew, n)
    else:
        wmn = None
    ok = (bm==em) and (ew is None or wmn==em)
    print(f"n={n}: brute={bm} alg={em} witness={ew} direct_witness_mn={wmn} ok={ok} time={round(time.time()-t0,2)}", flush=True)
