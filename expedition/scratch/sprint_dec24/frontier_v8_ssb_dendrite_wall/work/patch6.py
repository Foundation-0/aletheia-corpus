p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,k=1):
    global s
    if s.count(a)!=k: raise SystemExit(f'{s.count(a)} x {a[:60]}')
    s=s.replace(a,b)
rep("            if np.isfinite(nt) and nt < (1 - 0.1*lam)*nr:","            if np.isfinite(nt) and nt < max(50*nr, 1e-6):   # blocked flaws need a non-monotone path")
rep("tol=1e-10, itmax=120","tol=1e-10, itmax=45")
rep("            lam *= 0.5\n        if best is None:","            lam *= 0.25\n        if best is None:")
open(p,'w').write(s)
