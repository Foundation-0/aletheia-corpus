p='deliverable/coupled_ccd_solver.py'; s=open(p).read()
def rep(a,b,k=1):
    global s
    if s.count(a)!=k: raise SystemExit(f'{s.count(a)} x {a[:60]}')
    s=s.replace(a,b)
rep("TIP = (0.0, 0.15, 0.5, 0.8)","TIP = (0.0, 0.15*8.0**-3, 0.15*8.0**-2, 0.15/8, 0.15, 0.5, 0.8)")
open(p,'w').write(s)
