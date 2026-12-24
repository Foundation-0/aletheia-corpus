import sys,time; sys.path.insert(0,'.'); sys.dont_write_bytecode=True
from bridge5_fibre_pricing import *
def size(t): return 1+size(t[2])+size(t[3]) if t[0]==1 else 1
L=parse(sys.argv[1]); n=max(L).bit_length(); t=time.time(); r=solve_lp(L,n); a=time.time()-t
c=r['oracle'].certificate(r['w'],r['v'],sym=True); b=time.time()-t
p,tot=period(r)
s=(None,[],None)
if r['v']<Fr(1,2) and n<=9: s=strictness(r)
print(sys.argv[1],r['v'],'lp %.1f'%a,'cert',size(c),'%.1f'%b,'period',len(p),sum(c for _,c in p),tot,'strict',s[0],s[2],'tight',len(s[1]),'%.1f'%(time.time()-t),'gen',r['generated'],'nodes',r['nodes'],flush=True)
