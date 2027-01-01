import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'raw_t0/n1_chromatic7/oai/generator/lean/scripts/plane-coloring'))
from driver.tables import *
from pathlib import Path
from hashlib import sha256
@cache
def inv(g):
    return 2*RANK[inverse(PERMUTATIONS[g//2])]+(g&1)
@cache
def mul(g,h):
    return 2*RANK[compose(PERMUTATIONS[g//2],PERMUTATIONS[h//2])]+((g^h)&1)
@cache
def minim(t,g):
    return min(((mul(g,inv(h)),act) for h,act in w['types'][t]['stabilizer']),key=lambda p:(p[0]&1,p[0]//2))
def corner(z):
    if z==None: return [4]
    return z
def expand(d,s,a,b,c,e):
    if s>=len(sp): return [d,a//1024,0,a%1024,b%1024,4,4,4]
    out=[None]*4
    for r,(j,g,q,k) in enumerate(((sp[s][0],0,a,c),(sp[s][1],sp[s][2],b,e))):
        t,p=divmod(j,1024)
        assert q//1024==t
        out[r]=[t,g,p,q%1024]
        back=ps[t][q%1024].continuation
        if back:
            assert k//1024==back.target
            v=mul(g,back.frame)
            m,n=k%1024,back.back
            if r:
                v,act=minim(back.target,v)
                m,n=act[m],act[n]
            out[2+r]=[back.target,v,m,n]
    return [d,*sum(map(corner,out),[])]
w=witnesses();ps=pipe_systems();sp=spines()
if Path("book").exists() or Path("tickets").exists(): raise SystemExit("Run in a fresh scratch directory")
p=Path('tickets')
write_configurations(p)
N=w['squareTickets']['retained']
with open('book','w') as f:
    print(*p.read_text().splitlines()[:-N-1],file=f,sep='\n')
    for row in w['squareTickets']['rows'][:N]: print(*expand(*row),file=f)
    print(12,file=f)
print(Path('book').stat().st_size,sha256(Path('book').read_bytes()).hexdigest())
