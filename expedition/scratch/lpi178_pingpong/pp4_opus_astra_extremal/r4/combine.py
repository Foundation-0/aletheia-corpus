import glob,sys,random
sys.path.insert(0,"dev")
from verify_even_row_bipartite_ramsey import *
s={int(a):b for a,b in json.loads(Path('seeds.json').read_text()).items()}
for f in sorted(glob.glob('orb_*.json')+glob.glob('r_*.txt')):
    if not Path(f).stat().st_size: continue
    n=int(f.replace('.json','').split('_')[1])
    masks=json.loads(Path(f).read_text())
    check(hist(7,masks)==target(7,n),(f,n,hist(7,masks),target(7,n)))
    s[n]=masks
A=s[18];B=s[21]
print(A,B)
print([sum(x>>i&1 for x in B) for i in range(14)])
random.seed(15)
for _ in range(1000):
    p=random.sample(range(7),7)+random.sample(range(7,14),7)
    C=[sum(((x>>i)&1)<<p[i] for i in range(14)) for x in A]+B
    if hist(7,C)==target(7,39):
        s[39]=C
        break
for i,v in s.items(): check(hist(7,v)==target(7,i),(i,hist(7,v),target(7,i)))
print('missing',sorted(set(range(14,40))-s.keys()))
print('available',sorted(s))
Path('finalseeds.json').write_text(json.dumps(s))
