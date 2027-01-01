from pathlib import Path
import sys,json
d=Path(sys.argv[1])
a=next(s for s in json.loads((d/'alphatensor_20_f2_schemes.json').read_text())['schemes'] if s['shape']==[4,4,4])['terms_bitmasks']
b=[[sum((x%2)<<i for i,x in enumerate(t)) for t in s] for s in json.loads((d/'strassen2_ghost_resurrection.json').read_text())['ghost_mod4_pm1']]
for r,q in [(47,a),(49,b)]:
    Path(f'seed{r}.txt').write_text(''.join(' '.join(map(str,s))+'\n' for s in q))
    for k in range(3):
        F=[s[k] for s in q]
        print(r,k,len(set(F)),[(i,j) for i,x in enumerate(F) for j,y in enumerate(F) if x==y and i<j],[(i,j,F.index(x^y)) for i,x in enumerate(F) for j,y in enumerate(F) if i<j and x^y in F and j<F.index(x^y)])
