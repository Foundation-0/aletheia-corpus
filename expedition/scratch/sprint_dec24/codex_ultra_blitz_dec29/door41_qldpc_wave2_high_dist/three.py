"""Three private flags on weight-seven rows, including independent flag readout faults."""
import json,sys,math
from itertools import combinations,permutations
from pathlib import Path
import hook
def patterns():
    allwords=set()
    for seq in sorted(set(permutations('AABBCC'))):
        if seq.index('A')>seq.index('B') or seq.index('B')>seq.index('C'):continue
        for loc in combinations(range(13),6):
            states=[{0,1,2,4}]+[set() for _ in range(6)]+[{0,1,2,4}]
            word='';i=s=0
            for j in range(13):
                if j in loc:
                    f=seq[loc.index(j)]
                    word+=f;s^=1<<'ABC'.index(f)
                else:word+='D';i+=1
                states[i].add(s)
            if any(0 in q for q in states[2:6]):continue
            if any(states[j]&states[j+v]for v in (3,4)for j in range(8-v)):continue
            key=tuple(j for j,c in enumerate(word)if c=='D')
            if key in allwords:continue
            allwords.add(key)
            yield word
def constrain(x,z,depth,fresh,cnf,indices):
    for i,row in enumerate(x+z):
        opts=[]
        for word in pats:
            o=fresh();opts.append(o)
            for t,c in enumerate(word):
                if c!='D':cnf.extend([[-o,-indices[i,q][t]]for q in row])
                elif len(row)==7:cnf.append([-o]+[indices[i,q][t]for q in row])
        cnf.append(opts)
hook.namespace['more']=constrain
for file in sys.argv[1:]:
    n,k,d=map(int,Path(file).name.split('-')[:3])
    s=f'{n}-{k}-{d}'
    a=json.loads(Path(file).read_text())
    pts=[(j+i*.5,i*math.sqrt(3)/2) for i in range(-10,11) for j in range(-10,11)]
    pts.sort(key=lambda t:math.hypot(*t))
    a['coordinates']=[list(pts[i//2]) for i in range(n)]
    a['layers']=2;a['source']=file
    x,z=a['X'],a['Z']
    base=list(patterns())
    print(s,len(base),base[:6],flush=True)
    for dp in (13,14,15):
        pats=base
        if dp>13:
            pats=sorted({w[:i]+'_'+w[i:] for w in base for i in range(14)})
        if dp==15:
            pats=sorted({w[:i]+'_'+w[i:]for w in pats[::5]for i in range(15)})
        print(dp,len(pats),flush=True)
        slots=hook.namespace['attempt'](x,z,dp,budget=32000)
        if slots:break
    if not slots:continue
    flags=[[]for _ in slots]
    for i,r in enumerate(x+z):
        tt={t for t,l in enumerate(slots)if any(j==i for j,q in l)}
        word=next(w for w in pats if all(w[t]=='D' for t in tt))
        for t,c in enumerate(word):
            if c in 'ABC':flags[t].append([i,'ABC'.index(c)])
    a.update(schedule=slots,flag_schedule=flags,flags=3)
    print(s,dp,list(map(len,slots)),flush=True)
    Path('designs/'+s+'.json').write_text(json.dumps(a,indent=1)+'\n')
