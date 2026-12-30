from itertools import combinations
from pathlib import Path
import sys,json,math
from functools import reduce
from operator import xor
def bit(r):return sum(1<<q for q in r)
def constraints(x,z,d):
    forbidden=set()
    pairs=set()
    n=1+max(q for r in x+z for q in r)
    for offset,a,b in [(0,x,z),(len(x),z,x)]:
        piv={}
        def norm(v):
            for i,r in sorted(piv.items(),reverse=True):
                if (v>>i)&1:v^=r
            return v
        for r in a:
            y=norm(bit(r))
            if y:piv[y.bit_length()-1]=y
        col=[sum((q in r)<<j for j,r in enumerate(b)) for q in range(n)]
        def sy(bits):return reduce(xor,(col[q] for q in bits),0)
        table={}
        for t in range(d-2):
            for sub in combinations(range(n),t):
                s=sy(sub)
                v=norm(bit(sub))
                if s in table and table[s]!=v:table[s]=None
                else:table[s]=v
        options=[]
        for i,r in enumerate(a,offset):
            if len(r)!=6:continue
            for sub in combinations(sorted(r),3):
                if min(r) not in sub:continue
                k=(i,sub); s=sy(sub);v=norm(bit(sub))
                if table.get(s,v)!=v:forbidden.add(k)
                else:options.append((k,s,v))
        unit={sy(q):norm(bit(q)) for q in ([()]+[(j,) for j in range(n)] if d==6 else [()])}
        for (k,s,v),(j,t,u) in combinations(options,2):
            if k[0]!=j[0] and unit.get(s^t,v^u)!=v^u:pairs.add((k,j))
    return forbidden,pairs
def more(x,z,depth,fresh,cnf,indices):
    if flags==2:
        for i,r in enumerate(x+z):
            if len(r)!=6:raise ValueError('nonuniform')
            ops=[]
            for pat in patterns:
                o=fresh();ops.append(o)
                for t,c in enumerate(pat):
                    if c!='D':cnf.extend([[-o,-indices[i,q][t]] for q in r])
            cnf.append(ops)
        return
    keys=bad|{k for pair in pairs for k in pair}
    names={k:fresh() for k in sorted(keys)}
    for k in sorted(bad):cnf.append([-names[k]])
    for k,j in sorted(pairs):cnf.append([-names[k],-names[j]])
    arcs={}
    for k,lit in names.items():
        i,sub=k
        for start in range(depth):
            for size in range(3,depth-2):
                clause=[lit]
                for q in (x+z)[i]:
                    key=(i,q,start,size)
                    if key not in arcs:
                        w=arcs[key]=fresh()
                        for t,j in enumerate(indices[i,q]):
                            cnf.append([-j,w if (t-start)%depth<size else -w])
                    clause.append(-arcs[key] if q in sub else arcs[key])
                cnf.append(clause)
def flagwords():
    for loc in combinations(range(10),4):
        for word in ('ABAB','ABBA','AABB'):
            s=0;i=0;states=[{0}]+[set() for _ in range(6)];pat=''
            for t in range(10):
                if t in loc:
                    c=word[loc.index(t)]
                    s^=1 if c=='A' else 2;states[i].add(s)
                else:
                    c='D';i+=1;states[i].add(s)
                pat+=c
            if states[3]=={3} and not any(0 in states[q] for q in (2,3,4)) and not any(states[q]&states[q+3] for q in range(4)):
                yield pat
namespace=dict(more=more)
exec(Path('scheduling/slots.py').read_text().split("if __name__")[0].replace('return [layer for layer in schedule if layer]', 'return schedule').replace('    with Solver','    more(x,z,depth,fresh,cnf,indices)\n    with Solver'),namespace)
if __name__=='__main__':
 for arg in sys.argv[1:]:
    p=Path(arg); a=json.loads(p.read_text());n,k,d=map(int,p.name.split('-')[:3]);slug=f'{n}-{k}-{d}'
    x,z=a['X'],a['Z']
    if 'coordinates' not in a:
        pts=[(j+i*.5,i*math.sqrt(3)/2) for i in range(-10,11) for j in range(-10,11)]
        pts.sort(key=lambda t:math.hypot(*t))
        a['coordinates']=[list(pts[i//2]) for i in range(n)]
        a['layers']=2
    else:a['layers']=1
    a['source']=arg
    flags=2 if d>6 and max(map(len,x+z))==6 else 1
    print(slug,'flags',flags,flush=True)
    if flags==1:
        bad,pairs=constraints(x,z,d) if max(map(len,x+z))==6 else (set(),set())
        print('bad',len(bad),'incompatible',len(pairs),flush=True)
        slots=namespace['get_schedule'](x,z,budget=13000)
        a['schedule']=[[]]+slots+[[]]
        a['flag_schedule']=[[[i,0]for i in range(len(x+z))]]+[[] for l in slots]+[[[i,0]for i in range(len(x+z))]]
    else:
        patterns=list(flagwords());print(patterns)
        for depth in (10,11,12):
            if depth>10:patterns=sorted({w[:i]+'_'+w[i:] for w in patterns for i in range(len(w)+1)})
            slots=namespace['attempt'](x,z,depth,budget=18000)
            if slots:break
        if not slots:raise ValueError('no double-flag schedule')
        a['schedule']=slots
        a['flag_schedule']=[[]for _ in slots]
        for i in range(len(x+z)):
            w=next(w for w in patterns if all((c=='D')==any(r==i for r,q in slots[t]) for t,c in enumerate(w)))
            for t,c in enumerate(w):
                if c in 'AB':a['flag_schedule'][t].append([i,int(c=='B')])
    a['flags']=flags
    print(slug,len(a['schedule']),list(map(len,a['schedule'])),max(math.dist(a['coordinates'][i],a['coordinates'][j]) for r in x+z for i,j in combinations(r,2)),flush=True)
    Path('designs/'+slug+'.json').write_text(json.dumps(a,indent=1)+'\n')
