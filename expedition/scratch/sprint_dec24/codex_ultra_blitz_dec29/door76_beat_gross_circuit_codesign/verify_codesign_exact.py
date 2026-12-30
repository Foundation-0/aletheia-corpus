"""Full replay and mutation tests. No generation code is imported."""
from pathlib import Path
import runpy
CORE=runpy.run_path(str(Path(__file__).with_name('verify_sectors.py')))
globals().update({k:v for k,v in CORE.items() if not k.startswith('_')})
import tempfile
import csv

MEMORY=runpy.run_path(str(ROOT/'check_memory_exact.py'))
def embedding(c,certificate):
    n=c['n'];rows=c['hx']+c['hz'];N=n+len(rows)
    all_edges={(q,n+j) for j,row in enumerate(rows) for q in row}
    check(len(all_edges)>2*N-4,'planarity lower bound')
    unused=all_edges.copy()
    for layer in certificate['layers']:
        rotation=layer['rotation']
        check(len(rotation)==N,'missing vertex')
        successor={}
        for i,cycle in enumerate(rotation):
            for h,j in enumerate(cycle):
                check(type(j) is int and (min(i,j),max(i,j)) in unused,'foreign edge')
                check((j,i) not in successor,'duplicate dart')
                successor[j,i]=i,cycle[(h+1)%len(cycle)]
        check(set(successor)==set(successor.values()),'reverse darts')
        E={(i,j) for i,j in successor if i<j}
        unused-=E
        # Find connected components and trace a permutation of all darts.
        comp={};v=[];twice=[];faces=[]
        for u in range(N):
            if u in comp:continue
            g=len(v);todo=[u];comp[u]=g
            for i in todo:
                for j in rotation[i]:
                    if j not in comp:comp[j]=g;todo.append(j)
            v.append(len(todo))
            twice.append(sum(len(rotation[i]) for i in todo))
            faces.append(int(not rotation[u]))
        while successor:
            start=next(iter(successor))
            faces[comp[start[0]]]+=1
            dart=successor.pop(start)
            while dart!=start:dart=successor.pop(dart)
        check(all(2*a-b+2*f==4 for a,b,f in zip(v,twice,faces)),'genus')
        check(N-len(E)+sum(faces)==2*len(v),'Euler sum')
        check((layer['components'],layer['edges'],layer['faces'])==(len(v),len(E),sum(faces)),'layer totals')
    check(not unused,'omitted edge')
    bound=2 if len(certificate['layers'])==2 else [2,3]
    check(len(certificate['layers']) in [2,3] and certificate['theta']==bound,'thickness range')
    return '2' if bound==2 else '[2,3]'

def match(a,b):
    check(a==b,'DEM')

def reject(reason,func,*args):
    try:func(*args)
    except ValueError as v:
        check(str(v)==reason,'unexpected rejection '+str(v))
        return 1
    raise ValueError('mutation accepted '+reason)

def mutations(c,T,rot,events,dem,dist,mem):
    x,z=c['hx'],c['hz'];n=c['n']
    fake=deepcopy(c)
    fake['hx'][0].append(n)
    count=reject('support',structure,fake)
    fake=deepcopy(c);fake['k']+=1
    count+=reject('rank',structure,fake)
    bad=deepcopy(T)
    moved=next(g for g in bad[0] if any(set(g)&set(e) for e in bad[1]))
    bad[0].remove(moved);bad[1].append(moved)
    count+=reject('collision',schedule,c,bad,len(T))
    count+=reject('depth',schedule,c,T+[[]],len(T))
    bad=deepcopy(T)
    bad[0].pop()
    count+=reject('incidence',schedule,c,bad,len(T))
    for a,b in combinations(range(len(T)),2):
        bad=T.copy();bad[a],bad[b]=T[b],T[a]
        try:schedule(c,bad,len(T))
        except ValueError as e:
            check(str(e)=='cross transfer','swap mutation')
            count+=1
            break
    else:raise ValueError('no parity mutation')
    bad=deepcopy(rot);row=next(h for h in bad['layers'][0]['rotation'] if h);row.append(row[0])
    count+=reject('duplicate dart',embedding,c,bad)
    bad=deepcopy(rot);bad['layers'][0]['faces']+=1
    count+=reject('layer totals',embedding,c,bad)
    bad=deepcopy(rot)
    for h in bad['layers'][0]['rotation']:
        if len(h)<3:continue
        h[0],h[1]=h[1],h[0]
        try:embedding(c,bad)
        except ValueError as e:
            if str(e)=='genus':
                count+=1
                break
        h[0],h[1]=h[1],h[0]
    else:raise ValueError('missing positive genus')
    bad=deepcopy(dem);bad['ticks'][0]['sha256']='f'*64
    count+=reject('DEM',match,dem,bad)
    for j,side in enumerate('XZ'):
        f=dist[side]['faults']
        S=span([x,z][j]);H=list(map(pack,[z,x][j]))
        count+=reject('location reuse',witness,f+f[:1],events,j,H,S)
        count+=reject('fault alphabet',witness,[[-1,[0],side]],events,j,H,S)
        trivial=[[len(T)+1,[q],side] for q in [x,z][j][0]]
        count+=reject('detected fault',witness,trivial[:1],events,j,H,S)
        count+=reject('stabilizer',witness,trivial,events,j,H,S)
        bad=deepcopy(mem[side]);bad['rounds'][0].append(bad['rounds'][0][0])
        count+=reject('memory location',MEMORY['memory_witness'],bad,dist[side],events,j,lambda u:coset(u,S))
    return count

def published(c,T):
    for i in range(72):
        a,b=divmod(i,6)
        f=lambda u,v:6*((a+u)%12)+(b+v)%6
        X=[None,f(0,1),72+f(1,0),72+f(0,3),72+f(2,0),f(3,0),f(0,2)]
        Z=[72+f(-3,0),72+f(0,-2),f(0,-3),f(-1,0),f(-2,0),72+f(0,-1),None]
        for layer,x,z in zip(T,X,Z):
            check(x is None or [144+i,x] in layer,'control X')
            check(z is None or [z,216+i] in layer,'control Z')

def check_one(s,folder):
    c=data('codes',s);T=data('schedules',s)['ticks']
    check(list(map(int,s.split('-')[:3]))==[c['n'],c['k'],c['d']],'name')
    weights=structure(c)
    profile=load(BASE/'profiles.json')[s]
    check(profile['weights']==weights,'degree vectors')
    for name in ['codes','schedules','planar']:
        check(sha256((BASE/name/(s+'.json')).read_bytes()).hexdigest()==profile['inputs'][name],'input digest')
    schedule(c,T,ALL[s])
    if s=='144-12-12':published(c,T)
    if s==FINAL:
        group=set(map(tuple,load(BASE/'sweep'/(s+'.permutations.json'))))
        check(len(group)==45,'metacyclic action size')
        for u in group:
            for v in group:
                g=tuple(u[i] for i in v)
                check(g in group and g==tuple(v[i] for i in u),'action closure and commutation')
    if s.endswith('-r'):check(c==data('codes','144-12-12'),'same matrix')
    rot=data('planar',s)
    theta=embedding(c,rot)
    events,labels,opts,dem=detector(c,T)
    match(dem,data('dem',s))
    dist=data('distances',s);mem=data('memory',s)
    results=[]
    for j,side in enumerate('XZ'):
        S=span(c['h'+side.lower()])
        H=list(map(pack,c['h'+'zx'[j]]))
        e=dist[side];w=len(e['faults'])
        witness(e['faults'],events,j,H,S)
        check(e['interval']==[w,w],'reported interval')
        L=e['logical']
        check(len(L)==len(set(L))==c['d'] and not syn(pack(L),H) and coset(pack(L),S),'static witness')
        md=MEMORY['memory_witness'](mem[side],e,events,j,lambda u:coset(u,S))
        leaves=load(folder/(s+side))
        check(min(map(len,leaves),default=w)==e['projected_min'],'minimum')
        for F in leaves:
            parity=label=0
            for h in F:
                parity^=h
                label^=labels[j][h]
            check(len(F)==len(set(F)) and not parity and label and len(F)<w,'projected support')
            if len(F)<md:MEMORY['exclude_history'](F,opts[j],md-1-len(F))
        results.append([e['projected_min'],w,md])
    count=mutations(c,T,rot,events,dem,dist,mem)
    check(count==20,'mutation count')
    out=[s,max(weights['all']['row']),max(weights['all']['data']),len(T),theta,
         *[v for pair in zip(*results) for v in pair],len(events),count]
    return ' '.join(map(str,out))

FINAL='180-12-12-b'
ALL=dict(CASES,**{FINAL:7})
def rows(path):
    with path.open(newline='') as f:return list(csv.DictReader(f))

def algebra():
    tested=set()
    for file in ('selected','extra'):
        for r in rows(BASE/'sweep'/(file+'.csv')):
            n,k,d,w,l,m,t,h=map(int,(r[x] for x in ['n','k','d','w','l','m','t','r']))
            s=f'{n}-{k}-{d}'+('-b' if file=='extra' else '')
            check(2*l*m==n and pow(h,l,m)==1 and (h-1)*t%m==0,'group relations')
            G=range(l*m)
            def mul(x,y):
                i,a=divmod(x,m);j,b=divmod(y,m)
                e,u=divmod(i+j,l)
                return m*u+(a+(h**i)*b+e*t)%m
            check(all(mul(mul(x,y),z)==mul(x,mul(y,z)) for x in G for y in G for z in G),'associativity')
            c=data('codes',s);T=data('schedules',s)['ticks']
            for kind,key in [('codes','code'),('schedules','schedule'),('planar','planar')]:
                check(data(kind,s)==load(BASE/'sweep'/f'{s}.{key}.json'),'sweep binding')
            hx=[set() for _ in G];hz=[set() for _ in G]
            layers=[set() for _ in T]
            for j,name in enumerate('a0 a1 a2 b0 b1 b2'.split()):
                a=int(r[name]);x=int(r['x'][j]);z=int(r['z'][j])
                if a<0:
                    check(x==z==0 and w==5,'missing term')
                    continue
                check(a in G and 1<=x<=len(T) and 1<=z<=len(T),'term')
                for i in G:
                    b=mul(a,i) if j<3 else mul(i,a)
                    q=b+(n//2 if j>=3 else 0)
                    u=i+(n//2 if j<3 else 0)
                    hx[i].add(q);hz[b].add(u)
                    layers[x-1].add((n+i,q))
                    layers[z-1].add((u,n+n//2+b))
            check(hx==list(map(set,c['hx'])) and hz==list(map(set,c['hz'])),'polynomials')
            check(all(len(row)==w for row in hx+hz),'term cancellations')
            check(layers==[set(map(tuple,A)) for A in T],'monomial order')
            tested.add(s)
    check(tested=={'126-12-10','154-6-11','168-4-14','180-4-14','180-12-12',FINAL},'selection inventory')
    return len(tested)

def frontier():
    root=BASE/'frontier'
    snap=load(root/'snapshot.json')
    check(snap['sha']=='e6df43ff23432d046ead4f560df51ca49fac7a0e','pinned main')
    pool={s:t['nkdw'] for s,t in snap['main'].items()}
    pool.update({'PR'+str(x['number']):x['nkdw'] for x in snap['open'] if 'nkdw' in x})
    counts=collections.Counter()
    for i,(row,hit) in enumerate(zip(rows(BASE/'sweep'/'filtered.csv'),rows(root/'comparison.csv'),strict=True),1):
        code=[int(row[k]) for k in ['n','k','d','w']]
        n,k,d,w=code
        check(i==int(hit['row']) and all(row[j]==hit[j] for j in ['n','k','d','w']),'comparison key')
        better={s for s,(a,b,e,u) in pool.items() if a<=n and b>=k and e>=d and u<=w and [a,b,e,u]!=code}
        ties={s for s,v in pool.items() if v==code}
        check(hit['example'] in (better or ties) and hit['relation']==('dominated' if better else 'tie'),'dominance witness')
        counts[hit['relation']]+=1
    check(counts=={'dominated':921,'tie':22},'comparison counts')
    return len(snap['open']),counts['dominated'],counts['tie']

def prior():
    record=load(BASE/'sweep/prior126.json')
    check(record['A']==[0,7,8] and record['B']==[0,37,43],'exponents')
    check(record['x_times']==[2,6,1,5,4,3] and record['z_times']==[7,2,6,4,5,3],'address order')
    T=[[] for _ in range(7)]
    C=dict(n=126,k=12,hx=[[] for _ in range(63)],hz=[[] for _ in range(63)])
    for i in range(63):
        for j,a in enumerate(record['A']+record['B']):
            q=63*(j//3)+(i+a)%63
            u=63*(1-j//3)+(i-a)%63
            C['hx'][i].append(q);C['hz'][i].append(u)
            T[record['x_times'][j]-1].append([126+i,q])
            T[record['z_times'][j]-1].append([u,189+i])
        C['hx'][i].sort();C['hz'][i].sort()
    structure(C);schedule(C,T,7)
    events=detector(C,T)[0]
    for j,side in enumerate('XZ'):
        item=record[side]
        check(len(item['faults'])==item['upper']==9,'prior upper')
        word=0
        for t,loc,x in item['faults']:word^=events[t,tuple(loc),x][j]
        check(sorted(support(word))==item['final_data'],'prior final data')
        witness(item['faults'],events,j,list(map(pack,C['h'+'zx'[j]])),span(C['h'+side.lower()]))
    print('Two weight-nine witnesses verified for earlier address order')
    print('Cyclic relabelings 154 and 180, support counts at 126',
          *runpy.run_path(str(ROOT/'check_presentations.py'))['verify']())

def summary(folder):
    check({p.stem for p in (BASE/'codes').glob('*.json')}==set(ALL),'codes')
    for category in ['schedules','dem','distances','planar','memory']:
        check({p.stem for p in (BASE/category).glob('*.json')}==set(ALL),category)
    for s in sorted(ALL):
        for side in 'XZ':
            q=folder/(s+side)
            print(s,side,len(load(q)),sha256(q.read_bytes()).hexdigest())
    prior()
    print('code w degree depth thickness projX projZ circX circZ repeatedX repeatedZ events rejected')
    for s in sorted(ALL):print(check_one(s,folder))
    print('PASS 13 schedules, 26 exact static, one-round and repeated sector minima, 260/260 mutations rejected')

def audit():
    print('Group presentations checked',algebra())
    print('Frontier PRs, dominated, tied',*frontier())
    for s,p,n,q in runpy.run_path(str(ROOT/'verify_obstruction.py'))['verify']():
        print('OBSTRUCTION code, orbit size, clauses, derivations',s,p,n,q)

def benchmark():
    print('Memory cells, shots, independently decoded diagnostic traces',
          *runpy.run_path(str(ROOT/'bench'/'check.py'))['verify_bench']())

def formal():
    import re
    src=ROOT/'BilayerCircuitCoDesign.lean'
    receipt=(BASE/'lean.txt').read_text().splitlines()
    check('version 4.37.1,' in receipt[0] and receipt[1].split()[0]==sha256(src.read_bytes()).hexdigest()
          and receipt[2:]==['PASS with warnings treated as errors'],'Lean receipt')
    code=src.read_text()
    check(re.findall(r'^import (.*)$',code,re.M)==['Init'] and
          not re.search(r'\b(sorry|admit|axiom|native_decide|Mathlib)\b',code),'Lean scope')
    print('Lean 4.37.1 compiled, source digest',receipt[1].split()[0])

def full():
    import subprocess
    args=[sys.executable,'-I','-B']
    if sys.flags.optimize:args.append('-O')
    if 'error' in sys.warnoptions:args.extend(['-W','error'])
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        for program,extra in [('verify_sectors.py',['8']),('verify_metacyclic.py',[])]:
            subprocess.run(args+[str(ROOT/program),tmp]+extra,check=True,stdout=subprocess.DEVNULL)
        summary(Path(tmp))
    audit()
    benchmark()
    formal()

if __name__=='__main__':full()
