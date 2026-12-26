#!/usr/bin/env python3
"""Round 1 independent verifier. All paths are relative to this script.
Run with the local environment described in the report. No network or GPU.
"""
import os
from pathlib import Path
D = Path(__file__).resolve().parent
A = D.parent/'artifacts'
R = D/'renders'
R.mkdir(exist_ok=True)
os.environ.update(CUDA_VISIBLE_DEVICES='', OPENBLAS_NUM_THREADS='1',
                  OMP_NUM_THREADS='1', OMP_THREAD_LIMIT='1', TMPDIR=str(D),
                  XDG_CACHE_HOME=str(D/'.cache'))
# On this host the system interpreter has no numerical packages.
# Re-enter the dedicated interpreter with all caller flags intact when needed.
import sys
from importlib.util import find_spec
local_python=D/'.venv'/'bin'/'python'
if (__name__=='__main__' and Path(sys.prefix)!=D/'.venv' and local_python.is_file()
        and any(find_spec(k) is None for k in ('numpy','scipy','sympy','cv2','PIL'))):
    os.execv(str(local_python),[str(local_python),*sys.orig_argv[1:]])
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, accumulate, product
from math import pi, sin, cos, sqrt, comb, factorial
import csv, hashlib, json, re, struct, subprocess, zlib
import numpy as np
from scipy.ndimage import map_coordinates, gaussian_filter1d
from scipy.signal import find_peaks, fftconvolve
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components, breadth_first_order
import sympy as sp
from PIL import Image, ImageDraw, ImageFont
import cv2
cv2.setNumThreads(1)
cv2.ocl.setUseOpenCL(False)

def check(condition, *detail):
    if not condition:
        raise ValueError(detail)

def eq(actual, expected, *info):
    check(actual == expected, *info, actual, 'expected', expected)

def plain(x):
    if isinstance(x, np.ndarray):
        return x.tolist()
    if isinstance(x, np.generic):
        return x.item()
    if isinstance(x, F):
        return str(x)
    raise TypeError(type(x))
def save(file, data):
    (D/file).write_text(json.dumps(data, indent=2, ensure_ascii=False, default=plain)+'\n')
def table(file, rows):
    with (D/file).open('w',newline='') as out:
        writer=csv.writer(out)
        writer.writerows(rows)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def inventory():
    src=sorted(f for f in A.rglob('*') if f.is_file())
    files={str(f.relative_to(A)):sha(f) for f in src}
    eq(len(files),19)
    man=json.loads((A/'MANIFEST.json').read_text())
    listed={k:(n,d) for k,n,d in man['extracted_flight_chunks']+man['images']}
    for f in src:
        name=f.name if f.parent.name=='images' else str(f.relative_to(A))
        if name not in ('MANIFEST.json','bronze_dial_full.json'):
            eq(listed[name],(f.stat().st_size,sha(f)[:16]),name)
    payload=''.join(f'{v}  {k}\n' for k,v in files.items())
    (D/'INPUTS.sha256').write_text(payload)
    eq(sha(D/'INPUTS.sha256'),'b42eb43dc33d28e5ac6fc53e84f2f4a2e56f428af5b19c56d8a7faf59477984a')
    print('input manifest' ,sha(D/'INPUTS.sha256'))
    return files

j=json.loads((A/'bronze_dial_full.json').read_text())
pages=j['pages']
s=j['plots']
named=['opening','first','imagine','count','story','last']
branches=['A','AB','ABCD','story.AB','story.ABCD']
def drawing(key):
    return pages[key]['plot']['drawing']
def program(root):
    B=len(root.split('.')[-1])
    if root.startswith('story.'):
        return [(i,b) for start in range(1,5,B) for b in range(2)
                for i in range(start,start+B)]
    return list(product(range(1,5),range(2)))

def schedules(root):
    """Generate via interval partitions, independently of page keys."""
    B=len(root.split('.')[-1])
    buf=[(i-1)%B for i,b in program(root)]
    cuts=[0]
    def visit(x):
        if x==8:
            yield tuple(b-a for a,b in zip(cuts,cuts[1:]))
        for y in range(x+1,9):
            if len(set(buf[x:y]))!=y-x:
                break
            cuts.append(y)
            yield from visit(y)
            cuts.pop()
    return list(visit(0))

def graph():
    eq((len(pages),len(s)),(926,3158))
    expected=dict(opening=['first'], first=['imagine'], imagine=branches[:3],
                  count=['story'],story=branches[3:],last=[])
    action={}
    terminal={}
    stats={}
    allrh=Counter()
    rows=[['page','branch','rhythm','T','tile_holds','total_hold','area_over_pi',
           'arc_ids','dot_ids','drawing']]
    for root in branches:
        prog=program(root)
        rh=schedules(root)
        B=len(root.split('.')[-1])
        prefixes=set()
        holds=Counter()
        for v in rh:
            T=len(v)
            allrh[v]+=1
            code=''.join('a'*n+'w' for n in v)
            key=root+code
            prefixes.update(code[:i] for i in range(len(code)+1))
            terminal[key+'r']=v
            expected[key]=[key+'r']
            expected[key+'r']=['last','story'] if root.startswith('story.') else ['count','imagine']
            eq(pages[key]['caption'],f'You took {T} beats.')
            eq(pages[key+'r']['caption'].split('.')[0],', '.join(map(str,v)))
            eq(pages[key+'r']['plot']['text'].count('●'),T+1)
            ask=dict(zip(prog,[t for t,n in enumerate(v) for _ in range(n)]))
            gaps=[ask[i,1]-ask[i,0]-1 for i in range(1,5)]
            H=sum(gaps)
            eq(H,sum(sum(1-2*b for _,b in prog[:k]) for k in list(accumulate(v))[:-1])-4)
            check(min(gaps)>=0 and max(gaps)<B)
            holds[T,H]+=1
            levels=[0,*accumulate(v)]
            radii=[F(6)-F(5,8)*k for k in levels]
            area=sum((a*a+a*b+b*b)/24 for a,b in zip(radii,radii[1:]))
            eq(sum(v),8)
            d=drawing(key+'r')
            parts=s[d]['parts']
            rows.append([key+'r',root,''.join(map(str,v)),T,' '.join(map(str,gaps)),
                         H,str(area),parts[1:T+1],parts[T+1:],d])
        for word in prefixes:
            k=root+word
            action[k]=(root,word)
            if k not in expected:
                expected[k]=[k+c if word+c in prefixes else None for c in 'aw']
                eq(pages[k]['title'],'Waiting')
                check(pages[k]['caption'].startswith(f"Beat {word.count('w')}."))
                eq([x['label'] for x in pages[k]['choices']],['Ask','Wait'])
            else:
                eq(pages[k]['title'],'All at once')
        stats[root]=[len(prefixes)-len(rh),len(rh),[sum(len(v)==i for v in rh) for i in range(2,9)],
                     {f'{t},{h}':c for (t,h),c in sorted(holds.items())}]
    eq(set(expected),set(pages))
    edges=[]
    csvrows=[['page','title','drawing','label','to']]
    for k,q in pages.items():
        eq([x['to'] for x in q['choices']],expected[k],k)
        for x in q['choices'] or [dict(label='',to='')]:
            csvrows.append([k,q['title'],drawing(k),x['label'],x['to']])
            if x['to']:
                edges.append((k,x['to']))
    table('states.csv',csvrows)
    table('terminals.csv',rows)
    idx={v:i for i,v in enumerate(pages)}
    a,b=zip(*[(idx[x],idx[y]) for x,y in edges])
    adj=csr_matrix((np.ones(len(a)),(a,b)),shape=(926,926))
    for g,k in [(adj,'opening'),(adj.T,'last')]:
        eq(len(breadth_first_order(g,idx[k],return_predecessors=False)),926)
    n,lab=connected_components(adj,connection='strong')
    eq(sorted(Counter(lab).values()),[1,1,1,1,157,765])
    eq((len(edges),sum(x is None for v in expected.values() for x in v)),(1241,448))
    eq(Counter(len([x for x in v if x]) for v in expected.values()),{0:1,1:610,2:314,3:1})
    eq(Counter(allrh.values()),{1:74,2:26,4:7,5:1})
    eq(len(set(map(drawing,pages))),873)
    eq(len(terminal),159)
    eq([x[5] for x in rows[1:] if x[2]=='12221'],[0,0,0,4])
    eq({x[-1] for x in rows[1:] if x[2]=='12221'},{986})
    eq([drawing(k)for k in named],[427,552,622,642,652,666])
    eq(sum(v for k,v in allrh.items()),159)
    eq(sum(len(v)for v in allrh),sum(len(v)for v in schedules('story.ABCD')))
    eq([v[:3] for v in stats.values()],[
        [16,1,[0,0,0,0,0,0,1]],[53,8,[0,0,0,1,3,3,1]],[53,8,[0,0,0,1,3,3,1]],
        [141,34,[0,0,1,10,15,7,1]],[339,108,[1,12,31,35,21,7,1]]])
    eq([sum(x[5] for x in rows[1:] if x[1]==r) for r in branches],[0,0,0,58,528])
    eq([x[5] for x in rows[1:] if x[2]=="2222"],[0,4])
    eq(Counter(len(v) for v in terminal.values()),{2:1,3:12,4:32,5:47,6:42,7:20,8:5})
    eq(sum(v==v[::-1] for v in allrh),14)
    eq(sum(1 for v in expected.values() if v==[None,None]),0)
    eq(Counter(tuple(x is not None for x in expected[k]) for k in action
               if pages[k]['title']=='Waiting'),{(True,False):224,(False,True):224,(True,True):154})
    eq(len(set(drawing(k) for k in terminal)),108)
    eq(len(set(pages[k]['plot']['text'] for k in terminal)),108)
    eq(len(set(pages[k]['words'] for k in terminal)),108)
    eq(Counter(x['label'] for q in pages.values() for x in q['choices'] if x['to'] is not None),
       {'Ask':378,'Wait':378,'Count them on the dial':159,'Every beat':17,
        'Try again':159,'The last program':142,'Another story':1,'Two buffers':2,
        'Four buffers':2,'One buffer':1,'Measure something together':1,'Imagine you’re the machine':1})
    for k,v in terminal.items():
        names='zero one two three four five six seven'.split()
        eq(re.findall(r'From (\w+), (\w+) step',pages[k]['words']),
           [(names[i],names[d])for i,d in enumerate(v)])
    print('branches',stats)
    print('holds by branch',[(r,sum(x[5] for x in rows[1:] if x[1]==r)) for r in branches])
    print('area',min(F(x[6])for x in rows[1:]),max(F(x[6])for x in rows[1:]),
          'unique',len(set(x[6] for x in rows[1:])))
    eq(sum(v==v[::-1] for v in allrh),sum(v==v[::-1] for v in schedules('story.ABCD')))
    check(all(v[::-1] in allrh for v in allrh))
    print('palindromes',sum(v==v[::-1] for v in allrh))
    print('all T',Counter(len(v) for v in terminal.values()))
    # independent generating function, identity at each coefficient
    z,u=sp.symbols('z u')
    for cap,r in [(2,'story.AB'),(4,'story.ABCD')]:
        poly=sp.series(1/(1-u*sum(z**i for i in range(1,cap+1))),z,0,9).removeO().expand().coeff(z,8)
        eq(poly,sp.expand(sum(u**len(x) for x in schedules(r))))
    eq((u**5*(1+u)**3).expand(),sp.expand(sum(u**len(x) for x in schedules('AB'))))
    # Closed forms and conservation bounds, separate from word enumeration.
    for bound,branch in [(2,'story.AB'),(4,'story.ABCD')]:
        for T in range(2,9):
            count=sum((-1)**i*comb(T,i)*comb(7-i*bound,T-1)
                      for i in range(T+1) if 7-i*bound>=T-1)
            eq(count,stats[branch][2][T-2])
            if bound==2:
                eq(count,comb(T,8-T))
    eq([len(set(q[1] for q in rows[1:] if q[2]==digits)) for digits in ['11111111','44']],[5,1])
    for root,expected_q in zip(branches,[[1,0,1,0,1,0,1]]*3+
                                [[1,2,1,0,1,2,1],[1,2,3,4,3,2,1]]):
        eq(list(accumulate(1-2*b for i,b in program(root)))[:-1],expected_q)
    for root,values in [('story.AB',[(0,0),(0,2),(0,3),(2,4),(4,4)]),
                        ('story.ABCD',[(0,0),(0,3),(1,6),(2,8),(5,10),(8,11),(12,12)])]:
        for T,pair in enumerate(values,9-len(values)):
            vals=[r[5] for r in rows[1:] if r[1]==root and r[3]==T]
            eq((min(vals),max(vals)),pair)
    eq([len({drawing(k)for k in terminal if terminal[k]==v})for v in allrh],[1]*108)
    wide=Counter()
    for k,q in pages.items():
        box=q['plot']['bounds']
        if k in terminal or k=='opening':
            eq(box,[-2,-5,29,12],k)
        elif q['title']=='Waiting':
            root,word=action[k]
            extra='aa' not in word and word.count('a')>program(root).index((4,0))
            if extra:
                wide[root]+=1
            eq(box,[-6,-5,33+int(extra),12],k)
        else:
            eq(box,[-6,-3,33,12],k)
    eq(wide,dict(zip(branches,[3,3,3,5,9])))
    return action,terminal,stats

def polar(b,r):
    theta=b*pi/4
    return [.5+2*r*sin(theta),.5-r*cos(theta)]
def arc(b,k,d):
    return [polar(b+i/16,6-5*(k+d*i/16)/8) for i in range(17)]
def wave(b):
    return [[2.5-2*cos(i*pi/24),(2*b-1)*sin(i*pi/24)] for i in range(25)]

def geometry(action,terminal):
    err={}
    clockink=[[-12,'body'],[-4,'two'],[-1,'one'],[.2,'emphasis'],[.5,'white'],[.8,'one'],[3,'emphasis']]
    dialink=[[-15,'rule'],[-10,'quiet'],[-5,'rule'],[-3,'quiet'],[-1,'rule'],[.5,'one'],[1.5,'quiet'],[4,'rule'],[16,'quiet']]
    glow=[[-1,'#ffeabe00'],[.5,'#ffa65326'],[2,'#ffeabe00']]
    def stroke(i,w,pts,ink=None):
        a=s[i]
        eq((a['at'],a['name'],a['ink'],a['thickness'],len(a['stroke'])),
           ([0,0],None,ink,w,len(pts)),i)
        diff=float(np.max(np.abs(np.array(pts)-a['stroke'])))
        check(diff<5e-14,i,diff)
        err[i]=diff
    def group(i,parts,ink=None,at=(0,0),name=None):
        eq(s[i],dict(at=list(at),ink=ink,name=name,parts=list(parts)),i)
    stroke(0,.22,[[.5,.5]])
    for i,r in enumerate([.275,.925,1,6,6.075,7.65,7.7],1):
        stroke(i,.12 if i==1 else .055,[polar(j/20,r) for j in range(161)])
    for j in range(128):
        h=.13 if j%4 else (.25 if j%16 else .35)
        stroke(8+j,.07,[polar(j/16,r)for r in (6.075,6.075+h)])
    i=136
    base={}
    dots={}
    for b,k in product(range(8),range(9)):
        for d in range(1,min(4,8-k)+1):
            stroke(i,.041,arc(b,k,d))
            base[b,k,d]=i
            i+=1
        stroke(i,.27,[polar(b,6-5*k/8)],'quiet')
        dots[b,k]=i
        i+=1
    eq(i,416)
    group(416,range(416),dialink)
    group(417,[416])
    for i in range(8):
        x,y=polar(i,7)
        eq(s[418+i],dict(at=[round(x-.5),round(y-.5)],name=str(i),ink=None,writing=str(i)))
    group(426,range(417,426),clockink)
    group(427,[426],'one',(13,3))
    eq(drawing('opening'),427)
    used=defaultdict(set)
    incidence=Counter()
    overlay=defaultdict(set)
    for key,v in terminal.items():
        T=len(v)
        m=drawing(key)
        a=s[m]['parts']
        eq((a[0],len(a)),(426,2*T+2))
        group(m,a,'one',(13,3))
        levels=[0,*accumulate(v)]
        for b,k in enumerate(levels):
            h=a[1+T+b]
            stroke(h,.42,[polar(b,6-5*k/8)],'white')
            used['dots'].add((b%8,k))
            overlay['dots'].add(h)
            if b<T:
                d=v[b]
                h=a[1+b]
                stroke(h,.14,arc(b,k,d))
                eq(s[h]['stroke'],s[base[b,k,d]]['stroke'],h)
                used['arcs'].add((b,k,d))
                incidence[b,k,d]+=1
                overlay['arcs'].add(h)
    eq([len(used[k]) for k in ('arcs','dots')],[72,33])
    eq(used['arcs'],{(b,k,d) for b,k,d in base if b<=k<=4*b})
    eq(used['dots'],{(b%8,k) for b in range(9) for k in range(b,min(8,4*b)+1)})
    print('incidences',sum(incidence.values()),incidence.most_common(5))
    print('used by d',Counter(d for b,k,d in used['arcs']))
    table('arcs.csv',[['b','k','d','base_id','terminal_uses']]+[[*k,v,incidence[k]]for k,v in base.items()])
    # Continuous crossings of distinct interpolants, before tessellation.
    def cross(edges):
        loci=Counter()
        for (b,k,d),(c,l,e) in combinations(edges,2):
            if b==c and d!=e:
                f=F(l-k,d-e)
                if 0<f<1:
                    loci[b,f,k+d*f]+=1
        check(all(v==1 for v in loci.values()))
        return Counter(str(f)for b,f,x in loci)
    eq(cross(base),{'1/2':88,'1/3':40,'2/3':40})
    eq(cross(used['arcs']),{'1/2':22,'1/3':9,'2/3':8})
    eq(Counter(d for b,k,d in used['arcs']),{1:26,2:20,3:15,4:11})
    eq(sum(incidence.values()),833)
    eq(incidence[0,0,1],94)
    eq(sum(1 for i in s if i['name']=="'clock'"),764)
    eq(sum(1 for i in s if i['ink']==clockink),765)
    print('crossings' ,cross(base),cross(used['arcs']))
    i=438
    for j in range(65):
        x=.5+j/2
        if j%8==0:
            stroke(i,.045,[[x,-2],[x,11.5]],'rule')
            i+=1
        h=.15 if j%4 else (.25 if j%8 else .5)
        stroke(i,.06,[[x,-1.5],[x,-1.5-h]])
        i+=1
    for i,y in [(512,-1.5),(513,11.5),(518,0)]:
        stroke(i,.06,[[.5,y],[32.5,y]],'rule' if i==518 else None)
    group(514,range(438,514))
    group(515,[514])
    group(516,[*range(428,438),515],'quiet')
    group(519,[518])
    for j in range(9):
        eq(s[429+j],dict(at=[4*j,-3],ink=None,name=str(j),writing=str(j)))
    eq(s[428]['writing'],'beat')
    eq(s[428]['at'],[-6,-3])
    for b in range(2):
        pts=wave(b)
        stroke([521,528][b],.13,pts)
        stroke(522,.25,[pts[0]])
        stroke([523,529][b],.25,[pts[-1]])
        ids=[556,*range(584,608)] if b else list(range(556,581))
        for h,pt in zip(ids,pts):
            stroke(h,.13,[pt])
        group([524,530][b],[[521,528][b],522,[523,529][b]])
        group([581,608][b],ids)
    for h in [525,531,582,609,671,713]:
        group(h,[h-1])
    group(546,[])
    stroke(668,3,[[.5,-1.8],[.5,11]],glow)
    stroke(669,.07,[[.5,-2],[.5,11.5]],'one')
    group(670,[668,669])
    group(672,[667,671])
    eq(s[667]['writing'],'now\n ↓')
    eq(s[667]['at'],[-1,-5])
    for h in range(20):
        stroke(689+h,3-h/8,[[.5,0]],f'#ffe099{1+h//2:02x}')
    stroke(709,.04,[[-.16,0],[1.16,0]],'#ffe578')
    stroke(710,.56,[[.5,0]],'#ffe57880')
    stroke(711,.35,[[.5,0]],'#fff9ea')
    group(712,range(689,712))
    eq(set(err),{i for i,a in enumerate(s) if 'stroke' in a})
    eq(len(err),677)
    eq(sum(len(x.get('stroke',[])) for x in s),6533)
    eq(sum(len(x.get('parts',[])) for x in s),16773)
    eq(sum('writing' in x for x in s),31)
    eq(sum('parts' in x for x in s),2450)
    visited=set()
    def walk(i):
        if i in visited:
            return
        visited.add(i)
        for h in s[i].get('parts',[]):
            check(0<=h<i)
            walk(h)
    for k in pages:
        walk(drawing(k))
    eq(len(visited),3158)
    print('vertex residual',max(err.values()))
    palettes=Counter(tuple(q['palette'].values()) for q in pages.values())
    eq(sorted(palettes.values()),[141,162,623])
    save('style.json',dict(palettes=[dict(colors=colors,n=n)for colors,n in palettes.items()],
         keys=list(pages['opening']['palette']),inks=Counter(str(q['ink'])for q in s),
         thickness=Counter(str(q['thickness']) for q in s if 'stroke' in q),
         names=Counter(str(q['name'])for q in s),samples=Counter(str(len(q['stroke']))for q in s if 'stroke' in q)))
    eq(max(err.values()),0.0)
    return max(err.values())

def area_laws():
    X,Y,balanced=defaultdict(set),defaultdict(set),set()
    for v in schedules('story.ABCD'):
        r=[F(6)-F(5*k,8) for k in [0,*accumulate(v)]]
        a=sum((x*x+x*y+y*y)/24 for x,y in zip(r,r[1:]))
        X[a].add(v)
        u=[x+(y-x)*i/16 for x,y in zip(r,r[1:])for i in range(16)]+[F(1)]
        h=sum(x*y for x,y in zip(u,u[1:]))
        Y[h].add(v)
        eq(h,128*a-sum((x-y)**2 for x,y in zip(r,r[1:]))/48)
        if sum((2*i+1-len(v))*n for i,n in enumerate(v))==0:
            balanced.add(v)
        r2=[7-x for x in r[::-1]]
        a2=sum((x*x+x*y+y*y)/24 for x,y in zip(r2,r2[1:]))
        eq(a-a2,F(35,64)*sum((2*i+1-len(v))*n for i,n in enumerate(v)))
    eq(len(balanced),18)
    eq(X[min(X)],{(4,4)})
    eq(X[max(X)],{(1,)*8})
    # Direct shoelace check using source vertices in normalized coordinates.
    for k,q in pages.items():
        if q['title']!='Rhythm':
            continue
        v=tuple(map(int,q['caption'].split('.')[0].split(', ')))
        parts=s[drawing(k)]['parts'][1:1+len(v)]
        pts=np.array([pt for h in parts for pt in s[h]['stroke']])
        x,y=(pts-.5).T
        shoelace=(x[:-1]@y[1:]-y[:-1]@x[1:])/4
        coeff=next(h for h,words in Y.items() if v in words)
        check(abs(shoelace-float(coeff)*sin(pi/64)/2)<1e-12)

    print('balanced' ,len(balanced))
    eq((min(X),max(X),len(X),len(Y)),(F(43,12),F(43,3),106,106))
    eq({k:v for k,v in X.items() if len(v)>1},
       {F(11383,1536):{(2,1,4,1),(1,4,1,2)},F(6905,768):{(1,3,1,1,2),(2,1,1,3,1)}})
    eq({k:v for k,v in Y.items() if len(v)>1},
       {F(485583,512):X[F(11383,1536)],F(73645,64):X[F(6905,768)]})

def timeline(action):
    specs={'first':('A','aw'*8),'imagine':('AB',''),'count':('ABCD','aw'+'aaw'*3+'aw'),
           'story':('story.AB',''),'last':('story.ABCD','aaaaw'*2)}
    tracks=set()
    active=0
    split=Counter()
    for key,(root,word) in {**specs,**action}.items():
        B=len(root.split('.')[-1])
        lanes={1:[5],2:[4,7],4:[1,4,7,10]}[B]
        layout={1:[520],2:[553,555],4:[623,624,626,628]}[B]
        node=drawing(key)
        row=s[node]['parts']
        group=row[-1]
        clock=s[group]
        eq(row[:-1],[516,*layout])
        eq((s[node]['at'],s[node]['name'],s[node]['ink']),([0,0],None,None))
        for j,(h,y) in enumerate(zip(layout,lanes)):
            ch='ABCD'[j]
            eq((s[h]['at'],s[h]['name'],s[h]['ink'],s[h]['parts'][1]),([0,y],repr(ch),'quiet',519))
            lab=s[s[h]['parts'][0]]
            eq((lab['at'],lab['writing']),([-6,-1],ch+' in\n  out'))
        times=[]
        now=0
        for c in word:
            if c=='a':
                times.append(now)
            else:
                now+=1
        n=len(times)
        pred=now+int(word.endswith('a'))
        times.extend(range(pred,pred+8-n))
        eq((clock['at'],clock['name'],clock['ink']),([4*now,0],"'clock'",s[426]['ink']))
        waiting=pages[key]['title']=='Waiting'
        parts=clock['parts']
        eq(parts[:-12],[672] if waiting else [])
        prog=program(root)
        for j,((i,b),t,h) in enumerate(zip(prog,times,parts[-12:-4])):
            obj=s[h]
            y=lanes[(i-1)%B]
            ink=None if j<n else ('one' if j==n and waiting else 'quiet')
            if key=='count':
                ink='one' if b==0 or i==4 else 'quiet'
            eq((obj['at'],obj['name'],obj['ink'],obj['parts'][0]),
               ([4*(t-now),y],str((i,b)),ink,([525,531] if j<n else [582,609])[b]),key,j)
            lab=s[obj['parts'][1]]
            eq((lab['writing'],lab['at']),(str(i),[2,b-1]))
        lit=0
        for i,h in enumerate(parts[-4:],1):
            tracks.add(h)
            obj=s[h]
            eq((obj['name'],obj['at']['time'],obj['ink']),(str(i),now,None))
            y=lanes[(i-1)%B]
            js=[prog.index((i,b)) for b in range(2)]
            visible=js[0]<n and (js[1]>=n or times[js[1]]==now)
            eq(obj['parts'],[713 if visible else 546],key,i,js,times)
            lit+=int(visible)
            steps=[]
            for b,j in enumerate(js):
                t=times[j]
                for m in range(25):
                    ts=round(t+(1-cos(pi*m/24))/2,3)
                    steps.append([ts,round(4*(ts-now),3),round(y+(2*b-1)*sin(pi*m/24),3)])
            eq(obj['at']['steps'],steps,key,h)
        if waiting:
            split[lit]+=1
            eq(pages[key]['plot']['text'].count('✶'),lit,key)
            active+=lit
    eq(tracks,{i for i,x in enumerate(s)if isinstance(x['at'],dict)})
    gaps=Counter(s[h]['at']['steps'][25][0]-s[h]['at']['steps'][24][0] for h in tracks)
    eq(gaps,{0:221,1:132,2:59,3:87})
    eq((sum(s[h]['parts']==[713]for h in tracks),len(tracks),active),(206,499,1083))
    eq(split,{0:27,1:265,2:177,3:68,4:65})
    print('lights' ,sum(s[h]['parts']==[713] for h in tracks),len(tracks),active,split)

def render(key,filename):
    """Static view. Source specifies color stops but no client shader."""
    q=pages[key]
    box=q['plot']['bounds']
    palette={**q['palette'],'white':'#ffffff'}
    scale=112
    w,h=round(scale*(box[2]-box[0]+1)/2),round(scale*(box[3]-box[1]+1))
    im=Image.new('RGB',(w,h),palette['paper'])
    draw=ImageDraw.Draw(im,'RGBA')
    font=ImageFont.load_default(size=round(scale*.65))
    def pos(x,y):
        return (round(scale*(x-box[0]+.5)/2),round(scale*(y-box[1]+.5)))
    def visit(i,X=0,Y=0,tone='body'):
        obj=s[i]
        at=obj['at']
        if isinstance(at,dict):
            # At integral time, the local horizontal displacement is zero.
            a,b=0,at['steps'][0][-1]
        else:
            a,b=at
        X+=a
        Y+=b
        ink=obj['ink']
        if isinstance(ink,list):
            tone={416:'rule',426:'body',668:'#ffa65326'}.get(i,'two')
        elif ink is not None:
            tone=ink
        color=palette.get(tone,tone)
        if 'parts' in obj:
            for j in obj['parts']:
                visit(j,X,Y,tone)
        elif 'stroke' in obj:
            pts=[pos(X+x,Y+y)for x,y in obj['stroke']]
            width=round(scale*obj['thickness'])
            if len(pts)>1:
                draw.line(pts,fill=color,width=width,joint='curve')
            else:
                x,y=pts[0]
                r=width/2
                draw.ellipse((x-r,y-r,x+r,y+r),fill=color)
        else:
            for l,line in enumerate(obj['writing'].splitlines()):
                for m,ch in enumerate(line):
                    x,y=pos(X+m+.5,Y+l+.5)
                    if ch=='↓':
                        draw.line((x,y-28,x,y+18),fill=color,width=6)
                        draw.polygon([(x-13,y+11),(x+13,y+11),(x,y+28)],fill=color)
                    else:
                        draw.text((x,y),ch,font=font,anchor='mm',fill=color,stroke_width=1)
    visit(drawing(key))
    im.resize((w//2,h//2),Image.Resampling.LANCZOS).save(R/(filename+'.png'))

def figures(terminal):
    for key in named:
        render(key,key)
    for digits in ['11111111','12221','2222','44','341','2141','1412','13112','21131']:
        key=next(k for k,v in terminal.items() if ''.join(map(str,v))==digits)
        render(key,'dial_'+digits)
    render('story.ABCDaaaa','all_in')
    render('story.ABCDaaaawaaaw','holding')
    render('story.ABaawaawaawaaw','two_lanes')
    render('story.ABCDaawaawaawaaw','four_lanes')
    im=Image.new('RGB',(1200,3*395),'#141414')
    d=ImageDraw.Draw(im)
    for i,k in enumerate(['opening','first','imagine','count','story','last','dial_11111111','dial_12221','dial_44']):
        with Image.open(R/(k+'.png')) as f:
            f.thumbnail((398,353))
            x,y=i%3*400,i//3*395
            im.paste(f,(x+(400-f.width)//2,y+(353-f.height)//2))
            d.text((x+200,y+370),k.replace('dial_',''),anchor='mm',font=ImageFont.load_default(22))
    im.save(R/'index.png')

def register():
    txt=(A/'braille_register_168_T2b6d.txt').read_text()
    other=next((A/'flight_payloads').glob('*167*')).read_text()
    def body(s):
        return s[s.index('For the first voice'):]
    eq(body(txt),body(other))
    lines=[x for x in txt.splitlines() if re.match('[⠀-⣿]',x)]
    eq(len(lines),129)
    check(all(len(re.match('[⠀-⣿]+',x)[0])==20 for x in lines))
    bitorder=[0,3,1,4,2,5,6,7]
    M=np.array([[(ord(c)>>bit)&1 for c in line[:20]]for line in lines for bit in bitorder],np.int16)
    for l,row in enumerate(lines):
        eq(''.join(chr(0x2800+sum(int(v)<<bit for bit,v in zip(bitorder,col)))
                   for col in M[8*l:8*l+8].T),row[:20])
    t=M.sum(1)
    m=M.reshape(-1,8,20)
    load=t.reshape(-1,8)
    eq(int(t.sum()),1038)
    eq(M.sum(0).tolist(),[2,32,43,30,3,40,39,108,54,56,96,4,37,134,87,52,75,48,59,39])
    eq(np.bincount(t).tolist(),[498,246,160,75,36,8,4,2,2,1])
    eq(load.sum(0).tolist(),[134,124,130,128,119,135,141,127])
    eq(np.where(t.cumsum()==1006)[0].tolist(),[1002,1003])
    eq(len([v for v in t if v>0]),534)
    eq([int(np.count_nonzero(M[i:i+5].sum(0)))for i in [79,747]],[5,4])
    check('1,006 (96.9%)' in txt and round(100*1006/1038,1)==96.9)
    ix=np.flatnonzero(t)
    gap=np.diff(ix)
    i=gap.argmax()
    eq((ix[i],ix[i+1],gap[i]-1,ix[-1],sum(t[:229])),(228,444,215,1028,285))
    eq((t[444:446].tolist(),t[444:448].sum(),(M[444:448].sum(0)>0).sum()),([7,7],17,16))
    eq(np.where((t[:-1]+t[1:])>=14)[0].tolist(),[444])
    eq(np.where(t>=7)[0].tolist(),[7,227,444,445,565])
    eq(np.where(m.sum((1,2))==0)[0].tolist(),[19,*range(29,55)])
    eq(np.where(M[:,0])[0].tolist(),[4,39])
    eq(np.count_nonzero(m.sum(1)),696)
    runs=np.zeros_like(M)
    for i in range(len(M)):
        runs[i]=M[i]*(1+runs[i-1])
    eq(np.argwhere(runs>=13).tolist(),[[460,13]])
    quote=[]
    for l,row in enumerate(lines):
        if '“' in row:
            c=row.index('“')-24
            ts=(np.flatnonzero(m[l,:,c])+8*l).tolist()
            check(ts,l,c)
            quote.append((l,c+1,ts,row.split('“')[1].split('”')[0]))
    eq(len(quote),18)
    eq([x for x in quote if len(x[2])>1][0][2],[225,227,228])
    table('quotes.csv',[['line','column','candidate_slots','opening_line'],*quote])
    table('register.csv',[['slot','seconds','load','columns_1_based']]+
          [[i,i*16,t[i],' '.join(map(str,np.flatnonzero(row)+1))] for i,row in enumerate(M)])
    # Exact conditional probability of full alignment, permuting all quoted
    # speaker labels (including repeats) among the same opening lines.
    counts=Counter(c-1 for l,c,ts,q in quote)
    options=tuple(sorted(counts))
    def permanent(allowed):
        dp={tuple(counts[c] for c in options):1}
        for bits in allowed:
            new=Counter()
            for state,n in dp.items():
                for i,c in enumerate(options):
                    if state[i] and bits[c]:
                        new[state[:i]+(state[i]-1,)+state[i+1:]]+=n
            dp=new
        return sum(dp.values())
    avail=[m[l].sum(0)>0 for l,c,ts,q in quote]
    num=permanent(avail)
    den=factorial(18)
    for v in counts.values():
        den//=factorial(v)
    exact=F(num,den)
    # Conditional randomization. Independent cyclic offsets per nonempty
    # cell preserve the complete 8-place circular pattern and line envelope.
    N=9999
    rng=np.random.default_rng(6301)
    L,C=np.nonzero(m.sum(1))
    cells=m[L,:,C]
    patterns=np.stack([np.roll(cells,k,axis=1) for k in range(8)],axis=0)
    def pairs(z):
        return (z*(z-1)//2).sum(axis=-1)
    def motif(z):
        return ((z[:,:-4]==1)&(z[:,1:-3]==2)&(z[:,2:-2]==2)&
                (z[:,3:-1]==2)&(z[:,4:]==1)).sum(1)
    eq(pairs(t),875)
    hit=np.flatnonzero((np.lib.stride_tricks.sliding_window_view(t,5)==[1,2,2,2,1]).all(1))
    eq(hit.tolist(),[79,747])
    eq(load[-1].tolist(),[1,2,1,3,1,0,0,0])
    observed=[875,14,2,int(((load.sum(0)*8-1038)**2).sum())]
    outcomes=[]
    for start in range(0,N,128):
        n=min(128,N-start)
        shifts=rng.integers(8,size=(n,len(L)))
        vals=patterns[shifts,np.arange(len(L))]
        z=np.zeros((n,129,8),np.int16)
        np.add.at(z,(np.arange(n)[:,None],L),vals)
        z=z.reshape(n,-1)
        outcomes.append(np.column_stack((pairs(z),(z[:,:-1]+z[:,1:]).max(1),motif(z),
                         ((8*z.reshape(n,129,8).sum(1)-1038)**2).sum(1))))
    draws=np.vstack(outcomes)
    tests={}
    for name,value,sample in zip(['pairs','max_two','motif','phase_imbalance'],observed,draws.T):
        exc=int((sample>=value).sum())
        tests[name]=dict(observed=value,null_mean=float(sample.mean()),sd=float(sample.std()),
                         q=np.percentile(sample,[2.5,97.5]),exceed=exc,p=(1+exc)/(N+1))
    eq(F(sum(int(c.sum())**2-int((c*c).sum()) for c in m.sum(1)),16),
       sum(F(int(a)*int(b),8) for c in m.sum(1) for a,b in combinations(c,2)))
    print('pairs exact mean',F(sum(int(c.sum())**2-int((c*c).sum()) for c in m.sum(1)),16))
    eq((num,den),(20174574,11115232128000))
    eq(sum(len(q[2])==1 for q in quote),15)
    eq([v['exceed'] for v in tests.values()],[6,169,2051,8859])
    eq([round(v['null_mean'],3)for v in tests.values()],[794.483,10.984,.840,49393.794])
    eq((len(M)*16,215*16,216*16,16*8,13*16),(16512,3440,3456,128,208))
    print('quote permanent' ,num,den,float(exact),'MC',tests)
    tests['quotes']=dict(matches=num,total=den,p=float(exact))
    save('register_tests.json',tests)
    # Whole timeline with voids retained, no interpolation.
    im=Image.new('RGB',(1240,500),'#0d1c21')
    d=ImageDraw.Draw(im)
    def label(x,y,text,size=16,col='#dfe6d4'):
        d.text((x,y),text,font=ImageFont.load_default(size),fill=col)
    label(98,16,'Twenty columns across 1,032 displayed places',24)
    label(98,52,'Each horizontal pixel spans 16 seconds.   Gold marks show candidate dots for quote openings.')
    d.rectangle((98+229,84,98+443,446),fill='#26343c')
    for i in range(0,1032,100):
        d.line((98+i,84,98+i,446),fill='#314348')
        label(94+i,454,str(i),13)
    for c in range(20):
        label(62,86+14*c,str(c+1),12)
        y=91+c*14
        for j in np.flatnonzero(M[:,c]):
            d.line((98+j,y-4,98+j,y+4),fill='#89d5c9')
    for _,c,ts,_ in quote:
        for j in ts:
            y=91+14*(c-1)
            d.ellipse((96+j,y-2,100+j,y+2),fill='#ffc15e')
    for j,v in enumerate(t):
        if v:
            d.line((98+j,446-8*v,98+j,446),fill='#ef9c6d')
    label(32,421,'load',14)
    label(368,208,'215 empty places',16)
    im.save(R/'register.png')
    eq([v['q'].astype(int).tolist() for v in tests.values() if 'q' in v],
       [[753,838],[9,13],[0,3],[11872,111968]])
    eq([name for name,d in {**tests,'flower':{'p':1/99}}.items() if d['p']<.05/6],
       ['pairs','quotes'])
    eq(F(sum(int(c.sum())**2-int((c*c).sum()) for c in m.sum(1)),16),F(6357,8))
    eq((t[444:].sum(),t[7],np.nonzero(m[5,:,13])[0].tolist()),(753,9,[0]))
    return tests

def pearl():
    draft=next((A/'flight_payloads').glob('*163*')).read_text()
    eq(re.findall(r'^([+−]\d) ',draft,re.M),(['+'+str(i) for i in range(1,7)]+['−1','−2'])*2)
    check('one before it at this station' in draft and 'B2 waits for A2' in draft)
    # Witness only. Columns of work by station, rows by tile.
    for delta in range(-2,7):
        a,b,c=0,2+delta,5
        for i,(da,db,dc) in enumerate([(1,1,1),(3,1,1),(4,2,1)]):
            a+=da
            b=max(a,b)+db
            c=max(b,c)+dc
            eq((b,c),[(max(2,3+delta),max(6,4+delta)),
                      (max(5,4+delta),max(7,5+delta)),
                      (max(10,6+delta),max(11,7+delta))][i])
    # Locked at delta=0, minimal nonnegative lifts for positive delays.
    for delta in range(7):
        x,y=max(0,delta-1),max(0,delta-2)
        moved=[(1+x,3+delta,6+y),(4+x,5+x,7+y),(8+x,10+x,11+x)]
        for i,(a,b,c) in enumerate(moved):
            prev=moved[i-1] if i else (x,2+delta,5+y)
            da,db,dc=[(1,1,1),(3,1,1),(4,2,1)][i]
            eq(b,(prev[1] if i==0 else a)+db)
            eq(c,(prev[2] if i<2 else b)+dc)
            check(a==prev[0]+da and b>=max(prev[1],a)+db and c>=max(prev[2],b)+dc)


def metadata(f,im):
    data=f.read_bytes()
    out={'file':f.name,'sha256':sha(f),'bytes':len(data),'mode':im.mode,
         'dimensions':im.size,'ratio':str(F(*im.size)),'info_keys':sorted(im.info)}
    if im.format=='PNG':
        eq(data[:8],b'\x89PNG\r\n\x1a\n')
        pos=8
        chunks=[]
        while pos<len(data):
            n=int.from_bytes(data[pos:pos+4],'big')
            block=data[pos+4:pos+n+8]
            eq(zlib.crc32(block),int.from_bytes(data[pos+n+8:pos+n+12],'big'))
            chunks.append([block[:4].decode(),n])
            if block[:4]==b'IHDR':
                out['header']=struct.unpack('>IIBBBBB',block[4:])
            pos+=n+12
        eq(pos,len(data))
        eq(chunks[-1],['IEND',0])
        out['chunk_counts']=dict(Counter(k for k,n in chunks))
        out['chunk_sizes']=chunks
        exif=im.getexif()
        if exif:
            out['exif_ifd']=dict(exif.get_ifd(34665))
            eq(out['exif_ifd'],{40961:1,40962:im.width,40963:im.height})
    else:
        eq(im.format,'JPEG')
        eq(data[-2:],b'\xff\xd9')
        out.update(app=[(k,len(v)) for k,v in im.applist],
                   qtable_sums=[sum(v) for v in im.quantization.values()],
                   density=im.info['jfif_density'],subsampling=im.layer)
        if 'icc_profile' in im.info:
            out['icc_bytes']=len(im.info['icc_profile'])
    if im.mode=='RGBA':
        alpha=np.asarray(im)[:,:,3]
        if f.name[:2] in ['11','13']:
            eq(np.unique(np.where(alpha<255)[0]).tolist(),[im.height-1])
            eq(np.unique(alpha[-1]).tolist(),[206 if f.name[:2]=='11' else 129])
        else:
            eq(alpha.min(),255)
        out['alpha']=[int(alpha.min()),int(alpha.max()),int((alpha<255).sum())]
    return out

def correlate(a,b):
    a=a.astype(float).ravel()
    b=b.astype(float).ravel()
    a-=a.mean()
    b-=b.mean()
    return float(a@b/sqrt((a@a)*(b@b)))

def metrics(f,a):
    """Native pixel measurements, independent of OCR."""
    g=cv2.cvtColor(a,cv2.COLOR_RGB2GRAY)
    h,w=g.shape
    rgb=a.reshape(-1,3).astype(np.uint32)
    exact=rgb@np.array([65536,256,1],np.uint32)
    colors,freq=np.unique(exact,return_counts=True)
    bins=(rgb>>4)@np.array([256,16,1],np.uint32)
    hist=np.bincount(bins,minlength=4096)
    def tohex(i):
        return '#'+''.join(f'{(int(i)>>n&15)*16+8:02x}'for n in (8,4,0))
    order=np.argsort(-hist,kind='stable')[:5]
    edges=cv2.Canny(g,60,140,L2gradient=True)
    lines=cv2.createLineSegmentDetector(0).detect(g)[0]
    lines=lines.reshape(-1,4) if lines is not None else np.empty((0,4))
    vec=lines[:,2:]-lines[:,:2]
    lengths=np.linalg.norm(vec,axis=1)
    angles=np.degrees(np.arctan2(vec[:,1],vec[:,0]))%180
    long=lines[lengths.argsort()[::-1][:5]]
    # Hann window. Exclude DC and variation slower than 6 cycles per short side.
    win=np.hanning(h)[:,None]*np.hanning(w)
    ft=abs(np.fft.fft2((g-np.average(g,weights=win))*win))**2
    ky=np.fft.fftfreq(h)[:,None]
    kx=np.fft.fftfreq(w)[None,:]
    freq2=ky**2+kx**2
    ft[freq2<(6/min(h,w))**2]=0
    y,x=np.unravel_index(ft.argmax(),ft.shape)
    peak=[round(kx[0,x]*w),round(ky[y,0]*h)]
    # Dominant row/column recurrence of gradients, excluding tiny offsets.
    lags=[]
    for axis in (0,1):
        u=edges.mean(axis)
        u-=u.mean()
        ac=np.correlate(u,u,'full')[len(u)-1:]
        ac/=ac[0]
        imax=int(np.argmax(ac[8:len(u)//2])+8)
        lags.append([imax,float(ac[imax])])
    mask=(a==255).all(2)
    def bbox(mask):
        y,x=np.nonzero(mask)
        return [int(x.min()),int(y.min()),int(x.max()),int(y.max())] if len(x) else None
    r,g0,b=a.astype(np.int16).transpose(2,0,1)
    hot=(r>238)&(g0>45)&(r-b>90)&(r-g0>25)
    stats=cv2.connectedComponentsWithStats(hot.astype('uint8'))[2][1:]
    return dict(unique=len(freq),mode_RGB=f'#{int(colors[freq.argmax()]):06x}',
        top_bins=[(tohex(i),float(hist[i]/g.size)) for i in order],
        mean_rgb=rgb.mean(0),sigma=float(g.std()),white=[int(mask.sum()),bbox(mask)],
        black=[int((exact==0).sum()),bbox((a==0).all(2))],
        warm_components=stats[np.argsort(-stats[:,4])][:7].tolist(),
        symmetry=[correlate(g,z) for z in (g[:,::-1],g[::-1,:],g[::-1,::-1])],
        edges=float((edges>0).mean()),n_lines=len(lines),lines_over_8pct=int((lengths>.08*w).sum()),
        longest=np.rint(long).astype(int).tolist(),
        orientation10deg=np.histogram(angles,np.arange(0,181,10),weights=lengths)[0],
        peak_cycles=peak,peak_period=float(1/np.sqrt(freq2[y,x])),
        high_power_share=float(ft[freq2>=.125**2].sum()/ft.sum()),edge_lags_xy=lags)

def ocr(f,crop=None,psm=11):
    cmd=['tesseract',str(f) if crop is None else 'stdin','stdout','-l','eng','--psm',str(psm),'tsv']
    buf=None if crop is None else cv2.imencode('.png',crop)[1].tobytes()
    ans=subprocess.run(cmd,input=buf,capture_output=True,check=True).stdout.decode()
    return [r for r in csv.DictReader(ans.splitlines(),delimiter='\t',quoting=csv.QUOTE_NONE)
            if r.get('level')=='5' and r.get('text')]

def raster():
    out={}
    thumbs=[]
    details={}
    pair=[]
    ocrlist=[['image','x','y','width','height','confidence','token']]
    for f in sorted((A/'images').glob('*')):
        n=f.name[:2]
        with Image.open(f) as im:
            m=metadata(f,im)
            a=np.asarray(im.convert('RGB'))
            thumb=im.convert('RGB')
            thumb.thumbnail((352,232))
            thumbs.append((n,thumb))
        m.update(metrics(f,a))
        out[n]=m
        words=ocr(f)
        for r in words:
            ocrlist.append([n,*[r[k] for k in ['left','top','width','height','conf','text']]])
        m['ocr_80']=[r['text'] for r in words if float(r['conf'])>=80]
        if n=='01':
            v=np.abs(np.diff(a[174:252].mean(2),axis=1)).mean(0)
            walls=[67,131,196,262,327,392]
            amps=[min(v[i-1],v[i]) for i in walls]
            check(min(amps)>44)
            details['01']=[walls,amps]
        if n=='04':
            g=a.mean(2).astype('float32')
            score=cv2.matchTemplate(g[:180],g[43:135,1636:1939],cv2.TM_CCOEFF_NORMED)
            matches=[]
            for j in range(4):
                v=score[:,512*j:512*j+210]
                y,x=np.unravel_index(abs(v).argmax(),v.shape)
                matches.append([512*j+int(x),int(y),float(v[y,x])])
            eq([i[:2] for i in matches],[[15,43],[666,43],[1204,43],[1636,43]])
            eq([round(v,3) for x,y,v in matches],[-.958,.976,-.972,1.0])
            details['04']=dict(title_matches=matches,non_gray=float(np.mean(a.max(2)!=a.min(2))),
                               max_channel_range=int((a.max(2)-a.min(2)).max()))
        if n in ['06','12']:
            pair.append(a)
        if n=='09':
            eq(m['white'],[43022,[193,501,1722,579]])
            line=ocr(f,(255*(a[450:620].min(2)<250)).astype('uint8'),7)
            details['09']=' '.join(v['text']for v in line)
        if n=='11':
            eq(m['black'],[136*48,[1902,956,2037,1003]])
        if n=='13':
            eq(m['white'],[3662,[582,1229,1365,1317]])
        if n=='08':
            details['08']=chart(a)
        if n=='10':
            details['10']=flower(a)
        print(n,m['dimensions'],m.get('chunk_counts',m.get('qtable_sums')),m.get('alpha',''),
              m['unique'],m['top_bins'][0][0],*[round(v,3)for v in m['symmetry']],
              round(100*m['edges'],2),round(m['peak_period'],2),round(100*m['high_power_share'],2),
              m['lines_over_8pct'],m['longest'][:1],flush=True)
    eq(len(out),14)
    im=Image.new('RGB',(4*365,4*272),'#10161a')
    d=ImageDraw.Draw(im)
    for i,(n,f) in enumerate(thumbs):
        x,y=i%4*365,i//4*272
        im.paste(f,(x+(365-f.width)//2,y+(232-f.height)//2))
        d.text((x+182,y+250),n+'    '+' × '.join(map(str,out[n]['dimensions'])),
               anchor='mm',font=ImageFont.load_default(17))
    im.save(R/'catalog.png')
    a,b=pair
    diff=a.astype(float)-b
    shift,response=cv2.phaseCorrelate(a.mean(2),b.mean(2))
    details['06_12']=dict(correlation=correlate(a,b),mae=float(abs(diff).mean()),
          rmse=float(np.sqrt((diff**2).mean())),equal=float((a==b).all(2).mean()),
          shift=shift,response=response)
    check(max(map(abs,shift))<.003)
    eq(round(details['06_12']['correlation'],6),.995320)
    for n,v in out.items():
        eq(v['sha256'][:16],next(d for k,l,d in json.loads((A/'MANIFEST.json').read_text())['images']
                                  if k==v['file']))
    verify_pixels(out,details)
    save('image_audit.json',out)
    save('measurements.json',details)
    table('ocr.csv',ocrlist)
    print('image details in measurements.json and image_audit.json')
    return out

def chart(a):
    u=a.mean(2)
    endpoints=[]
    for x in (105,120):
        v=u[170:945,x-3:x+4].max(1)
        yy=find_peaks(v,height=145,distance=10)[0]+170
        endpoints.append(yy.tolist())
    eq(endpoints,[[219,355,491,627,763],[356,491,628,764,899]])
    lattice=[225+156*i for i in range(5)]
    for x in lattice:
        eq(int(u[138:985,x-2:x+3].mean(0).argmax()),2)
    scores=[]
    for x,sign,base in [(105,-1,288),(120,1,424)]:
        for j in range(4):
            theta=np.deg2rad(np.arange(-88,89))
            y=np.rint(base+136*j+68*np.sin(theta)).astype(int)
            xx=np.rint(x+36*sign*np.cos(theta)).astype(int)
            scores.append([float(u[y,xx+offset].mean()) for offset in (-6,0,6)])
    check(all(v[1]>max(v[0],v[2])+45 for v in scores))
    # Count contrast ridges only. No audio or note reconstruction.
    ridge=[]
    for y in range(220,900,136):
        z=a[y+20:y+116,190:880].mean(0)
        g=z-gaussian_filter1d(z,6,axis=0)
        pk=find_peaks(g.mean(1),height=7,distance=5)[0]
        ridge.append([len(pk),int((g[pk,0]-g[pk,2]>10).sum()),int((g[pk,2]-g[pk,0]>8).sum())])
    eq([v[0] for v in ridge],[14,20,22,17,12])
    check((1,2,2,2,1) in schedules('AB'))
    eq([v for v in schedules('AB') if len(v)==5],[(1,2,2,2,1)])
    return dict(arc_endpoints=endpoints,x_grid=lattice,arc_brightness=scores,ridges=ridge)


def flower(a):
    # Unwrap about the image midpoint. Polar samples each 0.02 degree.
    n=18000
    t=2*pi*np.arange(n)/n
    r=np.arange(473,512)[:,None]
    def unwrap(dx=0,dy=0):
        coord=(549.5+dy-r*np.cos(t),549.5+dx+r*np.sin(t))
        return np.stack([map_coordinates(c.astype(float),coord,order=1)
                         for c in a.transpose(2,0,1)],axis=-1)
    z=unwrap()
    eq(z.mean((1,2)).argmax()+473,488)
    b=z-(np.roll(z,16,1)+np.roll(z,-16,1))/2
    v=np.percentile(b[17:23].mean(2),20,axis=0)
    peaks=find_peaks(np.tile(v,3),height=16,distance=25)[0]-n
    raw=[int(i) for i in peaks if 0<=i<n]
    ticks=[]
    for i in raw:
        rr,gg,bb=b[17:23,i].mean(0)
        if gg-rr>7 or (rr>gg and rr>55):
            ticks.append(i)
    eq(len(ticks),24)
    long=np.where(b[26:31,ticks].mean((0,2))>30)[0].tolist()
    eq(long,list(range(0,24,3)))
    tau=(sqrt(5)-1)/2
    G=360*(1-tau)
    S=360*tau
    k=np.arange(24)
    pred=np.minimum(k,12)*S/12+np.maximum(0,k-12)*G/12
    tickangles=np.array(ticks)/50
    e=tickangles-pred
    check(max(abs(e))<.04)
    design=np.minimum(k,24-k)/12
    split=S+design@e/(design@design)
    # Fixed visual hypotheses checked by polar circular center-surround
    # filters. Mask r=487..489 in both center and surround.
    yy,xx=np.mgrid[473:504,-62:63]
    dist=np.hypot(yy-488,xx*pi/9000*488)
    def disk(rad,unwrapped):
        inner=1.*(dist<rad)
        outer=1.*((dist>rad)&(dist<rad+3))
        inner[abs(yy-488)<=1]=0
        outer[abs(yy-488)<=1]=0
        u=unwrapped[:31].mean(2)
        return fftconvolve(np.pad(u,((0,0),(62,62)),mode='wrap'),
                         inner/inner.sum()-outer/outer.sum(),mode='valid')[0]
    big=disk(7,z)
    small=disk(5,z)
    bright=find_peaks(big,distance=90,height=19)[0]
    tiny=find_peaks(small,distance=90,height=60)[0]
    eq((len(bright),len(tiny)),(14,2))
    strong=[int(i) for i in bright if min(abs(tiny-i))>50]
    # Manually identified faint, lettering-overlapped disk at the bottom.
    # Keep it out of the fit. Check its two tangential edges separately.
    theta=np.sort((179+np.arange(13)*G)%360)
    main=np.delete(theta,abs(theta-179).argmin())
    phase=np.mean(np.array(strong)/50-main)
    residual=np.array(strong)/50-main-phase
    check(max(abs(residual))<.04)
    weak=round(179*50)
    y=z[6+5:15].mean((0,2))
    y=gaussian_filter1d(y,3,mode='wrap')
    delta=np.roll(y,-5)-np.roll(y,5)
    paired=np.minimum(np.roll(delta,40),-np.roll(delta,-40))
    where=weak-25+np.argmax(paired[weak-25:weak+26])
    check(abs(where/50-179-phase)<.13 and big[weak]>9)
    angles=np.sort([*strong,where])/50
    gaps=np.diff(np.r_[angles,angles[0]+360])
    cls=gaps<26
    eq(cls.sum(),5)
    check(max(abs(gaps-np.where(cls,360*tau**6,360*tau**5)))<.15)
    # Null with identical short/long gap counts. Optimize starting phase.
    ideal=np.diff(np.r_[theta,theta[0]+360])<26
    words={tuple(np.roll(ideal,i))for i in range(13)}
    eq(len(words),13)
    eq(tuple(cls) in words,True)
    total=sum(tuple(i in subset for i in range(13)) in words
              for subset in combinations(range(13),5))
    eq(F(total,comb(13,5)),F(1,99))
    eq(sp.simplify(5*((sp.sqrt(5)-1)/2)**6+8*((sp.sqrt(5)-1)/2)**5),1)
    tinyangles=tiny/50
    check(np.max(abs(tinyangles-[.85*S,S+.15*G]))<.05)
    eq([round(x,6) for x in [S,G]],[222.492236,137.507764])
    eq([round(x,4) for x in [360*tau**6,360*tau**5]],[20.0621,32.4612])
    check(abs(S+.15*G-.85*S-54)<1e-12)
    eq(len([x for x in pred[::3] if abs(x/45-round(x/45))<1e-8]),1)
    # Sensitivity to one half pixel center changes along either axis.
    sensitivity=[]
    for dx,dy in [(.5,0),(-.5,0),(0,.5),(0,-.5)]:
        u=unwrap(dx,dy)
        c=u-(np.roll(u,16,1)+np.roll(u,-16,1))/2
        f=c[17:23].mean((0,2))
        def localized(f,idx):
            return np.array([i-9+np.argmax(f[(i+np.arange(-9,10))%n]) for i in idx])/50
        err=localized(f,ticks)-pred
        res=localized(disk(7,u),strong)-main
        sensitivity.append([float(max(abs(err))),float(max(abs(res-res.mean())))])
    # Rim strip. Each row spans a clockwise quadrant.
    canvas=Image.new('RGB',(1440,4*150),'#10161a')
    d=ImageDraw.Draw(canvas)
    for i,strip in enumerate(np.split(z,4,axis=1)):
        y0=i*150
        pic=Image.fromarray((strip[::-1]*1.7).clip(0,255).astype('uint8'))
        canvas.paste(pic.resize((1440,102)),(0,y0))
        for deg in range(0,90,5):
            d.text((16*deg,y0+115),str(i*90+deg),font=ImageFont.load_default(15))
            d.line((16*deg,y0+102,16*deg,y0+112),fill='white')
    canvas.save(R/'flower_rim.png')
    return dict(raw_candidates=np.array(raw)/50,ticks=tickangles,major_idx=long,
                golden_split=S,split_fit=split,tick_rms=np.sqrt(np.mean(e**2)),tick_max=max(abs(e)),
                strong=np.array(strong)/50,strong_min=big[strong].min(),faint=where/50,
                faint_score=big[weak],extra=tinyangles,phase=179+phase,disk_max=max(abs(residual)),
                disk_rms=np.sqrt(np.mean(residual**2)),gaps=gaps,gap_error=max(abs(gaps-np.where(cls,360*tau**6,360*tau**5))),
                center_test=sensitivity)

def verify_pixels(out,details):
    # Rounded regression targets for each row in the image table.
    ref='''01 430 740 15511 #281828 0.293 0.172 0.072 11.19 67.27 63.08 113 25
03 848 544 168028 #585868 0.446 -0.379 -0.365 8.39 83.61 19.96 105 60
04 2048 532 756 #383838 -0.167 0.348 -0.213 6.33 52.51 21.51 39 108
05 848 544 227832 #b8b8a8 -0.005 0.072 -0.211 13.12 72.97 14.68 119 62
06 860 480 127181 #783828 0.147 0.001 -0.130 12.51 65.53 19.15 51 0
08 960 1280 23135 #281828 0.529 0.374 0.305 1.88 80.00 9.78 70 24
09 1920 1080 76583 #8858b8 0.245 0.236 0.041 0.37 180.00 6.08 1 1
10 1100 1100 128368 #181818 0.488 0.486 0.415 4.45 136.44 15.78 72 106
11 2048 1006 305235 #582828 0.151 0.063 -0.108 5.79 167.67 25.32 77 1244
12 860 480 118505 #783828 0.146 0.001 -0.130 12.25 65.53 19.53 53 0
13 2048 1428 389599 #f8e8c8 0.700 -0.661 -0.681 3.50 169.46 7.93 97 1416
14 848 544 172958 #c8b8b8 0.279 -0.026 -0.211 9.10 63.12 19.27 142 37
15 848 544 185896 #984828 0.660 -0.670 -0.730 8.74 90.15 21.02 70 115
17 1000 642 153133 #a8c8b8 -0.025 -0.006 -0.032 6.38 69.37 11.50 43 0
'''
    for n,m in out.items():
        row=' '.join(map(str,[n,*m['dimensions'],m['unique'],m['top_bins'][0][0],
            *[f'{v:.3f}'for v in m['symmetry']],f"{m['edges']*100:.2f}",f"{m['peak_period']:.2f}",
            f"{m['high_power_share']*100:.2f}",m['lines_over_8pct'],m.get('chunk_counts',{}).get('IDAT',0)]))
        eq(row,next(r for r in ref.splitlines()if r.startswith(n+' ')))
        if 'chunk_counts' in m:
            eq(set(m['chunk_counts']),{'IHDR','IDAT','IEND'} |
               ({'sRGB','eXIf'} if n in ['01','05','10'] else {'sBIT'} if n=='04' else set()))
            eq(m['header'][2],8)
    eq([x for x,v in out.items() if 'icc_bytes' in v],['12'])
    eq([x for x,v in out.items() if 'exif_ifd' in v],['01','05','10'])
    eq([x for x,v in out.items() if v['mode']=='RGBA'],['03','05','11','13','14','15'])
    eq(sum('chunk_counts' in v for v in out.values()),11)
    eq(np.diff(details['01'][0]).tolist(),[64,65,66,65,65])
    eq(np.diff([i[0]for i in details['04']['title_matches']]).tolist(),[651,538,432])
    eq(out['08']['edge_lags_xy'][0][0],156)
    eq([out[k]['qtable_sums']for k in ['06','12','17']],[[1858,2780],[441,668],[736,1110]])
    eq(out['12']['icc_bytes'],456)
    eq(details['09'],'A Sonnet for Another Machine')
    eq(details['08']['ridges'],[[14,2,2],[20,4,3],[22,3,4],[17,3,4],[12,2,2]])
    eq((round(details['04']['non_gray']*100,3),details['04']['max_channel_range']),(1.891,6))
    v=details['10']
    eq([round(v[k],4)for k in ['split_fit','tick_rms','tick_max','phase','disk_max','disk_rms']],
       [222.4889,.0145,.0349,179.0179,.0167,.0089])
    eq(v['faint'],179.04)
    eq(v['extra'].tolist(),[189.12,243.1])
    check(max(max(x)for x in v['center_test'])<=.081)
    check(v['gap_error']<.04)
    eq(len(v['raw_candidates']),27)
    for key,x in {'03':[469,28,1,29],'05':[0,13,400,152],'06':[321,145,685,119],
                  '12':[321,145,685,119],'14':[399,231,658,344],'15':[374,310,846,340],
                  '17':[666,318,631,9],'11':[648,302,1396,297],'13':[558,946,0,1043]}.items():
        eq(out[key]['longest'][0],x)
    for key,j,xywh in [('05',0,[701,233,73,74]),('14',0,[502,97,68,55]),
                       ('14',1,[203,201,47,43]),('15',0,[171,0,72,37]),('17',1,[296,227,64,74]),
                       ('17',3,[22,286,61,53])]:
        eq(out[key]['warm_components'][j][:4],xywh)
    # Approximate glyph centers selected by eye.
    marks=[(610,180),(815,405),(961,572),(739,631),(746,838),(558,1004),
           (459,807),(241,795),(405,600),(236,470),(251,231),(460,331),(860,194),(62,600)]
    idx=[4,7,2,10,5,0,8,3,11,6,1,9,-1,-2]
    G=180*(3-sqrt(5))
    points=[]
    for (x,y),k in zip(marks,idx):
        ang=np.degrees(np.arctan2(x-549.5,549.5-y))%360
        diff=(ang-v['phase']-G*k+180)%360-180
        check(abs(diff)<1.5)
        points.append([x,y,k,ang,diff])
    table('flower_landmarks.csv',[['x','y','orbit_index','angle_deg','residual_deg'],*points])
    d=details['06_12']
    eq([round(d[k],3) for k in ['mae','rmse','equal','response']],[4.102,5.719,.013,.969])

def main():
    print('interpreter',sys.version.split()[0], 'isolated',sys.flags.isolated,
          'optimization',sys.flags.optimize,'no_bytecode',sys.dont_write_bytecode,
          'warnings',sys.warnoptions, 'CUDA_VISIBLE_DEVICES',repr(os.environ['CUDA_VISIBLE_DEVICES']))
    inventory()
    action,terminal,branches_summary=graph()
    save('combinatorics.json',branches_summary)
    geometry(action,terminal)
    area_laws()
    timeline(action)
    figures(terminal)
    register()
    pearl()
    raster()
    for filename,expected in {
        'style.json':'e359395b0a195d08dc06ce528d9ead6a16f40b28d5e705a03aa6e9ed33d5542c',
        'states.csv':'9f4261516c05fd322b1260f04b279191d4bc940e4bec80d456b4faace41ae715',
        'terminals.csv':'5cc502389679dd5db3cbc6b82ed560771a52546ee395717fd21e2cbbf159dba5',
        'arcs.csv':'bcc1941f0b588bbc493abdb608d876db88ab23acc92e070b4486ebf8c6974399',
        'combinatorics.json':'9fe2b7b0633de423d7ba036c5da83be45f298a1aa964d185e702fce0c3a3adc6',
        'register.csv':'1cdfc2d4f5c61efde6ad8ed62f54fd79d6714e93f8ac6ec5faf0db3195c07d69',
        'quotes.csv':'5e63c16427222d840c7a440fead413e801111839a5a03d1ddffa0fbbb450de6a',
    }.items():
        eq(sha(D/filename),expected,filename)
    print('PASS')
if __name__=='__main__':
    main()
