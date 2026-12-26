#!/usr/bin/env python3
"""Exact certificates and discrete replay. Decimal observations are read as rationals."""
import bz2
import csv
import hashlib
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
W19 = ROOT / 'dssc_stage2_neural_cpp20'
DATA = ROOT / 'stage2_surprise_replay'
counts = Counter()


def check(group, condition):
    if not condition:
        raise ValueError(f'{group} failed after {counts[group]} checks')
    counts[group] += 1


def sealed(path, digest):
    data = path.read_bytes()
    check('seal', hashlib.sha256(data).hexdigest() == digest)
    return data


def reject(value):
    raise ValueError(value)


def read(path, digest):
    return json.loads(sealed(path, digest), parse_float=Q, parse_constant=reject)


SITES = tuple(i for i in range(16) if i % 4)
ROWS = tuple(row for i in range(0, 16, 4)
             for row in ((i+1, (i+6)%16, i+3), (i+1, (i+4)%16, i+2)))
INC = {p: [j for j, row in enumerate(ROWS) if p in row] for p in SITES}


def bad(x, parity, j):
    a, b, c = (x[p] for p in ROWS[j])
    if 8 in (a,b,c):
        return True
    if j % 2:
        return (a+b+c)%2 != parity[j//2]
    return (a+b-c)%8 != 0


def failures(x, parity):
    return {j for j in range(8) if bad(x, parity, j)}


def ham(x, y):
    return sum(a != b for a, b in zip(x, y, strict=True))


def lower(drop, degree=2):
    return (max(0, drop)+degree-1)//degree


def local(a, b, c, pa, pb):
    # Conditional minimum edits to A_g, B_next, C_g at fixed input parities.
    u, v = a%2 != pa, b%2 != pb
    return u + v + (c%2 != (pa+pb)%2 or (not u and not v and (a+b)%8 != c))


def distance(x, parity):
    costs = []
    for g in range(4):
        i, n = 4*g, (4*g+4)%16
        costs.append([local(x[i+1], x[n+2], x[i+3], (parity[g]-x[n]-p)%2, q)
                      for p, q in product(range(2), repeat=2)])
    return min(sum(costs[g][2*s[g]+s[(g+1)%4]] for g in range(4))
               for s in product(range(2), repeat=4))


def basis(d):
    return 'repair' if d < 0 else 'regress' if d > 0 else 'neutral'


def discrete_theory():
    check('degree', max(map(len, INC.values())) == 2 and all(len(r)==3 for r in ROWS))
    for a,b,c in product(range(8), repeat=3):
        for p,q in product(range(2), repeat=2):
            ref = min((a!=u)+(b!=v)+(c!=(u+v)%8)
                      for u in range(p,8,2) for v in range(q,8,2))
            check('local_min', local(a,b,c,p,q) == ref)
    # All incident row truth patterns. Unaffected rows cancel in the difference.
    for degree in (1,2,3,4):
        for old,new in product(product(range(2),repeat=degree), repeat=2):
            check('incidence', abs(sum(old)-sum(new)) <= degree)
    # A=1 breaks parity and modular rows simultaneously. A=3 stays bad.
    z = [0]*16
    v = lambda x: len(failures(x,[0]*4))
    def state(a):
        x = z.copy()
        x[1] = a
        return x
    start = state(1)
    check('stall', v(start)==2 and distance(start,[0]*4)==1)
    for values, expected in [([1,1], (0,0,0)), ([1,0], (1,0,0)),
                             ([1,3,1,0,1,0], (2,2,1))]:
        events = Counter()
        path = list(map(state,values))
        for x,y in zip(path,path[1:]):
            events[basis(v(y)-v(x))] += ham(x,y)
        check('stall', tuple(events[k] for k in ('repair','neutral','regress')) == expected)
        check('stall', sum(events.values()) >= ham(start,path[-1]) >= lower(v(start)-v(path[-1])))
    flip = lambda x,y: sum(x[p]!=8 and x[p]!=y[p] for p in SITES)
    check('mask', v(state(8))==2 and v(z)==0 and flip(state(8),z)==0)
    check('mask', flip(start,state(8))==1 and v(start)==v(state(8)))
    # A direct tight instance for every positive degree in this finite family.
    for degree in range(1,9):
        for edits in range(1,5):
            before = [1]*edits+[0]*(2*degree*edits)
            after = [0]*len(before)
            def residual(y):
                return sum((y[i]+y[edits+2*j]-y[edits+2*j+1])%8 != 0
                           for i in range(edits) for j in range(i*degree,(i+1)*degree))
            check('tight', ham(before,after)==lower(residual(before)-residual(after),degree)==edits)
    # One failed parity, all modular equations valid. A or B alone breaks a sum.
    check('strict_distance', len(failures(z,[1,0,0,0]))==1 and distance(z,[1,0,0,0])==2)


def change(x, p, value, parity):
    before = sum(bad(x, parity, j) for j in INC[p])
    x[p] = value
    return sum(bad(x, parity, j) for j in INC[p])-before


def audit_case(parts, naive, parity, full, stats):
    ticks = []
    for k in range(16):
        xy, latch, hard = parts[3*k:3*k+3]
        ticks.append((list(map(int,xy[:16])),list(map(int,xy[16:])),int(latch),int(hard)))
    old = [8 if i%4 else naive[i] for i in range(16)]
    first = [next(x[p] for _,x,_,_ in ticks if x[p]!=8) for p in range(16)]
    carried = old.copy()
    shadow = first.copy()
    vi = len(failures(first,parity))
    previous_latch = 0x1111
    history = [[] for _ in range(16)]
    pending = {}
    touched = set()
    a = Counter()
    for k,(candidate,x,latch,hard) in enumerate(ticks):
        check('scan', len(x)==len(candidate)==16 and max(x+candidate)<=8 and
              all(x[p]==candidate[p]==naive[p] for p in range(0,16,4)))
        check('scan', all((old[p]==8 or old[p]==candidate[p]) and x[p] in (8,candidate[p])
                          for p in SITES))
        resets = {p for p in SITES if candidate[p]!=8 and x[p]==8}
        flips = {p for p in resets if old[p]!=8}
        check('scan', len(resets)<=2 and (k<15 or not resets) and
              hard & ~sum(1<<p for p in resets)==0)
        conflicts = {j for j in failures(candidate,parity) if all(candidate[p]!=8 for p in ROWS[j])}
        for p in resets:
            if hard>>p & 1:
                rows = conflicts.intersection(INC[p])
                check('witness', bool(rows))
                if full:
                    rows = {j for j in rows if ROWS[j][-1]==p}
                    check('owner', len(rows)==1)
                touched.update(rows)
                a['hard_old' if p in flips else 'hard_new'] += 1
            else:
                check('soft', p in flips)
                a['soft_old'] += 1
        a['latch_flips'] += (previous_latch^latch).bit_count()
        a['unset'] += (previous_latch & ~latch).bit_count()
        check('monotone', (previous_latch & ~latch)==0)
        previous_latch = latch
        a['resets'] += len(resets)
        a['flips'] += len(flips)
        a['scan_'+basis(len(failures(x,parity))-len(failures(old,parity)))] += len(flips)
        if old==x and resets:
            a['stall_ticks'] += 1
            if k==14:
                a['stall15'] += 1
        if k>=2 and x==ticks[k-2][1] and x!=old:
            a['label_buffer_2cycle'] += 1
        literal = old.copy()
        for p in SITES:
            if p in flips:
                d = change(literal,p,8,parity)
                check('mask', 0<=d<=len(INC[p]))
                a['literal_'+basis(d)] += 1
                pending[p] = (k, 'hard' if hard>>p&1 else 'soft')
            if old[p]==8 and x[p]!=8:
                h = history[p]
                delta = change(carried,p,x[p],parity)
                if h:
                    a['online_'+basis(delta)] += 1
                    a['online_drop'] -= delta
                    last, reason = pending.pop(p)
                    d = change(shadow,p,x[p],parity)
                    a['paired_'+basis(d)] += 1
                    a[reason+'_'+basis(d)] += 1
                    a['drop'] -= d
                    a['same'] += x[p]==h[-1]
                    a['immediate_same'] += x[p]==h[-1] and last+1==k
                    a['ABA'] += len(h)>=2 and h[-2]==x[p]!=h[-1]
                else:
                    a['free_drop'] -= delta
                h.append(x[p])
        old = x
    final = failures(old,parity)
    vf = len(final)
    check('pair', not pending and shadow==old and 8 not in old and vi-vf==a['drop'])
    check('carry', carried==old and a['free_drop']+a['online_drop']==8-vf)
    for prefix in ('literal_', 'scan_', 'paired_', 'online_'):
        check('partition', sum(a[prefix+k] for k in ('repair','neutral','regress'))==a['flips'])
    d0, df = distance(first,parity), distance(old,parity)
    h, lb = ham(first,old), lower(vi-vf)
    check('bound', a['flips']-a['same'] >= h >= max(lb,abs(d0-df)))
    check('bound', d0>=lower(vi) and df>=lower(vf) and (df==0)==(vf==0))
    gap = lower(len(failures(naive,parity))-vf)
    check('baseline_bound', ham(naive,old)>=gap)
    a.update(dict(naive_lb=gap,initial=vi,violations=vf,lb=lb,hamming=h,d0=d0,df=df,
                  released=int(vf==0),naive_h=ham(naive,old),
                  short=int(a['flips']<d0),zero_bad=int(a['flips']==0 and vf>0),
                  stall15_bad=int(a['stall15'] and vf>0)))
    stats.update(a)
    return final,touched


def discrete_data(seeds):
    data = sealed(DATA/'scans.txt.bz2','cb246e0b65d387f097fbb42de3e9bd650074efa3ca1f9c925c5667ebcfffb4a2')
    lines = bz2.decompress(data).decode('ascii').splitlines()
    check('cases', len(lines)==2560)
    totals = [Counter(),Counter()]
    paired = Counter()
    for i,s in enumerate(seeds):
        counters = [Counter(),Counter()]
        n = 0
        for line in lines[512*i:512*i+512]:
            key,*parts = line.split()
            parity,naive = list(map(int,key[:4])),list(map(int,key[4:]))
            check('cases', len(parts)==96 and len(naive)==16 and max(naive)<8 and max(parity)<2)
            v = len(failures(naive,parity))
            n += v
            paired['naive_distance'] += distance(naive,parity)
            u,_ = audit_case(parts[:48],naive,parity,False,counters[0])
            f,hard = audit_case(parts[48:],naive,parity,True,counters[1])
            paired['bad_u_only'] += len(u-f)
            paired['bad_f_only'] += len(f-u)
            paired['hard_full_solved_u_bad'] += len((u-f)&hard)
            paired['both_bad'] += len(f&u)
        check('w19', n==s['n1']['arms'][0]['violations'])
        for j,c in enumerate(counters):
            ref = s['n1']['arms'][1+2*j]
            for name in ('flips','resets','latch_flips','violations','released'):
                check('w19', c[name]==ref[name])
            totals[j].update(c)
    for name,c in zip(('U','Full','paired'),[*totals,paired]):
        print(name,dict(sorted(c.items())))


# Ascending polynomial coefficients. Equality checks are coefficientwise.
def mul(a,b):
    c = [Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def diff(a):
    return [k*x for k,x in enumerate(a) if k]


def at(a,t):
    return sum(x*t**k for k,x in enumerate(a))


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def scale(c,a):
    return [c*x for x in a]


def add(a,b):
    return [x+y for x,y in zip(a,b,strict=True)]


def gram(a,b):
    return dot(a,a)*dot(b,b)-dot(a,b)**2


def curvature_sq(v,a):
    return Q(gram(v,a), dot(v,v)**3)


def symbolic_identities():
    # Power sums from 0 to N-1, derived by telescoping (k+1)^m-k^m.
    # Verify the Euler identity coefficientwise for arbitrary positive N.
    from math import comb
    sums = []
    for m in range(1,6):
        a = [Q(0)]*m+[Q(1)]
        for i,row in enumerate(sums):
            for j,value in enumerate(row):
                a[j] -= comb(m,i)*value
        sums.append(scale(Q(1,m),a))
    check('Euler_poly', scale(30,add(add([0,0]+sums[2],scale(-2,[0]+sums[3])),sums[4]))
          ==[0,-1,0,0,0,1])

    # Formal words in B and its transpose C. Coefficients are polynomials in s.
    # M^T B - B^T M must reduce to B - C in every dimension.
    words = Counter()
    for word,degree in [('',0),('B',1)]:
        words[word.replace('B','C')+'B',degree] += 1
        words['C'+word,degree] -= 1
    check('skew_poly', dict((w,x) for w,x in words.items() if x)=={('B',0):1,('C',0):-1})

    # With X=x_s, Y=x_ss, abbreviate X.X, X.Y, Y.Y by a,b,c.
    # Monomial exponents of (a,b,c,rate,acceleration) in the Gram determinant.
    vv = {(1,0,0,2,0):1}
    va = {(1,0,0,1,1):1,(0,1,0,3,0):1}
    aa = {(1,0,0,0,2):1,(0,1,0,2,1):2,(0,0,1,4,0):1}
    gram_terms = Counter()
    for x,y,sign in ((vv,aa,1),(va,va,-1)):
        for u,m in x.items():
            for v,n in y.items():
                gram_terms[tuple(add(u,v))] += sign*m*n
    check('Frenet_poly', {k:v for k,v in gram_terms.items() if v}
          =={(1,0,1,6,0):1,(0,2,0,6,0):-1})


def clocks():
    s = [0,0,0,10,-15,6]
    rate = diff(s)
    acc = diff(rate)
    u = [0,1,-1]
    check('clock', rate==scale(30,mul(u,u)) and acc==scale(60,mul(u,[1,-2])))
    check('clock', [at(s,t) for t in (0,1)]==[0,1] and
          all(at(p,t)==0 for p in (rate,acc) for t in (0,1)))
    check('clock', add(u,mul([Q(-1,2),1],[Q(-1,2),1]))==[Q(1,4),0,0])
    check('clock', at(rate,Q(1,2))==Q(15,8) and at(s,Q(1,2))==Q(1,2))
    # As a polynomial in u=t(1-t), (1-2t)^2=1-4u.
    check('clock', mul([1,-2],[1,-2])==add([1,0,0],scale(-4,u)))
    f = [Q(-1,6),1]
    check('clock', scale(14400,mul(mul(f,f),[Q(1,12),1]))==[Q(100,3),0,-3600,14400])
    check('clock', Q(1,6)<Q(1,4) and 1-4*Q(1,6)==Q(1,3))
    check('clock', sum(Q(x,k+1) for k,x in enumerate(mul(rate,rate)))==Q(10,7))
    d = [3,4]
    for n in (8,16):
        speeds = [at(rate,Q(k,n)) for k in range(n+1)]
        check('quadrature', sum(speeds)*Q(1,n)==1-Q(1,n**4))
        steps = [scale(at(s,Q(k+1,n))-at(s,Q(k,n)),d) for k in range(n)]
        check('line', speeds[0]!=speeds[1] and sum(x[0] for x in steps)==3)
        for x,y in zip(steps,steps[1:]):
            check('line', gram(x,y)==0 and dot(x,y)>0)
        for k in range(1,n):
            v = scale(speeds[k],d)
            a = scale(at(acc,Q(k,n)),d)
            check('line', curvature_sq(v,a)==0 and gram(v,scale(speeds[k+1]-speeds[k],d))==0)
            # Non-collinear curve under a positive change of speed.
            w,b = [1,2],[2,-1]
            check('Frenet', curvature_sq(w,b)==curvature_sq(scale(speeds[k],w),
                  add(scale(speeds[k]**2,b),scale(at(acc,Q(k,n)),w))))


def transpose(a):
    return [list(x) for x in zip(*a,strict=True)]


def mv(a,v):
    return [dot(r,v) for r in a]


def mm(a,b):
    return [mv(transpose(b),r) for r in a]


def combine(a,b,c=1):
    return [add(r,scale(c,s)) for r,s in zip(a,b,strict=True)]


def times(c,a):
    return [scale(c,r) for r in a]


def norm_sq(a):
    return sum(dot(r,r) for r in a)


def skew(a):
    return combine(a,transpose(a),-1)


def inverse(a):
    (p,q),(r,s) = a
    return times(Q(1,p*s-q*r),[[s,-q],[-r,p]])


def operators():
    eye = [[1,0],[0,1]]
    rotation = [[0,-1],[1,0]]
    # Unit square circulation via exact trapezoids for an affine map.
    loop = [[0,0],[1,0],[1,1],[0,1],[0,0]]
    for tmap in (rotation, combine(rotation,eye,-1)):
        integral = sum(Q(dot(mv(tmap,add(x,y)),add(y,scale(-1,x))),2)
                       for x,y in zip(loop,loop[1:]))
        check('curl_obstruction', integral==2 and skew(tmap)[1][0]==2)
    for a in (rotation, [[2,1],[1,1]], [[1,0],[0,0]], [[2,3],[0,1]]):
        b = combine(a,eye,-1)
        for s in (Q(0),Q(1,2),Q(3,4)):
            m = combine(eye,b,s)
            j = mm(b,inverse(m))
            check('congruence', mm(mm(transpose(m),skew(j)),m)==skew(a))
            check('congruence', (norm_sq(skew(j))==0)==(a==transpose(a)))
    # Two orthogonal radial and tangent projectors with rational unit axis.
    e = [Q(3,5),Q(4,5)]
    radial = [scale(x,e) for x in e]
    tangent = combine(eye,radial,-1)
    check('radial', mm(radial,radial)==radial and mm(tangent,radial)==[[0,0],[0,0]])
    for r,h in product((Q(1,7),Q(3)),repeat=2):
        a = combine(times(r,radial),times(h,tangent))
        check('radial', a==transpose(a) and a[0][0]>0 and a[0][0]*a[1][1]-a[0][1]**2==r*h)
    j = [[2,3],[-1,4]]
    omega = times(Q(1,2),skew(j))
    scaled = times(Q(15,8),j)
    check('ratio', norm_sq(skew(scaled))*norm_sq(j)==4*norm_sq(omega)*norm_sq(scaled))
    probes = list(product((-1,1),repeat=2))
    check('probe', sum(dot(mv(skew(j),z),mv(skew(j),z)) for z in probes)
          ==len(probes)*4*norm_sq(omega))
    check('probe', 2*8*Q(1,500)/16==Q(1,500))
    for z in probes:
        eps = Q(1,100)
        x = [1,7]
        fd = scale(1/(2*eps), add(mv(j,add(x,scale(eps,z))),scale(-1,mv(j,add(x,scale(-eps,z))))))
        check('probe', fd==mv(j,z))
    v = [1,3]
    transverse = mv(tangent,v)
    q = dot(transverse,transverse)
    g = Q(dot(transverse,mv(j,transverse)),q)
    check('guard', g>0 and dot(transverse,mv(omega,transverse))==0 and dot(e,transverse)==0)
    for dt,beta in product((Q(1,8),Q(1,16)), (Q(1,5),Q(99,100))):
        damp = (1-beta)*(1-1/(1+dt*g))
        result = add(v,scale(-beta-damp,transverse))
        check('guard', result==add(mv(radial,v),scale((1-beta)/(1+dt*g),transverse)))
        candidate = add(x,scale(dt,result))
        accepted = add(candidate,scale(dt/4,add(mv(radial,candidate),scale(-1,candidate))))
        check('Hone', mv(radial,accepted)==mv(radial,candidate) and
              mv(tangent,accepted)==scale(1-dt/4,mv(tangent,candidate)))
    # A fixed transverse filter can make even a symmetric Jacobian asymmetric.
    check('guard', norm_sq(skew(mm([[1,0],[0,Q(4,5)]],[[2,1],[1,1]])))==Q(2,25))


def panel(name, digest):
    return csv.DictReader(sealed(DATA/name,digest).decode('ascii').splitlines())


def empirical(seeds):
    ab = panel('discrete.csv','cb164a62e1921cfec66759825695508e65f28b243adbb36c5bc8f867475d2588')
    table = {(int(r['seed']),int(r['id'])):Counter({k:int(v) for k,v in r.items()
             if k not in ('seed','id')}) for r in ab}
    check('ablation', len(table)==20)
    for i,s in enumerate(seeds):
        hard, rand = table[i,0],table[i,1]
        check('ablation', hard['resets']==rand['resets'] and hard['released']==512
              and hard['violations']==0 and rand['violations']>0)
        check('ablation', s['n1']['arms'][1]['flips']<hard['flips']<s['n1']['arms'][3]['flips'])
    for j in range(4):
        totals = Counter()
        for i in range(5):
            totals.update(table[i,j])
        print('ablation',j,dict(sorted(totals.items())))
    flow = panel('flow.csv','5adc3bb4b3328905f4cb1adccd4e141b410807c27e10b5b7ee44389b3e85ffc0')
    obs = {}
    for row in flow:
        i,model,n,b = (int(row[k]) for k in ('seed','id','nfe','bits'))
        key = i,model,n,b
        check('panel', key not in obs and n in (8,16) and model in range(4)
              and b in (range(8) if model==3 else (0,7)))
        o = {k:Q(v) for k,v in row.items() if k!='weights'}
        obs[key] = o
        check('panel', o['zero']==0 and 0<o['ratio']<1 and o['arc']>0)
        for p in ('','teacher_'):
            check('ratio_data', abs(o[p+'omega']/o[p+'jac']-o[p+'ratio'])<Q(1,10**15))
        if (model,b) in ((0,0),(3,7)):
            net = seeds[i]['vanilla' if model==0 else 'laminar']
            ref = net['eval'][n//8-1]
            check('weights', row['weights']==net['final'])
            for k,r in [('mse','mse'),('turn','curvature'),('curl','curl_rms'),('excess','excess')]:
                check('w19', o[k]==ref[r])
    check('panel', len(obs)==140)
    for i in range(5):
        v,m,p,f = (obs[i,j,8,b] for j,b in ((0,0),(2,0),(3,0),(3,7)))
        check('endpoint', m['mse']>p['mse'] and p['mse']<f['mse']<v['mse'])
        check('turn', m['turn']>p['turn']>f['turn']>v['turn'] and f['arc']>v['arc'])
        check('curl', m['curl']>p['curl']>f['curl']>v['curl'])
        check('scale', f['ratio']<v['ratio'] and f['teacher_ratio']<v['teacher_ratio'])
        for k in ('teacher_omega','teacher_jac','teacher_ratio'):
            check('teacher', f[k]==p[k])
    def mean(j,b,k):
        return sum(obs[i,j,8,b][k] for i in range(5))/5
    for k in ('mse','turn','curl'):
        v,m,p,f = [mean(j,b,k) for j,b in ((0,0),(2,0),(3,0),(3,7))]
        print(k,'deltas',m-v,p-m,f-p,'reduction',1-f/v)
    check('scale', mean(3,7,'curl')*8/15<mean(0,0,'curl'))
    edge = sum(mean(3,7,k)-mean(0,0,k) for k in ('first','last'))
    check('edge', Q(800,1000)<edge/(7*(mean(3,7,'turn')-mean(0,0,'turn')))<Q(802,1000))


def main():
    sealed(W19/'dssc_stage2_neural.cpp','c30c7d6ec87c1698a6af22e4dcc205db03ef5c30686dd3ffcf2354ace4a3fbf0')
    science = read(W19/'run1.json','bc13eb1c1d1c53a39f287db863d442d44cca78a1469541d0a9f6bd43eabea82f')
    audit = read(W19/'stage2_audit_results.json','bb7be30ae617e52ad1452ba0a5c349de4e99a23892b2234495a2c2b8ad921094')
    gates = audit['kill_gates']
    check('gate', not gates['KG-N1-2']['pass'] and gates['KG-N1-2']['random_reduction_pass']
          and gates['KG-N2-2']['pass'] and audit['passed']==6)
    seeds = science['seeds']
    check('seeds', [s['seed'] for s in seeds]==list(range(5)))
    for i,name in enumerate(('naive','unhysteretic','shared_head','full_dense','random_reset','full_skip')):
        for k in ('violations','flips','latch_flips','resets','released'):
            check('w19', audit['n1'][name][k]['values']==[s['n1']['arms'][i][k] for s in seeds])
    discrete_theory()
    symbolic_identities()
    clocks()
    operators()
    empirical(seeds)
    discrete_data(seeds)
    print('checks',dict(sorted(counts.items())))
    print('PASS',sum(counts.values()),'exact integer/rational checks')


if __name__ == '__main__':
    main()
