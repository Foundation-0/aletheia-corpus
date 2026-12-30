"""Independent integer and rational audit of the registered memory trials.

The reverse transfer, stream recurrence and quotient construction here use
no decoder or simulator code. For an all-shot byte replay, use run.py --replay.
"""
import csv
import hashlib
import json
import re
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import chain
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / 'results'
OUT = RESULTS / 'bench'
FIXED = 'b6d796950073b1554dbf25aa9dc8b3f84080f4122eb27f11462c7b5b2ac1a55a'
MASK = (1 << 64)-1


def check(ok, reason):
    if not ok:
        raise ValueError('memory audit '+reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def twister(start):
    state = [start]
    for j in range(1,312):
        prev = state[-1]
        state.append((6364136223846793005*(prev ^ (prev>>62))+j)&MASK)
    i = 0
    while True:
        v = (state[i]&~2147483647) | (state[(i+1)%312]&2147483647)
        state[i] = state[(i+156)%312] ^ (v>>1) ^ ((v&1)*0xb5026f5aa96619e9)
        v = state[i]
        i = (i+1)%312
        v ^= (v>>29)&0x5555555555555555
        v ^= (v<<17)&0x71d67fffeda60000
        v ^= (v<<37)&0xfff7eee000000000
        yield v^(v>>43)


def sites(c, ticks):
    n = c['n']
    wires = n + len(c['hx']) + len(c['hz'])
    edges = [(i,0,1) for i in range(n,wires)] + [(i,0,3) for i in range(n)]
    yield from edges
    for layer in ticks:
        for a,b in sorted(layer):
            yield a,b,15
        for i in sorted(set(range(wires))-set(chain.from_iterable(layer))):
            yield i,0,3
    yield from edges


def quotient(n, rows):
    basis = [sum(1<<i for i in row) for row in rows]
    units = [1<<i for i in range(n)]
    while basis:
        pivot = max(basis)
        if not pivot:
            break
        basis.remove(pivot)
        mask = 1 << (pivot.bit_length()-1)
        units = [v^pivot if v&mask else v for v in units]
        basis = [v^pivot if v&mask else v for v in basis]
    return units


def series(r):
    # 1 <= r <= 2, hence 0 <= x <= 1/3. Bound the positive tail
    # of twice atanh x by a geometric series beginning at x^25.
    x = (r-1)/(r+1)
    lower = 2*sum(x**i/i for i in range(1,25,2))
    return lower, lower + 2*x**25/(25*(1-x*x))


@lru_cache(None)
def weight(signature,u):
    bias = prod((1-Q(2*h*u,m*1000))**repeat for (h,m),repeat in signature)
    odds = (1+bias)/(1-bias)
    exponent = 0
    while odds>=2:
        odds /= 2
        exponent += 1
    check(1<=odds<2,'log domain')
    bounds = [int(Q(1,2)+64*(a+exponent*b)) for a,b in zip(series(odds),series(Q(2)))]
    check(bounds[0]==bounds[1],'unresolved rounding')
    return bounds[0]


def words(x,n):
    return [x>>(64*i)&MASK for i in range(n)]


class Sector:
    def __init__(self,c,locations,z):
        n = c['n']
        xrows,zrows = c['hx'],c['hz']
        same,opposite = (zrows,xrows) if z else (xrows,zrows)
        self.h = h = len(opposite)
        begin = n if z else n+len(xrows)
        # Low 2h bits encode two adjacent detector slices. Propagate
        # observables backwards from the readout and perfect boundary.
        v = [0]*(n+len(xrows)+len(zrows))
        for i,a in enumerate(quotient(n,same)):
            v[i] = a<<(2*h)
        for i,row in enumerate(opposite):
            v[begin+i] = (1<<i)|(1<<(i+h))
            for q in row:
                v[q] ^= 1<<(i+h)
        self.noise = []
        for a,b,m in reversed(locations):
            if m==15:
                effect = [0,v[a],v[b],v[a]^v[b]]
                channel = [effect[((j>>z)&1)+2*((j>>(z+2))&1)] for j in range(16)]
                if z:
                    v[b] ^= v[a]
                else:
                    v[a] ^= v[b]
            elif m==3:
                channel = [v[a] if (j>>z)&1 else 0 for j in range(4)]
            else:
                channel = [0,v[a] if begin<=a<begin+h else 0]
            self.noise.append(channel)
        self.noise.reverse()
        self.single = []
        for alternatives in self.noise:
            for value,mult in Counter(alternatives[1:]).items():
                if not value:
                    continue
                check(value & ((1<<(2*h))-1),'invisible logical')
                self.single.append((value,(mult,len(alternatives)-1)))

    def shift(self,v,t):
        local = self.h*2
        return ((v>>local)<<self.width) | ((v&((1<<local)-1))<<(self.h*t))

    def prepare(self,r):
        self.width = self.h*(r+1)
        self.mask = (1<<self.width)-1
        self.blocks = 6 if r<=3 else 24
        merged = {}
        counts = {}
        for t in range(r):
            for v,kind in self.single:
                event = self.shift(v,t)
                det = event & self.mask
                if det not in merged:
                    merged[det] = event
                    counts[det] = Counter()
                check(merged[det]==event,'ambiguous data')
                counts[det][kind] += 1
        self.cols = list(merged.values())
        self.prior = {u:[weight(tuple(sorted(c.items())),u) for c in counts.values()] for u in (1,2,3,5)}
        self.graph = [[] for _ in range(self.width)]
        for i,w in enumerate(merged):
            while w:
                a = w & -w
                self.graph[a.bit_length()-1].append(i)
                w ^= a

    def decode(self,target,u):
        if not target:
            return 0,0
        beliefs = self.prior[u].copy()
        out = [[0]*len(row) for row in self.graph]
        for _ in range(12):
            for j,row in enumerate(self.graph):
                ext = [beliefs[i]-v for i,v in zip(row,out[j])]
                parity = ((target>>j)^sum(v<0 for v in ext))&1
                lo,second = sorted(map(abs,ext))[:2]
                a,b = min(2047,3*lo//4),min(2047,3*second//4)
                update = []
                for i,v in zip(row,ext):
                    mag = b if abs(v)==lo else a
                    val = -mag if parity^(v<0) else mag
                    beliefs[i] = val+v
                    update.append(val)
                out[j] = update
            residual = target
            for w,v in zip(self.cols,beliefs):
                if v<0:
                    residual ^= w
            if not residual & self.mask:
                return residual>>self.width,0
        # Low-bit pivots, in contrast to the high-bit streaming solver.
        pivots = {}
        for i in sorted(range(len(beliefs)),key=lambda i:abs(beliefs[i])):
            v = self.cols[i]
            while v&self.mask:
                p = v&-v
                if p not in pivots:
                    pivots[p] = v
                    break
                v ^= pivots[p]
        while residual & self.mask:
            residual ^= pivots[residual & -residual]
        return residual>>self.width,1

    def audit(self,events,u,receipt):
        word = 0
        for j,b in events:
            t,i = divmod(j,len(self.noise))
            word ^= self.shift(self.noise[i][b],t)
        d,a = word&self.mask,word>>self.width
        result,fallback = self.decode(d,u)
        expected = dict(det=words(d,self.blocks),data=words(a,3),correction=words(result,3),
                        osd=fallback,failure=int(a!=result))
        check(receipt==expected,'trajectory, decision or failure')


def check_examples(decoders,loc,trial):
    u,n = trial['u'],trial['shots']
    stream = twister(trial['seed'])

    def random(m):
        floor = (1<<64)%m
        v = next(stream)
        while v<floor:
            v = next(stream)
        return v%m

    audit = trial['audit']
    indices = [item['shot'] for item in audit]
    check(indices[:2]==[0,1] and indices==sorted(set(indices)) and
          len(indices)<=6 and indices[-1]<n,'diagnostic sample')
    for item in audit:
        faults = item['faults']
        if item['shot']<2:
            check(faults==[[j,1 if m==1 else 1+random(m)] for j,(_,_,m) in enumerate(loc)
                           if random(1000)<u],'sample stream')
        check([j for j,b in faults]==sorted(set(j for j,b in faults)) and
              all(0<=j<len(loc) and 1<=b<=loc[j][2] for j,b in faults),'faults')
        check(len(item['sectors'])==2,'sector count')
        for decoder,receipt in zip(decoders,item['sectors']):
            decoder.audit(faults,u,receipt)
    for z in range(2):
        for name,total in [('failure',trial['xz'[z]]),('osd',trial['osd'][z])]:
            found = sum(item['sectors'][z][name] for item in audit)
            check((found>0)==(total>0) and found<=total,'audit coverage')
    return len(audit)


def verify_cell(c,ticks,r,u,decoders,loc,trial):
    seed = (((1000*c['n']+c['k'])*100+len(ticks))*100+r)*10+u
    n = trial['shots']
    check(n==131072 and trial['seed']==seed,'seed or count')
    x,z,b,f = [trial[k] for k in ('x','z','both','fail')]
    check(len(trial['osd'])==2 and all(type(v) is int and 0<=v<=n
              for v in [x,z,b,f,*trial['osd']]),'counts')
    check(0<=b<=min(x,z) and f==x+z-b,'union')
    hist = Counter(m for a,d,m in loc)
    check(trial['sites']==[hist[i] for i in (1,3,15)],'location totals')
    check(len(trial['hits'])==3 and all(type(v) is int and 0<=v<=n*m
          for v,m in zip(trial['hits'],trial['sites'])),'channel totals')
    priors = [d.prior[u] for d in decoders]
    check(trial['columns']==list(map(len,priors)),'merged columns')
    check(digest(json.dumps(priors,separators=(',',':')).encode())==trial['prior_sha256'],
          'prior rounding')
    return check_examples(decoders,loc,trial)


def input_hash(c,ticks):
    x,z = c['hx'],c['hz']
    a = [c['n'],len(x),len(z),len(ticks)]
    for v in x+z:
        a += [len(v)] + v
    for layer in ticks:
        a += [len(layer)] + list(chain.from_iterable(sorted(layer)))
    return digest((' '.join(str(v) for v in a)+'\n').encode())


def verify_trials(slugs):
    check(FIXED==digest((ROOT/'bench/protocol.md').read_bytes()) and
          (OUT/'protocol.sha256').read_text()==FIXED+'  bench/protocol.md\n','commitment')
    source = digest((ROOT/'bench/memory.cpp').read_bytes())
    records = {}
    examples = 0
    for slug in slugs:
        c = json.loads((RESULTS/f'codes/{slug}.json').read_bytes())
        ticks = json.loads((RESULTS/f'schedules/{slug}.json').read_bytes())['ticks']
        loc = list(sites(c,ticks))
        decoders = [Sector(c,loc,z) for z in (0,1)]
        binding = input_hash(c,ticks)
        cycles = sorted(set(int(p.stem.split('_')[-2]) for p in OUT.glob(slug+'_*.json')))
        for r in cycles:
            for dec in decoders:
                dec.prepare(r)
            for u in (1,2,3,5):
                path = OUT/f'{slug}_{r}_{u}.json'
                o = json.loads(path.read_bytes())
                check((o['code'],o['cycles'],o['u'])==(slug,r,u),'cell indices')
                check(o['protocol_sha256']==FIXED and o['source_sha256']==source and
                      o['input_sha256']==binding,'input binding')
                examples += verify_cell(c,ticks,r,u,decoders,loc*r,o)
                records[slug,r,u] = (c,ticks,o)
    return records,examples


def verify_intervals(row,n,k,x):
    # Bracket score roots to half a unit in the final printed digit.
    p,a,b,g,l,r = [Q(row[key]) for key in
                   ('block','block_lo','block_hi','equiv','equiv_lo','equiv_hi')]
    z2 = Q('1.959963984540054')**2
    scale = 10**22
    eps = Q(1,2*scale)
    freq = Q(x,n)
    check(all((v*scale).denominator==1 for v in (p,a,b,g,l,r)),'rate grid')
    check(0<=a<=p<=b<=1 and 0<=l<=g<=r<=1 and abs(p-freq)<=eps,'interval order')

    def score(v):
        return n*(v-freq)**2-z2*v*(1-v)

    check(score(a-eps)>=0>=score(a+eps) and score(b-eps)<=0<=score(b+eps),'Wilson roots')
    check(1-(1-g+eps)**k<=freq<=1-(1-g-eps)**k,'normalized rate')
    check(score(1-(1-l+eps)**k)>=0>=score(1-(1-l-eps)**k) and
          score(1-(1-r+eps)**k)<=0<=score(1-(1-r-eps)**k),'normalized roots')


def verify_csv(records):
    seen = set()
    with (OUT/'memory.csv').open(newline='') as f:
        for row in csv.DictReader(f):
            key = row['code'],int(row['cycles']),int(row['p'][-1])
            c,ticks,o = records[key]
            check(key not in seen and row['p']=='0.00'+str(o['u']),'CSV count')
            seen.add(key)
            expected = dict(n=c['n'],k=c['k'],d=c['d'],depth=len(ticks),
                            ancillas=len(c['hx'])+len(c['hz']),cnots=sum(map(len,ticks)),
                            osd_x=o['osd'][0],osd_z=o['osd'][1])
            expected.update({k:o[k] for k in ('shots','seed','x','z','both','fail')})
            check(all(row[k]==str(v) for k,v in expected.items()),'CSV observations')
            verify_intervals(row,o['shots'],c['k'],o['fail'])
    check(set(records)==seen,'CSV inventory')


# Circuit inventory frozen for the final report.
CODES = ('144-12-12','144-12-12-r','132-2-14','144-18-10','154-6-11','180-4-14','180-12-12','126-12-10','180-12-12-b')


def unpack(field):
    length = 0
    parts = []
    for token in re.split(r'(\{[1-9][0-9]{0,4}\})',field):
        if token.startswith('{'):
            digits = int(token[1:-1])
            length += digits
            check(6<=digits and length<=32768,'zero run')
            parts.append('0'*digits)
        else:
            check(re.fullmatch('[0-9a-f]*',token) is not None,'bitmap encoding')
            length += len(token)
            parts.append(token)
    check(length==32768,'bitmap length')
    return int.from_bytes(bytes.fromhex(''.join(parts)),'little')


def verify_bitmaps(records):
    seen = set()
    union = {}
    with (OUT/'outcomes.csv').open(newline='') as f:
        reader = csv.reader(f)
        check(next(reader)==['cell','fail_x','fail_z','osd_x','osd_z'],'outcome labels')
        for cell,xf,zf,xo,zo in reader:
            slug,r,u = cell.removesuffix('.json').split('_')
            key = slug,int(r),int(u)
            check(key not in seen,'duplicate outcome')
            seen.add(key)
            trial = records[key][2]
            x,z,a,b = masks = tuple(map(unpack,(xf,zf,xo,zo)))
            check([v.bit_count() for v in masks]==[trial['x'],trial['z'],*trial['osd']],
                  'failure and fallback populations')
            check((x&z).bit_count()==trial['both'] and (x|z).bit_count()==trial['fail'],
                  'joint outcome')
            union[key] = x|z
            index = {0,1}|{(m&-m).bit_length()-1 for m in masks if m}
            check(sorted(index)==[sample['shot'] for sample in trial['audit']],'first diagnostics')
            for sample in trial['audit']:
                for j,sector in enumerate(sample['sectors']):
                    check(masks[j]>>sample['shot']&1==sector['failure'] and
                          masks[j+2]>>sample['shot']&1==sector['osd'],'per-shot outcomes')
    check(seen==set(records),'bitmap inventory')
    for name,first,second in [('paired.csv','144-12-12','144-12-12-r'),
                              ('paired180.csv','180-12-12','180-12-12-b')]:
        verify_pair(records,union,name,first,second)


def verify_pair(records,union,name,first,second):
    with (OUT/name).open(newline='') as f:
        expected = []
        for r in (1,3,12):
            for u in (1,2,3,5):
                i,j = (first,r,u),(second,r,u)
                check(records[i][2]['seed']==records[j][2]['seed'],'pairing')
                x,y = union[i],union[j]
                expected.append([r,u,131072-(x|y).bit_count(),(x&~y).bit_count(),
                                 (y&~x).bit_count(),(x&y).bit_count()])
        rows = csv.reader(f)
        check(next(rows)==['cycles','p_milli','neither','first_only','second_only','both']
              and [list(map(int,row)) for row in rows]==expected,'paired outcomes')


def verify_bench():
    names = []
    for slug in CODES:
        c = json.loads((RESULTS/f'codes/{slug}.json').read_bytes())
        names.extend(f'{slug}_{r}_{u}.json' for r in (1,3,c['d']) for u in (1,2,3,5))
    check(sorted(names)==sorted(p.name for p in OUT.glob('*.json')),'receipt inventory')
    for manifest,files in [('replay.sha256',sorted(names+['outcomes.csv'])),
                           ('presentation.sha256',['memory.csv','memory.svg','head_to_head.svg','paired.csv','paired180.csv'])]:
        check((OUT/manifest).read_text()==''.join(digest((OUT/name).read_bytes())+'  '+name+'\n'
                                                for name in files),'checksum '+manifest)
    records,examples = verify_trials(CODES)
    verify_csv(records)
    verify_bitmaps(records)
    return len(records),sum(o['shots'] for c,t,o in records.values()),examples


if __name__ == '__main__':
    cells,shots,count = verify_bench()
    print(f'memory verified {cells} cells {shots} shots {count} independent diagnostic replays')
