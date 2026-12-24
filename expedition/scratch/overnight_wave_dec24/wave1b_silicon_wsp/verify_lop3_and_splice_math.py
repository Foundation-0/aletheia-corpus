"""Wave 1B. Python stdlib, CPU, exact integers and fractions. No model inference.
Optional --journals DIR reads the four original *.pairs.jsonl files from
https://huggingface.co/datasets/tarat122/inkling-selfspec-evals/tree/a6505b5cb6f27086c6ae9164f0705eed35621066/journals
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product, groupby
import json
from math import comb
from pathlib import Path


def check(ok, label):
    if not ok:
        raise ValueError(label)


def bit(word, j):
    return (word >> j) & 1


def lut(t, a, b, c):
    return bit(t, 4*a + 2*b + c)


def transform(v, mobius=False):
    x = list(v)
    s = 1
    while s < len(x):
        for i in range(len(x)):
            if i & s:
                a, b = x[i-s], x[i]
                if mobius:
                    x[i] = a ^ b
                else:
                    x[i-s], x[i] = a+b, a-b
        s *= 2
    return x


def char(m, x):
    return (-1)**((m & x).bit_count())


def packed(t, planes):
    # DNF with 32-bit masking. Separate oracle from scalar address indexing.
    out = 0
    for i in range(8):
        if bit(t, i):
            word = (1 << 32)-1
            for j, p in enumerate(planes):
                word &= p if bit(i, 2-j) else ~p
            out |= word
    return out


# Static opcode sample, NOT a checkpoint. 03-lop3-net/sass/*lop3_excerpt.txt
EXCERPT = bytes.fromhex(
    'f8e1aab6fb71e3cd232c3795efcd8e505dbb23bcc1b833514e7f3b8fe4647005'
    'e0758613450d1e34a1751d5f321b03b00ccd4d5fe5a88d13502caf27e0ccc380'
    '07f1c00e313287d3eb315552852ac0c04695bb2a812c5fb2acf3fc0f3d4c9eb0'
    'aaa7558ddcade0ccad89a8c48f8cc53005cee03703b0e001')


def cube():
    hist, classes = Counter(), {}
    aff = [sum((int(char(m, i) < 0) ^ d) << i for i in range(8))
           for m in range(8) for d in (0, 1)]
    for t in range(256):
        y = [bit(t, i) for i in range(8)]
        s = [1-2*b for b in y]
        w = transform(s)
        check(w == [sum(v*char(m, i) for i, v in enumerate(s)) for m in range(8)],
              'character convention')
        check(transform(w) == [8*v for v in s] and sum(a*a for a in w) == 64,
              'involution and Parseval')
        a = transform(y, True)
        check(transform(a, True) == y and a[7] == t.bit_count() % 2, 'ANF parity')
        degree = max((i.bit_count() for i, v in enumerate(a) if v), default=0)
        peaks = sorted(map(abs, w), reverse=True)
        dist = min((t ^ f).bit_count() for f in aff)
        check(2*dist == 8-peaks[0], 'affine covering')
        key = (degree, dist, peaks[0]-peaks[1], sum(v != 0 for v in w))
        classes[t] = key
        hist[key] += 1
        check(packed(t, (0xf0f0f0f0, 0xcccccccc, 0xaaaaaaaa)) == t*0x01010101,
              '32 lane address order')
        # Lift (x,z) -> (x,z XOR f(x)). Each truth-table one swaps a pair.
        perm = [i ^ bit(t, i >> 1) for i in range(16)]
        inv = sum(a > b for a, b in combinations(perm, 2))
        check(inv == t.bit_count(), 'four-wire sign')
    check(hist == {(0,0,8,1):2, (1,0,8,1):14, (2,2,0,4):112, (3,1,4,8):128},
          'census')
    check(len(EXCERPT) == 120, 'source excerpt')
    for a, b, c in product(range(2), repeat=3):
        check(lut(0x96,a,b,c)+2*lut(0xe8,a,b,c) == a+b+c, 'CSA')
        check(lut(0xca,a,b,c) == (b if a else c), 'mux')
    for x, y in product(range(128), repeat=2):
        gt = 0
        for j in range(7):
            gt = lut(0xb2, bit(x,j), bit(y,j), gt)
        check(gt == int(x > y), 'compare')
    # Two successive 3-input gates can compute abc then z XOR abc
    # with bypass wires. This is one transposition on four wires.
    odd = [i ^ lut(0x80,bit(i,3),bit(i,2),bit(i,1)) for i in range(16)]
    check(odd == list(range(14))+[15,14], 'unrestricted circuit')
    # Three ordered thresholds of ONE sensor have only four legal addresses.
    restricted = Counter(tuple(bit(t,i) for i in (0,4,6,7)) for t in range(256))
    check(len(restricted) == 16 and set(restricted.values()) == {16}, 'reachable quotient')
    # A chain of nested thermometer cuts has affinely independent rows over F2.
    check({tuple(bit(t,i) for i in (0,4,6,7)) for t in aff} == set(restricted),
          'unique affine completion on a chain')
    check(sum(all(1-2*bit(t,j)==char(m,j) for j in range(8))
              for t in aff for m in range(8))==8, 'positive characters')
    return dict(degree_distance_peakgap_support=sorted([*k,v] for k,v in hist.items()),
                excerpt_by_degree=[sum(classes[t][0] == d for t in EXCERPT) for d in range(4)],
                balanced=sum(t.bit_count()==4 for t in classes),
                spectra={hex(t):transform([1-2*bit(t,i) for i in range(8)])
                         for t in (0x96,0xe8,0xca,0xb2,0x80,0x50,0x5d,0xbb,0x23)})


def walk():
    gaps = {}
    for n in range(3,9):
        # Refresh a uniformly chosen triple. Compute the origin transition row
        # by listing all new triples, then diagonalize by XOR characters.
        row = [0]*(1 << n)
        for indices in combinations(range(n),3):
            for bits in product(range(2),repeat=3):
                row[sum(b<<i for i,b in zip(indices,bits))] += 1
        eig = [Q(v,sum(row)) for v in transform(row)]
        check(eig == [Q(comb(n-i.bit_count(),3),comb(n,3)) for i in range(1<<n)],
              'refresh eigenvalues')
        gaps[n] = 1-max(eig[1:])
        check(gaps[n] == Q(3,n), 'gap')
        # Adjacent transpositions generate S8. Spectators duplicate each swap.
        for i in range(7):
            p = [x ^ (i ^ (i+1)) if (x & 7) in (i,i+1) else x for x in range(1<<n)]
            check(sum(a>b for a,b in combinations(p,2)) == (1<<(n-3)), 'sign')
    return gaps


def clebsch():
    g = (1,2,4,8,15)
    adj = [{i^s for s in g} for i in range(16)]
    edges = [(a,b) for a,b in combinations(range(16),2) if b in adj[a]]
    eig = [sum(char(i,j) for j in g) for i in range(16)]
    check(Counter(eig) == {-3:5,1:10,5:1}, 'graph spectrum')
    price = lambda v: Q(sum(v[i]==v[j] for i,j in edges),256)
    ids = Counter()
    for a,d in edges:
        for b,c in edges:
            if not ({a,d} & {b,c}) and not ((adj[a]|adj[d]) & {b,c}):
                roots = {a,b,c,d}
                v = [1-2*int(len(row & roots)==2) for row in adj]
                w = transform(v)
                m = next(i for i,e in enumerate(w) if e)
                check(abs(w[m]) == 16 and eig[m] == -3 and price(v)==Q(1,32),
                      'matching parity')
                ids[m] += 4  # two orientations per edge
    check(sorted(ids.values()) == [96]*5, 'root counts')
    a,b = [price([char(i,m) for i in range(16)]) for m in (7,1)]
    check((3*a+b)/4 == Q(3,64), 'pooled price')
    # H8 signed characters -> pointwise products indexed by XOR.
    for i,j,k in product(range(8),repeat=3):
        check(char(i,k)*char(j,k)==char(i^j,k), 'diagonal tensor')
    return dict(ordered_roots_by_mask=dict(ids), pooled=(3*a+b)/4, best=a)


def lift():
    # Pair with the Horn sign pattern before and after the entrywise square.
    def pair(v):
        return [sum((-1 if (i-j)%5 in (1,4) else 1) *
                    sum(x*y for x,y in zip(a,b))**k
                    for i,a in enumerate(v) for j,b in enumerate(v)) for k in (1,2)]
    first = pair([(5,0),(-4,3),(2,-5),(2,5),(-4,-3)])
    second = pair([(i,) for i in (2,2,2,-1,-1)])
    check(first==[429,-347] and second==[-4,32], 'opposite polarities')
    total, adjacent, loss = 21108989361466,14072746703606,7036242657860
    check(2*total-3*adjacent == 3*loss-total == -261387886, 'lifted aggregate')
    return [first,second,3*loss-total]


def ptx(branches, depth, width, votes, classes=10):
    """Explicit inline lop3 count per emitted body, excluding C half-adders."""
    n, tree = votes, 0
    while n > 1:
        tree += 2*((n-1)//2)
        n //= 2
    acc = 0
    for i in range(1,branches):
        bits = ((i+1)*votes).bit_length()
        carry = 0
        for j in range(bits):
            terms = (j < (i*votes).bit_length()) + (j < votes.bit_length()) + carry
            if terms == 3:
                acc += 1 if j == bits-1 else 2
            carry = int(terms >= 2)
    size = (branches*votes).bit_length()
    return (branches*((depth-1)*width+classes*votes), branches*classes*tree,
            classes*acc, (classes-1)*(size-1), (classes-2)*size)


def a16():
    """Low-bit parity only. Cross-check two 8-nibble words vs coordinate XOR."""
    expand = [sum(bit(v,i)<<(4*i) for i in range(8)) for v in range(256)]
    census = Counter()
    for v in range(65536):
        lo,hi = expand[v & 255], expand[v>>8]
        folded = packed(0x28,(lo,hi,0x11111111))
        check(folded == ((lo ^ hi) & 0x11111111), "A16 mask before reduction")
        synd = sum(((folded & mask).bit_count()%2)<<j for j,mask in
                   enumerate((0x10101010,0x11001100,0x11110000)))
        synd |= ((hi.bit_count()%2)<<3) | ((folded.bit_count()%2)<<4)
        ref = 0
        for i in range(16):
            if bit(v,i):
                ref ^= 16+i
        check(synd == ref,'A16 coordinate check')
        census[synd] += 1
    check(len(census)==32 and set(census.values())=={2048},'A16 fibers')
    for i in range(16):
        check(packed(0x6a,(i,15,8)) == (i ^ 8),'unsigned recenter')
    return dict(syndromes=len(census),fiber=census[0])


def silicon():
    cost = [ptx(16,4,60,6),ptx(16,4,54,5)]
    check(list(map(sum,cost)) == [5510,4742], 'static emitter model')
    # No injective recovery of a sign after translation followed by a sign bit.
    x,y = [1]*8,[-1]*8
    bias = [2]*8
    encode = lambda z: [v>0 for v in transform(z)]
    check(encode(x)!=encode(y) and encode([a+b for a,b in zip(x,bias)]) ==
          encode([a+b for a,b in zip(y,bias)]), 'rotation alias')
    check(560+16 == Q(9,2)*128, 'rate')
    # Round trip a non-warp-aligned tail at either side of 1024 samples.
    for n in (1,31,32,33,1023,1024,1025,10000):
        words = [0]*(96*((n+1023)//1024))
        for s in range(n):
            for j in range(3):
                addr = 96*(s//1024)+32*j+(s//32)%32
                words[addr] |= bit(5*s+3,2-j) << (s%32)
        for w in range((n+31)//32):
            out = packed(0xe8,[words[(w//32*3+j)*32+w%32] for j in range(3)])
            for i in range(32):
                s = w*32+i
                check(bit(out,i)==int(s<n and ((5*s+3)&7).bit_count()>=2),'tail')
    check(86955-3472==83483<87214,'pack boundary')
    return dict(emitter_components=cost, pack_budget_us=Q(86955-3472,100),
                word_ops_per_requested_byte=[Q(a,4*(b+4)) for a,b in [(6493,778),(5732,665)]])


def splice():
    # Two engines, two stages. Exact min-plus DP vs listing all schedules.
    lat = ((1,4),(4,1))
    switch = 1
    costs = [min(lat[0][i]+switch*(i!=j) for i in range(2))+lat[1][j] for j in range(2)]
    check(min(costs)==min(lat[0][i]+lat[1][j]+switch*(i!=j)
                          for i,j in product(range(2),repeat=2))==3,'route')
    # H has characteristic polynomial t^2 - 4t + 3. Faddeev-LeVerrier, 2x2.
    h = ((2,1),(1,2))
    tr = sum(h[i][i] for i in range(2))
    tr2 = sum(h[i][j]*h[j][i] for i,j in product(range(2),repeat=2))
    det = Q(tr*tr-tr2,2)
    schur = h[0][0]-Q(h[0][1]**2,h[1][1])
    check(det==3 and schur==det/h[1][1]==Q(3,2), 'Schur residual')
    def energy(x,y):
        return h[0][0]*x*x+2*h[0][1]*x*y+h[1][1]*y*y
    for i in range(-8,9):
        y = Q(i,4)
        check(energy(1,y)==schur+2*(y+Q(1,2))**2, 'completion')
    check(energy(1,1)==6 and energy(1,-1)==2, 'same Euclidean cosine')
    # Exactly representable in BF16 and FP16. The norm and cosine are rational.
    u,v = (1,Q(1,256)), (1,-Q(1,256))
    dot = lambda a,b: sum(x*y for x,y in zip(a,b))
    cos = dot(u,v)/dot(u,u)
    check(dot(u,u)==dot(v,v) and cos>Q(999,1000) and u[1]>0>v[1], 'parity null')
    # Nonzero parallel edits acting on a dormant channel are harmless here.
    check(dot((0,1),(1,0))==0, 'null direction')
    return dict(dp=min(costs), determinant=det, schur=schur, cosine=cos, flip_margin=u[1])


def prefix():
    # Target alternates bits. Generate each verify row on its actual causal prefix.
    cases = 0
    for k in range(16):
        for mask in range(1<<k):
            p = [bit(mask,j) for j in range(k)]
            rows = [1-x for x in [0]+p]
            a = next((j for j in range(k) if p[j]!=rows[j]),k)
            emitted = p[:a]+[rows[a]]
            check(emitted==[1-j%2 for j in range(a+1)], 'greedy induction')
            check(([0]+p)[:k+1-(k-a)]==[0]+emitted[:-1], 'verifier cursor')
            if k:
                consumed = [0]+p[:-1]
                trim = max(k-1-a,0)
                pending = [rows[a]] if a<k else [p[-1],rows[a]]
                check(consumed[:k-trim]+pending==[0]+emitted, 'draft cursor')
            cases += 1
    check(cases==65535,'prefix cases')
    # A two-edge alphabet on ONE quotient vertex. L=2 admits --+.
    # Potential constraints are checked on every edge, including resets.
    lift = [(i,i+1,-1) for i in (0,1)] + [(i,0,2) for i in range(3)]
    check(all(-v <= -u+w for u,v,w in lift),'potential')
    bad = [(u,v,w if w<0 else 1) for u,v,w in lift]
    def losing(n):
        return any(sum(e[2] for e in path)<0 and
                   all(x[1]==y[0] for x,y in zip(path,path[1:]+path[:1]))
                   for path in product(bad,repeat=n))
    check([losing(i) for i in (1,2,3)] == [False,False,True], 'tight lifted cycle')
    # Illustrative cost law. Every round may still reject all drafts.
    rates = [sum(Q(3,4)**j for j in range(k+1))/(1+Q(k,4)) for k in range(16)]
    check(rates.index(max(rates))==3 and rates[3]==Q(25,16), 'renewal optimum')
    check(Q(1)-Q(5,4)<0 and Q(7,4)-Q(5,4)>0,'mean vs path')
    return dict(cases=cases, shortest_negative=3, illustrative_rate=max(rates),
                bridge_params=12*2*2*2048*64, recovery=Q(42-11,46-11))


# Exact totals of the serialized decimals, not exact physical clock readings.
DATA = {
'sealed_test300': ('bd94f886e7a92d194f3e62f2ad6c2de6a05bd19ff0ae8474fa3b1d2bb3391c0c',
 (300,249,249,35,8,8,291,84529,178488,33601,477275,70248,126402,688206,27073,349,262968,
 Q(17332875328604983213,500000000000000),Q(7206930747201198397,400000000000000))),
'fresh_batch1': ('9b956836ca4d169c8cceadfbb250b3f01b624af226c2f951c5836a028ec8c6db',
 (42,34,34,6,1,1,42,9844,22090,3721,53531,9018,15158,78533,2972,65,31911,
 Q(5680852825847886451,1000000000000000),Q(717596427251295609,250000000000000))),
'fresh_batch2': ('a3970c1087316035b150f6fe27156ffe31b1803eb306c2130d9476e721e361d4',
 (33,29,30,11,1,0,33,6581,14505,2493,35796,5139,10812,53189,2060,41,21078,
 Q(754216359725800081,200000000000000),Q(81112025421639987,40000000000000))),
'chat': ('b29c8a874204b20daae328a8d13d755886b47b19669c8cd71f8b48cb4e36b0d1',
 (30,27,27,0,1,1,23,12036,20401,3692,52618,7614,15926,80580,3850,37,32430,
 Q(5160898830933000189,1000000000000000),Q(838360536877751767,250000000000000)))
}


def replay(path, digest):
    raw = path.read_bytes()
    check(sha256(raw).hexdigest()==digest, 'journal digest')
    rows, seen, drought = [], set(), 0
    arm = 'specp1:12:3:look2x15'
    for line in raw.splitlines():
        r = json.loads(line,parse_float=Q)
        check(r['id'] not in seen, 'duplicate item')
        seen.add(r['id'])
        s,a = r['serial'],r['spec'][arm]
        st = a['spec']
        l,h,w = st['lookup'],st['accept_hist'],st['width_hist']
        n = st['rounds']
        check(n==sum(w)==sum(h)==len(st['accepted']), 'histogram counts')
        check(Counter(st['accepted'])==Counter(dict(enumerate(h))), 'accept bins')
        for accepted, run in groupby(st['accepted']):
            if accepted==0:
                drought = max(drought,len(list(run)))
        acc = sum(j*v for j,v in enumerate(h))
        check(sum(j*v for j,v in enumerate(w))==st['verify_tokens']
              ==n+l['proposed']+st['draft_steps'], 'verify widths')
        check(l['rounds']+l['draft_rounds']+l['plain_rounds']==n,'proposer partition')
        sc,ac = s['correct'],a['correct']
        rows.append((1,sc,ac,r['identity'][arm]['identical'],ac and not sc,sc and not ac,
                     a['total_sec']<s['total_sec'],n,acc,l['rounds'],l['proposed'],
                     l['accepted'],st['draft_steps'],st['verify_tokens'],h[0],
                     1+n+acc-a['total_tokens'],a['total_tokens'],s['total_sec'],a['total_sec']))
    return tuple(map(sum,zip(*rows))), drought


def journals(directory):
    result = {}
    for name,(digest,totals) in DATA.items():
        longest = dict(sealed_test300=15,fresh_batch1=9,fresh_batch2=10,chat=9)[name]
        if directory:
            check(replay(directory/(name+'.pairs.jsonl'),digest)==(totals,longest), name)
        n,s,a,same,g,l,f,r,ac,lr,lp,la,dp,v,z,e,t,ts,ta = totals
        check(a-s==g-l and g+l<=n-same and r+dp+lp==v and t+e==n+r+ac,
              'paired and stop accounting')
        result[name] = dict(stock=s,router=a,identical=same,ratio=ts/ta,longest_zero=longest,
                            lookup_accept=Q(la,lp),p1_accept=Q(ac-la,dp),zero=Q(z,r))
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--journals',type=Path)
    args = parser.parse_args()
    report = dict(cube=cube(),walk=walk(),clebsch=clebsch(),lift=lift(),silicon=silicon(),a16=a16(),
                  splice=splice(),prefix=prefix(),journals=journals(args.journals),
                  data_mode='pinned-files' if args.journals else 'embedded-totals')
    print(json.dumps(report,default=str,sort_keys=True,allow_nan=False,separators=(',',':')))
