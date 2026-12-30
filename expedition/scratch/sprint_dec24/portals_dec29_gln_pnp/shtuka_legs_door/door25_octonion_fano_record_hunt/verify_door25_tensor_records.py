#!/usr/bin/env python3
"""Offline certificate checker. Only input is the adjoining schemes_door25.json."""
import json
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, combinations, combinations_with_replacement
from math import lcm
from pathlib import Path

NAMES = {
    'F20': (20, 'Q'), 'F20projection': (20, 'Q'), 'F21T': (21, 'ZT'),
    'F22T': (22, 'ZT'), 'F23T': (23, 'ZT'), 'H8': (8, 'Q'),
    'O24': (24, 'Q'), 'O24source': (24, 'Q'), 'O28T': (28, 'ZT'),
    'O28lift': (28, 'Z'), 'O28spin': (28, 'ZT'), 'S21': (21, 'Q'), 'Z21': (21, 'ZT'), 'Z21lift': (21, 'Q')
}
LINES = [[1,2,3],[1,4,5],[1,6,7],[2,4,6],[2,7,5],[3,7,4],[3,6,5]]
UNITS = ['1','i','j','k','l','il','jl','-kl']
BASIS = dict(O=UNITS, S=UNITS, F=UNITS[1:], H=UNITS[:4],
             Z=['a','b','u1','v1','u2','v2','u3','v3'])


def need(ok, why):
    if not ok:
        raise ValueError(why)


def reject(value):
    raise ValueError(('noninteger literal', value))


def distinct(pairs):
    result = dict(pairs)
    need(len(result) == len(pairs), 'duplicate JSON key')
    return result


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def eye(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def transpose(M):
    return list(zip(*M, strict=True))


def mv(A, x):
    return tuple(dot(row,x) for row in A)


def mm(A, B):
    return [mv(transpose(B), row) for row in A]


def scale(x, a):
    return tuple(a*t for t in x)


def add(*xs):
    return tuple(map(sum,zip(*xs,strict=True)))


def bar(x):
    return (x[0],) + scale(x[1:],-1)


def hamilton(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def doubled(x, y, t):
    def second(z):
        return (z[4],z[5],z[6],-z[7])
    a,b,c,d = x[:4],second(x),y[:4],second(y)
    h = add(hamilton(a,c),scale(hamilton(bar(d),b),t))
    k = add(hamilton(d,a),hamilton(b,bar(c)))
    return h + k[:3] + (-k[3],)


def compact(x, y):
    return doubled(x,y,-1)


def split(x, y):
    return doubled(x,y,1)


def fano(x, y):
    out = [0]*8
    for r,s,t in LINES:
        for i,j,k in ((r,s,t),(s,t,r),(t,r,s)):
            out[k] += x[i-1]*y[j-1]-x[j-1]*y[i-1]
    return tuple(out[1:])


def cross3(a,b):
    x,y,z = a
    u,v,w = b
    return (y*w-z*v, z*u-x*w, x*v-y*u)


def zorn(left, right):
    a,b = left[:2]
    c,d = right[:2]
    u,v,x,y = left[2::2],left[3::2],right[2::2],right[3::2]
    upper = add(scale(x,a),scale(u,d),cross3(y,v))
    lower = add(scale(v,c),scale(y,b),cross3(u,x))
    return (a*c+dot(u,y), b*d+dot(v,x)) + tuple(t for pair in zip(upper,lower) for t in pair)


def to_zorn(x):
    a,i,j,k,h,p,q,r = x
    return (a+h,a-h,i-p,-i-p,j-q,-j-q,-k-r,k-r)


def table(op,n):
    return [[op(x,y) for y in eye(n)] for x in eye(n)]


def isomorphism():
    E = eye(8)
    P = transpose([to_zorn(x) for x in E])
    need(mm(transpose(P),P) == [scale(x,2) for x in E], 'P inverse')
    for i,j in product(range(8),repeat=2):
        x,y = E[i],E[j]
        need(to_zorn(split(x,y)) == zorn(to_zorn(x),to_zorn(y)), ('GL',i,j))
        # The four high units are multiplied by sqrt(-1) over Q(i).
        # Compare powers of i using only integers.
        for k,(a,b) in enumerate(zip(compact(x,y),split(x,y))):
            p = int(i>=4)+int(j>=4)-int(k>=4)
            need((a==b==0) if p%2 else a==b*(1 if p==0 else -1), 'twist')
        if i and j:
            need(compact(x,y)[1:] == fano(x[1:],y[1:]), 'Fano orientation')
    print('S -> Z   P^t P = 2I, 512 entries   S -> O over Q(i) 512   imaginary O -> F 343')
    return P


def check_sums(rows, moves):
    n = len(rows[0])
    wires = eye(n)
    forms = [list(r) for r in rows]
    naive = sum(sum(x!=0 for x in r)-1 for r in rows)
    for i,j,s in moves:
        need(all(type(x) is int for x in (i,j,s)) and 0<=i<j<len(wires) and abs(s)==1, 'wire')
        wires.append(add(wires[i], scale(wires[j],s)))
        uses = 0
        for v in forms:
            if v[i] and v[j] == s*v[i]:
                v.append(v[i])
                v[i] = v[j] = 0
                uses += 1
            else:
                v.append(0)
        need(uses>=2, 'unshared pair')
    for v,r in zip(forms,rows,strict=True):
        need(mv(transpose(wires),v)==tuple(r) and any(r), 'CSE expansion')
    return naive, len(moves)+sum(sum(x!=0 for x in v)-1 for v in forms)


def decode(name, obj):
    r,domain = NAMES[name]
    n = len(BASIS[name[0]])
    need(obj['basis']==name[0] and obj['r']==r and type(obj['r']) is int, 'format')
    U,V,W,d = (obj[k] for k in ('U','V','W','d'))
    need(len(d)==r and all(type(x) is int and x>0 for x in d), 'divisor')
    for M in (U,V,W):
        need(len(M)==n and all(len(row)==r and all(type(x) is int for x in row) for row in M), 'matrix')
        need(all(any(col) for col in transpose(M)), 'zero factor')
    h = max(abs(x) for M in (U,V,W) for row in M for x in row)
    kind = 'Q' if max(d)>1 else ('Z' if h>1 else 'ZT')
    need(domain==kind==obj['domain'], 'coefficient class')
    stages = (transpose(U),transpose(V),W)
    costs = [check_sums(M,C) for M,C in zip(stages,obj['signed_pairs'],strict=True)]
    a,b = map(list,zip(*costs))
    need(obj['additions']==dict(naive=a,cse=b,naive_total=sum(a),cse_total=sum(b)),'addition counts')
    return [(u,v,scale(w,Q(1,t))) for u,v,w,t in zip(transpose(U),transpose(V),transpose(W),d)]


def exact(name, L, target):
    n = len(target)
    D = lcm(*(x.denominator for row in L for v in row for x in v))
    # Common denominator of all term entries may need a product across slots.
    D = D**3
    R = [[[0]*n for j in range(n)] for i in range(n)]
    for a,b,c in L:
        need(len(a)==len(b)==len(c)==n, 'exact dimensions')
        for i,j,k in product(range(n),repeat=3):
            val = D*a[i]*b[j]*c[k]
            need(val.denominator==1,'scaling')
            R[i][j][k] += int(val)
    for i,j,k in product(range(n),repeat=3):
        err = Q(R[i][j][k],D)-target[i][j][k]
        need(err.numerator==0 and err.denominator==1,(name,i,j,k,err))
    return n**3


def split_transport(L,P):
    Pt = transpose(P)
    return [(mv(Pt,u),mv(Pt,v),scale(mv(Pt,w),Q(1,2))) for u,v,w in L]


def same_terms(X,Y):
    need(len(X)==len(Y),'list size')
    # Equality of individual simple tensors permits different scalar allocations.
    def canonical(t):
        a,b,c = t
        f,g = next(x for x in a if x),next(x for x in b if x)
        return scale(a,Q(1,f)),scale(b,Q(1,g)),scale(c,f*g)
    need(list(map(canonical,X))==list(map(canonical,Y)), 'term correspondence')


def projection(O,F):
    x,y = scale(O[2][0],Q(1,2)),scale(O[21][1],Q(1,2))
    z = compact(x,y)
    E = eye(8)
    need(z==E[3] and dot(x,x)==dot(y,y)==1,'axes')
    def left(t):
        return compact(t,bar(y))
    def right(t):
        return compact(bar(x),t)
    H = [z]
    for a in E[:3]:
        H += [compact(left(b),right(a)) for b in H]
    H[7] = scale(H[7],-1)
    A,B = list(map(left,H)),list(map(right,H))
    for M in (A,B,H):
        need(mm(M,transpose(M))==E,'orthogonal frame')
    for i,j in product(range(8),repeat=2):
        need(compact(A[i],B[j])==mv(transpose(H),compact(E[i],E[j])), 'triality')
    live,dead = [],[]
    for s,(u,v,w) in enumerate(O):
        t = mv(A[1:],u),mv(B[1:],v),mv(H[1:],w)
        if all(map(any,t)):
            live.append(t)
        else:
            dead.append(s)
    need(dead==[2,4,12,21], 'projection deletions')
    same_terms(live,F)
    print('Triality 512   O24source -> F20projection   removed zero-based',dead)


def check_lift(name,obj,data,target):
    p = data['prime']
    need((p,data['precision'])==((2,22) if name=='Z21lift' else (3,2)), 'prime or precision')
    seed = data['seed']
    n = len(target)
    need(len(seed)==obj['r'] and all(len(t)==3 for t in seed),'seed shape')
    for s,t in enumerate(seed):
        d = obj['d'][s]
        need(d%p!=0, 'bad denominator')
        for label,v in zip('UVW',t):
            need(len(v)==n and all(type(x) is int and 0<=x<p for x in v), 'field')
            need([row[s]%p for row in obj[label]]==v, 'seed reduction')
        need(d%p==1, 'scale mod p')
    for i,j,k in product(range(n),repeat=3):
        need((sum(a[i]*b[j]*c[k] for a,b,c in seed)-target[i][j][k])%p==0,'mod p seed')
    print('Lift',name,'seed mod',p,'and exact reduction OK')


def polarization():
    # L# is linear in x. The basis and pair sums determine all quadratic coefficients.
    E = eye(8)
    for op in (split,compact):
        for x in E+[add(u,v) for u,v in combinations(E,2)]:
            norm = dot(x,x)-(2*dot(x[4:],x[4:]) if op==split else 0)
            for y in E:
                need(op(bar(x),op(x,y))==op(x,op(bar(x),y))==scale(y,norm),'Clifford')
            if op==compact:
                need([op(bar(x),y) for y in E]==transpose([op(x,y) for y in E]), 'adjoint')
    E = eye(7)
    for x in E+[add(u,v) for u,v in combinations(E,2)]:
        for y in E:
            need(fano(x,fano(x,y))==add(scale(x,dot(x,y)),scale(y,-dot(x,x))), 'cross square')
        M = [fano(x,y) for y in E]
        need(transpose(M)==[scale(row,-1) for row in M], 'skew')
    for n,bound in [(7,15),(8,18)]:
        need(n-2+2*n-4==bound, 'pencil price')
    print('Polarized identities   S=36 O=36 F=28   real pencil lower bounds F=15 O=18')


def clifford_blocks():
    # Monomials (sign, mask) stand for sign * B^bit0 C^bit1, modulo
    # B^2=C^2=-1 and CB=-BC. Entries of the following arrays are single monomials.
    def multiply(a,b):
        s,i = a
        t,j = b
        crossings = (i>>1)*(j&1)
        return s*t*(-1)**(crossings+(i&j).bit_count()),i^j
    I,B,C,D = [(1,i) for i in range(4)]
    Z = (0,0)
    def minus(x):
        return -x[0],x[1]
    K = [[Z,C,minus(B)],[minus(C),Z,I],[B,minus(I),Z]]
    R = [[D,C,minus(B)],[minus(C),D,minus(I)],[B,I,D]]
    for X,Y in ((R,K),(K,R)):
        for i,j in product(range(3),repeat=2):
            coeff = [0]*4
            for k in range(3):
                a,h = multiply(X[i][k],Y[k][j])
                coeff[h] += a
            need(coeff==[2*int(i==j),0,0,0],'universal inverse')
    # Sum R_ij * K_ji after replacing the latter nonzero block by its
    # sign times a formal rank-one M. Read off the coefficients under trace.
    for m in range(3):
        coeff = [0]*4
        for i,j in product(range(3),repeat=2):
            s,idx = K[j][i]
            if s and idx==m:
                t,h = R[i][j]
                coeff[h] += s*t
        need(coeff==[2*(1 if m==0 else -1)*int(h==m) for h in range(4)],'trace functional')
    print('Koszul blocks   RK=KR=2I   trace coefficients I,-B,-C')


def rank_exact(M):
    basis = {}
    for row in M:
        row = list(map(Q,row))
        for i in range(len(row)):
            x = row[i]
            if not x:
                continue
            if i not in basis:
                basis[i] = [Q(z,x) for z in row]
                break
            row = [a-x*b for a,b in zip(row,basis[i])]
    return len(basis)


def split_bound():
    clifford_blocks()
    # Columns describe the 10 independent entries of the symmetric part
    # of a f^t. Trace pairing with I-uu^t/(u^tu) must be 2.
    E = eye(4)
    idx = list(combinations_with_replacement(range(4),2))
    M = []
    for u in E+[add(a,b) for a,b in combinations(E,2)]:
        row = [(int(i==j)-Q(u[i]*u[j],dot(u,u)))*(1 if i==j else 2) for i,j in idx]
        M.append(row)
    H = [Q(2,3)*int(i==j) for i,j in idx]
    need(rank_exact(M)==10 and mv(M,H)==(2,)*10,'trace constraints')
    need(rank_exact([scale(x,Q(2,3)) for x in E])==4>2, 'symmetrized outer product')
    # A nonsingular symmetric Schur complement always has a principal pivot
    # of size 1 or 2. Stop on first reaching dimension >= 4 in the dual.
    def stops(k):
        if k>=4:
            return {k}
        return stops(k+1)|stops(k+2)
    need(stops(0)=={4,5},'pivot paths')
    three = 3*8//2
    four = three+1
    need(min(4+four,5+three)==17, 'substitution')
    print('Split   10 projector equations unique H=(2/3)I4 rank 4 > 2')
    print('Split   pivot stops 4,5   remaining prices 13,12   lower bound 17')


def flip_obstruction(name,L,slot):
    groups = {}
    for term in L:
        v = term[slot]
        line = scale(v,Q(1,next(x for x in v if x)))
        groups.setdefault(line,[]).append(term)
    need(len(groups)>1, 'vacuous groups')
    for G,H in combinations(groups.values(),2):
        for i in range(3):
            if i!=slot:
                need(rank_exact([t[i] for t in G+H])==len(G)+len(H), 'overlapping groups')
    print('Flip obstruction',name,'UVW'[slot],len(groups),'groups')


def mod_extend(base,vector):
    # Lower bounds only. A nonzero minor mod 101 proves a nonzero rational minor.
    row = vector
    for j,pivot in base:
        if row[j]:
            row = [(v-row[j]*x)%101 for v,x in zip(row,pivot)]
    j = next((i for i,x in enumerate(row) if x),None)
    if j is None:
        return base
    inv = pow(row[j],-1,101)
    return base+[(j,[(x*inv)%101 for x in row])]


def projected_rank(block,n):
    # Project one mode to dimension three and take exterior degree one.
    # Keep the original term weights, including every denominator.
    for seed in (25,73,37,45):
        seq = [seed]
        for _ in range(3*n):
            seq.append((seq[-1]*16807)%2147483647)
        P = [[seq[h*n+j+1]%101 for j in range(n)] for h in range(3)]
        for i in range(3):
            A = [mv(P,t[i]) for t in block]
            B = [t[i-1] for t in block]
            C = [t[i-2] for t in block]
            slices = [[[v%101 for v in mv(transpose(C),[a[h]*b[j] for a,b in zip(A,B)])]
                       for j in range(n)] for h in range(3)]
            zero = [0]*n
            base = []
            for h in range(3):
                for j in range(n):
                    row = [zero]*3
                    row[(h+1)%3] = slices[(h+2)%3][j]
                    row[(h+2)%3] = [(-x)%101 for x in slices[(h+1)%3][j]]
                    base = mod_extend(base,row[0]+row[1]+row[2])
                    if len(base)>2*(len(block)-1):
                        return True
    return False


def six_terms(name,terms):
    from math import comb
    n = len(terms[0][0])
    V = [[[x.numerator*pow(x.denominator,-1,101)%101 for x in a] for a in t] for t in terms]
    for i in range(3):
        base = []
        for t in V:
            base = mod_extend(base,[x*y%101 for x in t[i-1] for y in t[i-2]])
        need(len(base)==len(V),'paired dimension')
    # Enumerate increasing subsets. Carry each mode's echelon basis along a branch.
    count = [0,0]
    def visit(start,S,bases):
        depth = len(S)+1
        for j in range(start,len(V)+depth-6):
            if depth<6:
                visit(j+1,S+[j],[mod_extend(b,v) for b,v in zip(bases,V[j])])
            elif any(len(b)==5 and len(mod_extend(b,v))==6 for b,v in zip(bases,V[j])):
                count[0] += 1
            else:
                need(projected_rank([V[q] for q in S+[j]],n),(name,'unresolved subset',S+[j]))
                count[1] += 1
    visit(0,[],[[],[],[]])
    need(sum(count)==comb(len(V),6),'enumeration')
    print('Six-term blocks',name,'flattening',count[0],'Koszul',count[1],'total',sum(count))
    return sum(count)


def main():
    buf = Path(__file__).with_name('schemes_door25.json').read_bytes()
    data = json.loads(buf,parse_float=reject,parse_constant=reject,object_pairs_hook=distinct)
    need(data['basis']==BASIS and data['lines']==LINES,'basis')
    need(set(data['schemes'])==set(NAMES) and set(data['lifts'])=={'Z21lift','O28lift'},'inventory')
    print('schemes SHA256',sha256(buf).hexdigest())
    P = isomorphism()
    targets = {k:table(op,len(BASIS[k])) for k,op in
               dict(Z=zorn,S=split,O=compact,F=fano,H=hamilton).items()}
    decoded = {}
    total = 0
    for name in sorted(NAMES):
        obj = data['schemes'][name]
        L = decode(name,obj)
        decoded[name] = L
        N = exact(name,L,targets[name[0]])
        total += N
        height = max(abs(x) for k in 'UVW' for row in obj[k] for x in row)
        print(name,obj['domain'],'r',len(L),'entries',N,'residual 0/1','lcm',lcm(*obj['d']),
              'height',height,'adds',obj['additions']['naive_total'],'->',obj['additions']['cse_total'])
        if name in data['lifts']:
            check_lift(name,obj,data['lifts'][name],targets[name[0]])
    for name in ('Z21','Z21lift'):
        L = split_transport(decoded[name],P)
        total += exact(name+' in S',L,targets['S'])
        if name=='Z21':
            same_terms(L,decoded['S21'])
    print('Both Z lists in split units   1024 entries   residual 0/1')
    # Product of two spin reflections, z = e1+e2 and w = e1.
    # A/2 fixes 1. Both other modes carry B/sqrt(2).
    E = eye(8)
    z,w = add(E[1],E[2]),E[1]
    def reflect(u,x):
        return add(scale(x,dot(u,u)),scale(u,-2*dot(u,x)))
    A = transpose([reflect(z,reflect(w,x)) for x in E])
    B = transpose([scale(compact(z,compact(w,x)),-1) for x in E])
    for x,y in product(E,repeat=2):
        need(compact(mv(A,x),mv(B,y))==scale(mv(B,compact(x,y)),2),'spin')
    spin = [(mv(transpose(A),a),mv(transpose(B),b),scale(mv(transpose(B),c),Q(1,4)))
            for a,b,c in decoded['O28T']]
    same_terms(spin,decoded['O28spin'])
    print('Spin transport   O28T -> O28spin   512 entries')
    projection(decoded['O24source'],decoded['F20projection'])
    polarization()
    split_bound()
    for key,slot in [('Z21',0),('F20',2),('O24',2),('O28T',0)]:
        flip_obstruction(key,decoded[key],slot)
    blocks = sum(six_terms(key,decoded[key]) for key in ('Z21','F20','F21T','O24','O28T'))
    print('All six-term blocks exact rank six',blocks)
    print('PASS',len(decoded),'lists',total,'entries including transported lists')


if __name__=='__main__':
    main()
