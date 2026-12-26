"""Independent exact checks at the probability, group and factor interfaces.
No network, input files, model, upstream modules or accelerator. Python stdlib only.
"""
from fractions import Fraction as F
from itertools import product, permutations
import json

def check(ok, name):
    if not ok:
        raise RuntimeError(name)

def mat(rows):
    return tuple(tuple(F(x) for x in row) for row in rows)

def eye(n):
    return mat([[int(i == j) for j in range(n)] for i in range(n)])

def tr(a):
    return tuple(zip(*a))

def mul(a,b):
    check(len(a[0]) == len(b), "shape")
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in tr(b)) for r in a)

def scale(k,a):
    return tuple(tuple(k*x for x in row) for row in a)

def add(a,b):
    check((len(a),len(a[0])) == (len(b),len(b[0])), "sum shape")
    return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))

def mix(p,a,b):
    return add(scale(p,a),scale(1-p,b))

def gram(a):
    return mul(tr(a),a)

def diag(values):
    return mat([[x if i==j else 0 for j in range(len(values))] for i,x in enumerate(values)])

def fold():
    # Generate signed permutations independently. Read forward pass as right products.
    group={mat([[s[i] if p[i]==j else 0 for j in range(2)] for i in range(2)])
           for p in permutations(range(2)) for s in product((-1,1),repeat=2)}
    I=eye(2)
    Z=scale(0,I)
    check(len(group)==8 and all(gram(g)==I for g in group),"basis")
    check(all(mul(a,b) in group for a,b in product(group,repeat=2)),"closure")
    check(all(mul(g,mul(g,mul(g,g)))==I for g in group),"order divides four")
    check(sum(g[0][0] for g in group)==0,"balanced component")
    total=Z
    for g in group:
        total=add(total,scale(F(1,8),g))
    check(total==Z, "uniform simplex barycenter")
    # The real Pauli pair generates exactly these eight matrices.
    X=mat([[0,1],[1,0]])
    Zp=diag([1,-1])
    check(mul(X,Zp)==scale(-1,mul(Zp,X)), "anticommutation")
    words={scale(sign,mul(a,b)) for sign in (-1,1) for a in (I,X) for b in (I,Zp)}
    check(group==words,"Pauli real subgroup")
    # Separate the operator, role, non-null weight and retention gates.
    def step(M,e,r,g):
        return mix(g,I,scale(r,mix(e,M,I)))
    check(step(scale(-1,I),F(5,6),F(3,4),F(1,3))==Z, "interior collapse")
    R=mat([[0,-1],[1,0]])
    C=mix(F(1,2),R,I)
    check(gram(C)==scale(F(1,2),I) and mul(C,C)==scale(F(1,2),R),"soft phase")
    def sharp(q):
        # Remaining seven probabilities equal. Their matrices sum to -I.
        return 1 if q>F(13,20) else q-(1-q)/7
    check(sharp(F(13,20))==F(3,5) and sharp(F(6501,10000))==1,"threshold")
    # Two equal identity routes, zero null and zero retention as boundary control.
    # Derivative of (1+t/2)^n at zero vs clipped recurrence.
    tangent=F(0)
    for _ in range(9):
        tangent=min(F(4),tangent+F(1,2))
    check(tangent==4 and tangent!=F(9,2),"clipping")
    check(mul(scale(F(1,2),I),R)!=scale(F(1,2),I),"constant intervention transports tangent")
    rem=F(1)
    stops=[]
    for h in [F(1,5),F(3,7),F(1,2)]:
        stops.append(rem*h)
        rem*=1-h
    check(sum(stops)+rem==1,"halt mass")
    # A hard D4 block times a Sylvester H4 permutes/signs rows and preserves the integer gate.
    H=mat([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])
    def block(a,b):
        return tuple(r+(0,0) for r in a)+tuple((0,0)+r for r in b)
    def valid(h):
        return all(abs(x)==1 for r in h for x in r) and gram(h)==gram(tr(h))==scale(4,eye(4))
    check(all(valid(mul(block(a,b),H)) for a,b in product(group,repeat=2)),"hard H4")
    check(not valid(mul(block(C,I),H)) and not valid(mul(block(Z,I),H)),"soft H4")
    return dict(real_pauli_order=len(words),products=64,hard_H4_pass=64,soft_H4_rejected=2,uniform_matrix=0,
                interior_effective_matrix=0,half_weight_quarter_turn_gram_diagonal="1/2",
                sharp_coefficients=["3/5","1"],tangent_after_9=["4","9/2"],halt_mass="1")

def affine():
    ops=[(1,t) for t in range(-3,4)]+[(-1,0)]
    def compose(x,y):
        a,b=x
        c,d=y
        return a*c,b+a*d
    def value(p,x):
        return p[0]*x+p[1]
    def foldword(word):
        p=(1,0)
        for m in word:
            p=compose(p,m)
        return p
    def matrix(p):
        return mat([[p[0],F(p[1],20)],[0,1]])
    def decode(x,w):
        return 20*x/max(w,F(1,4))
    for p,q in product(ops,repeat=2):
        check(matrix(compose(p,q))==mul(matrix(p),matrix(q)),"homogeneous representation")
    T=(1,3)
    counts={3:0,-3:0}
    for prefix in product(ops,repeat=3):
        P=foldword(prefix)
        for suffix in ops:
            old=compose(P,suffix)
            left=compose(T,old)
            mid=compose(compose(P,T),suffix)
            for z in (-5,0,5):
                check(value(left,z)-value(old,z)==3,"initial shift")
                diff=value(mid,z)-value(old,z)
                check(diff==3*P[0],"prefix parity")
                corrected=compose(compose(P,(1,3*P[0])),suffix)
                check(value(corrected,z)==value(old,z)+3,"compensated shift")
                counts[diff]+=1
    check(counts=={3:8736,-3:3552},"word counts")
    w=F(1,8)
    x=F(4,20)*w
    check(decode(x,w)==2 and decode(x+F(3,20)*w,w)-decode(x,w)==F(3,2),"readout floor")
    def repair(x,w):
        return None if w<F(1,4) else 20*x/w
    check(repair(x,w) is None and repair(2*x,2*w)==4 and repair(0,0) is None,"guard")
    check(20*x/w==4,"positive projective division")
    # Dynamic program from allowed terminal values. Preserve one witness per attainable integer.
    reachable={z:((),z) for z in range(-5,6)}
    bad={}
    for length in range(9):
        check(set(reachable)==set(range(-5-3*length,6+3*length)),"interval")
        for y,(word,z) in reachable.items():
            check(len(word)==length and abs(z)<=5 and value(foldword(word),z)==y,"witness")
        if length<4:
            bad[length]=sorted(set(range(10))-set(reachable))
        reachable={value(m,y):((m,)+wrd,z) for y,(wrd,z) in reachable.items() for m in ops}
    check(bad=={0:[6,7,8,9],1:[9],2:[],3:[]},"unreachable training targets")
    check(3+3*6==21 and 3+3*8==27 and 9-3==6,"fallback")
    return dict(prefix_signed_shift_counts=counts,initial_shift=3,compensated_cases=sum(counts.values()),readout_at_one_eighth=2,
                measured_shift="3/2",guarded="abstain",unreachable_digits=bad,
                invalid_default_training_requests=8*4+10,possible_oor_fallback_abs=[21,27])

def spectrum():
    # Exact isometries. First two columns use a rational 3-4-5 rotation with one spare row.
    def embed(n):
        q=[list(r) for r in eye(n)]
        for i,j in [(0,n-1),(1,n-2),(0,2)]:
            q[i],q[j]=([F(3,5)*x-F(4,5)*y for x,y in zip(q[i],q[j])],
                       [F(4,5)*x+F(3,5)*y for x,y in zip(q[i],q[j])])
        return mat([row[:5] for row in q])
    Q,V=embed(6),embed(7)
    check(gram(Q)==gram(V)==eye(5),"orthogonal frames")
    def moments(X):
        S=gram(X)
        power=eye(len(S))
        out=[]
        for _ in range(5):
            power=mul(power,S)
            out.append(sum(r[i] for i,r in enumerate(power)))
        return out
    for R,S in [(diag([5,4,3,2,1]),eye(5)),(diag([2,0,0,0,0]),eye(5)),
                (scale(0,eye(5)),eye(5)),
                (mat([[i+j+1 if j>=i else 0 for j in range(5)] for i in range(5)]),
                 mat([[2*i-j+1 if j>=i else 0 for j in range(5)] for i in range(5)]))]:
        core=mul(R,tr(S))
        B,A=mul(Q,R),tr(mul(V,S))
        dense=mul(B,A)
        check(dense==mul(mul(Q,core),tr(V)),"reconstruction")
        check(moments(core)==moments(dense),"five power sums")
    e=[F(i*i) for i in (5,4,3,2,1)]
    check(sum(e[:4])/sum(e)==F(54,55),"S179 energy")
    # Equal-energy support gives exact entropy rank k, without evaluating a logarithm.
    def equal_rank(k,s,cut):
        return 0 if k*s*s<=cut else k
    s=F(1,10**16)
    check(equal_rank(2,s,F(1,10**30))==0 and equal_rank(2,s,0)==2,"scale floor")
    check(equal_rank(2,0,0)==0 and equal_rank(2,1,0)==2,"zero guard")
    def normalized_power(values):
        peak=max(values)
        if peak==0:
            return None
        energy=[(x/peak)**2 for x in values]
        return [e/sum(energy) for e in energy]
    check(normalized_power([s,s])==normalized_power([F(1),F(1)])==[F(1,2)]*2,"unitless weights")
    check(normalized_power([F(0),F(0)]) is None,"empty spectrum")
    # S175d zero-centered residual, joined inner width 2r.
    b=mat([[1],[2],[0]])
    a=mat([[3,1]])
    db=mat([[0],[1],[2]])
    da=mat([[2,-1]])
    diff=add(mul(add(b,db),add(a,da)),scale(-1,mul(b,a)))
    joined=mul(tuple(x+y for x,y in zip(db,b)),add(a,da)+da)
    check(diff==joined and diff!=mul(add(b,db),add(a,da)),"centering")
    return dict(frame_dimensions=[6,5,7],moment_pairs=20,top4_energy="54/55",
                equal_pair_at_1e_minus_16=[0,2],centered_factorization=True)

def weighted_shift():
    # Fixed routing. The accumulated vector before insertion is E. Later
    # outputs share prefix P and sum to P S, including the final remainder.
    def read(P,E,S,t):
        T=mat([[1,t/F(20)],[0,1]])
        v=add(E,mul(P,mul(T,S)))
        return 20*v[0][0]/max(v[1][0],F(1,4))
    rows=zero=attenuated=full=0
    masses=(F(0),F(1,8),F(1,4),F(1,2))
    for sign,c,w,m in product(range(-2,3),(F(0),F(1,2),F(1)),masses,masses):
        a=c*sign/2
        P=mat([[a,c/20],[0,c]])
        E=mat([[-w/10],[w]])
        S=mat([[m/5],[m]])
        D=max(w+c*m,F(1,4))
        delta=read(P,E,S,3)-read(P,E,S,0)
        check(delta==3*a*m/D and abs(delta)<=3,"weighted shift identity")
        check((abs(delta)==3)==(abs(a)==c and w==0 and c*m>=F(1,4)),"equality cases")
        rows+=1
        if delta==0:
            zero+=1
            check(read(P,E,S,9)==read(P,E,S,0),"abstain at zero slope")
        else:
            # Diagnostic inverse only. This can request an arbitrarily large edit.
            check(read(P,E,S,3*D/(a*m))-read(P,E,S,0)==3,"raw inverse")
            if abs(delta)<3:
                attenuated+=1
            else:
                full+=1
    check(rows==240 and rows==zero+attenuated+full,"grid size")
    ties=[round(x+3)-round(x) for x in [F(1,2),F(3,2)]]
    check(ties==[4,2] and round(F(14,5))==3,"rounded vs raw endpoints")
    return dict(grid=rows,zero=zero,attenuated=attenuated,full_magnitude=full,tie_deltas=ties)

if __name__=="__main__":
    print(json.dumps({"D4":fold(),"affine":affine(),"weighted_shift":weighted_shift(),"QR":spectrum()},sort_keys=True,indent=2))
