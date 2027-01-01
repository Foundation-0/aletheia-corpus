"""Small sign ghosts and two fast square embeddings. Run with Python 3.10+.

Each product stores three sparse signed vectors as dictionaries. Coordinate
orders are row major. All products within each example are independent mod 2.

Minimum for any nonempty rectangular matrix multiplication: 3 products.
The length-2 dot product below has three independent terms and one error -4.
At most two terms cannot err by four at a binary target of matching parity.

Minimum among decompositions of optimal tensor rank: 4 products.
Indeed for dimensions (l,m,n), each flattening has rank lm, mn or ln,
respectively. If rank <=3, at most one dimension exceeds one, so by mode
permutation it suffices to consider I_k=AB at rank k<=3. A ghost at k=3
requires a diagonal sum -3. By permutations and column/row sign gauge,
the first row of A is all + and the first column of B all -. Row 2 of A
and column 3 of B must each sum to zero mod 4, hence have two entries of
opposite signs (invertibility mod 2 excludes zero). Their supports meet,
and parity forces the intersection even. On identical supports their dot
product is +2 or -2, impossible. The 2x2 by 2x1 example has rank 4
by the first flattening, and thus attains the minimum.
"""
from collections import defaultdict, Counter
from itertools import product


def sparse(*rows):
    return [tuple({i: v for i, v in enumerate(col) if v} for col in row)
            for row in rows]


def dot(ghost):
    # Columns of [[1,1,1],[1,-1,0]], rows of [[t,1],[t,0],[-1,-1]].
    t = -1 if ghost else 1
    return sparse(([1,1], [t,1], [1]), ([1,-1], [t,0], [1]),
                  ([1,0], [-1,-1], [1]))


def matvec(ghost):
    # Products p=(-a+b+c-d)x, q=b(-x+y), r=(a+b)x, s=(t b+d)(x+y).
    # (q+r, p-t q+r+s) = (ax+by, cx+dy+2(1+t)bx).
    t = 1 if ghost else -1
    return sparse(([-1,1,1,-1],[1,0],[0,1]), ([0,1,0,0],[-1,1],[1,-t]),
                  ([1,1,0,0],[1,0],[1,1]), ([0,t,0,1],[1,1],[0,1]))


S = sparse(([1,0,0,1],[1,0,0,1],[1,0,0,1]),
           ([0,0,1,1],[1,0,0,0],[0,0,1,-1]),
           ([1,0,0,0],[0,1,0,-1],[0,1,0,1]),
           ([0,0,0,1],[-1,0,1,0],[1,0,1,0]),
           ([1,1,0,0],[0,0,0,1],[-1,1,0,0]),
           ([-1,0,1,0],[1,1,0,0],[0,0,0,1]),
           ([0,1,0,-1],[0,0,1,1],[1,0,0,0]))


def reindex(s, *maps):
    return [tuple({f(i): v for i,v in d.items()} for d,f in zip(term,maps))
            for term in s]


def three(ghost):
    corner = lambda i: 3*(i//2)+i%2
    fringe = lambda i: 3*i+2
    s = reindex(S,corner,corner,corner)+reindex(matvec(ghost),corner,fringe,fringe)
    return s + [({3*i+j:1},{3*j+k:1},{3*i+k:1})
                for i,j,k in product(range(3),repeat=3) if max(i,j)==2]


def four(ghost):
    # First block product uses one exceptional column. Other six use Strassen.
    col = lambda i: 2*i
    child = reindex(matvec(ghost),lambda i:i,col,col)
    child += [({2*i+j:1},{2*j+1:1},{2*i+1:1}) for i,j in product(range(2),repeat=2)]
    def join(i,j):
        return 4*(2*(i//2)+j//2)+2*(i%2)+j%2
    return [tuple({join(i,j): a*b for i,a in u.items() for j,b in v.items()}
                  for u,v in zip(outer,inner))
            for h,outer in enumerate(S) for inner in (S if h else child)]


def audit(shape, factory, expected):
    l,m,n=shape
    for ghost in (False,True):
        terms=factory(ghost)
        sums=Counter()
        pivots={}
        cells=defaultdict(list)
        num=0
        for term in terms:
            coords=[]
            for d,vec in enumerate(term):
                vals={}
                for j,i in enumerate(sorted(vec)):
                    assert 0<=i<(l*m,m*n,l*n)[d] and abs(vec[i])==1
                    vals[i] = 1<<num if d==2 or j else 0
                    num+=bool(vals[i])
                coords.append(vals)
            v=0
            for pos in product(*term):
                a,b,c=pos
                sums[pos]+=term[0][a]*term[1][b]*term[2][c]
                cells[pos].append(coords[0][a]^coords[1][b]^coords[2][c])
                v^=1<<((a*m*n+b)*l*n+c)
            while v and v.bit_length() in pivots:
                v^=pivots[v.bit_length()]
            assert v, 'dependent rank-one supports'
            pivots[v.bit_length()]=v
        for i,j,k in product(range(l),range(m),range(n)):
            sums[i*m+j,j*n+k,i*n+k]-=1
        errors={p:v for p,v in sums.items() if v}
        assert len(terms)==expected and bool(errors)==ghost
        assert all(abs(v)==4 for v in errors.values())
        if not ghost:
            base=cells
        else:
            assert cells==base
    # Exhaust gauge-fixed signs when feasible, after the mod-4 affine solve.
    piv={}
    for vals in cells.values():
        row=len(vals)//2%2
        for v in vals:
            row ^= v<<1
        while row>1 and row.bit_length()-1 in piv:
            row^=piv[row.bit_length()-1]
        assert row!=1
        if row:
            piv[row.bit_length()-1]=row
    free=[i for i in range(1,num+1) if i not in piv]
    print(shape, 'products',len(terms),'signed error',errors,'vars/rank/nullity',
          num,len(piv),len(free))
    if len(free)<=12:
        exact=0
        for v in range(1<<len(free)):
            x=1+sum(1<<i for j,i in enumerate(free) if v>>j&1)
            for i,row in sorted(piv.items()):
                x|=((x&row).bit_count()&1)<<i
            exact+=all(sum(((x>>1)&v).bit_count()%2 for v in vals)==len(vals)//2
                       for vals in cells.values() if len(vals)>2)
        print('mod4/exact/ghost',1<<len(free),exact,(1<<len(free))-exact)


if __name__=='__main__':
    audit((1,2,1),dot,3)
    audit((2,2,1),matvec,4)
    audit((3,3,3),three,26)
    audit((4,4,4),four,50)
