# Tiny EXACT (int/Fraction) adversarial probe for n1_chromatic7 claims.
# No floats anywhere. Coordinates live in Q(sqrt(3)) as (a,b) = a + b*sqrt(3), a,b Fractions.
from fractions import Fraction as F
from itertools import product

# ---- exact Q(sqrt3) arithmetic: element = (a, b) meaning a + b*sqrt(3) ----
def add(x, y): return (x[0]+y[0], x[1]+y[1])
def sub(x, y): return (x[0]-y[0], x[1]-y[1])
def mul(x, y):  # (a+bs)(c+ds) = (ac+3bd) + (ad+bc)s
    a,b = x; c,d = y
    return (a*c + 3*b*d, a*d + b*c)
def sq(x): return mul(x, x)

def dist2(p, q):  # squared distance between points p,q (each a pair of Q(sqrt3))
    dx = sub(p[0], q[0]); dy = sub(p[1], q[1])
    return add(sq(dx), sq(dy))  # element of Q(sqrt3)

def is_unit(p, q):
    d = dist2(p, q)
    return d == (F(1), F(0))   # exactly 1 + 0*sqrt3

def show(x):  # pretty print a+bs
    a,b = x
    return f"{a}" + (f"+{b}*sqrt3" if b>=0 else f"{b}*sqrt3") if b!=0 else f"{a}"

# ---- unit hexagon + center (the de Grey 'hexagon with its center', text lines 66-71) ----
# vertices at angles 0,60,...,300 on unit circle; circumradius = side = 1
s3 = (F(0), F(1))  # sqrt(3)
half = F(1,2)
rim = [
    ((F(1),F(0)), (F(0),F(0))),    # (1,0)
    ((half,F(0)), (F(0),half)),    # (1/2, sqrt3/2)
    ((-half,F(0)),(F(0),half)),    # (-1/2, sqrt3/2)
    ((-F(1),F(0)),(F(0),F(0))),    # (-1,0)
    ((-half,F(0)),(F(0),-half)),   # (-1/2,-sqrt3/2)
    ((half,F(0)), (F(0),-half)),   # (1/2,-sqrt3/2)
]
center = ((F(0),F(0)),(F(0),F(0)))
pts = rim + [center]
names = ['v0','v1','v2','v3','v4','v5','c']

# edges: 6 rim sides + 6 spokes
edges = []
for i in range(6):
    edges.append((i, (i+1)%6))     # rim
    edges.append((i, 6))           # spoke to center

print("== Hexagon+center (wheel W7): exact unit-distance check ==")
bad = [(names[i],names[j],show(dist2(pts[i],pts[j]))) for (i,j) in edges if not is_unit(pts[i],pts[j])]
print("edges:", len(edges), " non-unit edges:", bad if bad else "NONE (all exactly 1)")
# also confirm NO accidental extra unit distances among non-edges (graph is exactly W7)
extra = []
for i in range(7):
    for j in range(i+1,7):
        if (i,j) not in edges and (j,i) not in edges and is_unit(pts[i],pts[j]):
            extra.append((names[i],names[j]))
print("accidental extra unit pairs (should be none for W7):", extra if extra else "NONE")

# chromatic number by exhaustive exact backtracking
def chromatic(n, edges, kmax=6):
    adj = [set() for _ in range(n)]
    for i,j in edges:
        adj[i].add(j); adj[j].add(i)
    for k in range(1, kmax+1):
        color = [-1]*n
        order = sorted(range(n), key=lambda v: -len(adj[v]))
        def bt(idx):
            if idx==n: return True
            v = order[idx]
            used = {color[u] for u in adj[v] if color[u]!=-1}
            for c in range(k):
                if c not in used:
                    color[v]=c
                    if bt(idx+1): return True
                    color[v]=-1
            return False
        if bt(0):
            return k
    return None
print("chromatic number of W7 (exact):", chromatic(7, edges))

# ---- Moser lozenge = K4 minus an edge (text lines 55-60): two equilateral triangles glued ----
# vertices O,(1,0),(1/2,sqrt3/2),(3/2,sqrt3/2); long diagonal (O to tip) = sqrt3, short diagonal = 1
O  = ((F(0),F(0)),(F(0),F(0)))
A  = ((F(1),F(0)),(F(0),F(0)))
B  = ((half,F(0)),(F(0),half))
T  = ((F(3,2),F(0)),(F(0),half))   # (3/2, sqrt3/2) far tip
lop = [O,A,B,T]; ln = ['O','A','B','T']
# unit edges of lozenge: O-A, O-B, A-T, B-T, A-B (short diagonal). Non-edge: O-T (long diag sqrt3)
lo_edges = [(0,1),(0,2),(1,3),(2,3),(1,2)]
print("\n== Moser lozenge (K4-e): exact unit-distance check ==")
bad = [(ln[i],ln[j],show(dist2(lop[i],lop[j]))) for (i,j) in lo_edges if not is_unit(lop[i],lop[j])]
print("lozenge unit edges non-unit:", bad if bad else "NONE (all exactly 1)")
print("long diagonal |O-T|^2 =", show(dist2(lop[0],lop[3])), " (expect 3 + 0*sqrt3, i.e. |OT|=sqrt3)")
# tip-forcing: in every proper 3-coloring of K4-e, the two tips O,T share a color
def colorings_forcing(n, edges, k):
    adj=[set() for _ in range(n)]
    for i,j in edges: adj[i].add(j); adj[j].add(i)
    res=[]
    for col in product(range(k), repeat=n):
        if all(col[i]!=col[j] for i,j in edges):
            res.append(col)
    return res
cols3 = colorings_forcing(4, lo_edges, 3)
force = all(c[0]==c[3] for c in cols3)
print("proper 3-colorings of lozenge:", len(cols3), "; tips O,T always same color:", force)

# ---- density claim (text line 106): open disks r=1/2 on 2Z^2 avoid unit distance; density pi/16 > 1/6 ----
print("\n== Density claim (line 106) ==")
# min distance between points in distinct open disks (centers >=2 apart, radii <1/2): > 2 - 1/2 - 1/2 = 1 (strict)
# within one open disk: < 1. So unit distance (exactly 1) is avoided. Verify boundary logic exactly:
print("distinct-disk min distance > 2 - 1/2 - 1/2 =", F(2)-F(1,2)-F(1,2), "(=1, strict because disks are OPEN)")
print("within-disk max distance < 1/2+1/2 =", F(1,2)+F(1,2), "(=1, strict)")
# density = area(d disk r=1/2)/area(fundamental domain of 2Z^2) = (pi/4)/4 = pi/16
# pi/16 > 1/6  <=>  pi > 16/6 = 8/3.  Verify with exact Fraction bounds on pi (3.14159...):
pi_lo = F(314159265, 100000000)   # 3.14159265 < pi
print("pi/16 > 1/6 ?  need pi > 8/3 =", F(8,3), "; pi >", pi_lo, "->", pi_lo > F(8,3))
print("density pi/16 approx", float(pi_lo/16), "vs 1/6 approx", float(F(1,6)))
