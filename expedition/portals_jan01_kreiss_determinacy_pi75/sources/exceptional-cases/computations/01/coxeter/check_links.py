"""A finite certificate for the inclusion of each Lusztig family in one CM block.
Use Python 3 + NumPy. All character calculations are over Z or Z[phi],
phi=(1+sqrt(5))/2. No numerical approximation and no Julia runtime required.
"""
import ast
from fractions import Fraction
import math
from pathlib import Path
import re
import numpy as np
from inspect_e import scan, cc

# Parse H4 at q=v=1. Coefficients are read in Q[z]/(z^5-1), z -> exp(2 pi i/5).
# The only division allowed in the source is division by an integer.
def h4():
    src = Path(__file__).with_name("coxh4.jl").read_text()
    def block(key):
        s = src.split(key, 1)[1]
        s = s[s.index("["):]
        depth = 0
        for j, ch in enumerate(s):
            depth += (ch == "[") - (ch == "]")
            if not depth:
                return s[:j+1]
        raise ValueError(key)
    sizes = ast.literal_eval(block(":classes =>"))
    params = ast.literal_eval(block(":charparams,"))
    ext = ast.literal_eval(block(":extRefl =>"))
    families = []
    p = block(":families =>").replace("[1, -1]", "signs")
    for m in re.finditer(r"Family\([^\[]*?(\[[\s\d,]+\])", p):
        fam = [i-1 for i in ast.literal_eval(m.group(1)) if i <= len(params)]
        if fam:
            families.append(sorted(fam))
    eye = np.eye(5, dtype=object)
    def evaluate(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value * eye[0]
        if isinstance(node, ast.Name) and node.id == "root5":
            return eye[0] + 2 * (eye[1]+eye[4])
        if isinstance(node, ast.Call) and isinstance(node.func,ast.Name) and node.func.id == "E":
            args = [ast.literal_eval(a) for a in node.args]
            assert args[0] == 5 and len(args) in (1,2)
            return eye[args[1] if len(args)==2 else 1]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -evaluate(node.operand)
        if isinstance(node, ast.BinOp):
            a,b = evaluate(node.left), evaluate(node.right)
            if isinstance(node.op, ast.Add):
                return a+b
            if isinstance(node.op, ast.Sub):
                return a-b
            if isinstance(node.op, ast.Mult):
                return sum(a[i]*np.roll(b,i) for i in range(5))
            if isinstance(node.op, ast.FloorDiv):
                assert not b[1:].any() and b[0]
                return a*Fraction(1,b[0])
        raise ValueError(ast.dump(node))
    raw = block(":vpolheckeirreducibles,")
    raw = re.sub(r"(?<=\d)(?=root5|E\()", "*", raw)
    root = ast.parse(raw, mode="eval").body
    def read_entry(node):
        c = sum((evaluate(a) for a in node.elts[0].elts),eye[0]*0)
        assert c[1] == c[4] and c[2] == c[3]
        # z+z^4 = phi-1 and z^2+z^3 = -phi
        ab = (c[0]-c[1], c[1]-c[2])
        assert all(x == int(x) for x in ab)
        return tuple(map(int,ab))
    rows = np.array([[read_entry(a) for a in row.elts] for row in root.elts],dtype=object)
    return sizes,params,ext,(rows[:,:,0], rows[:,:,1]),families

def mul(a,b):
    # pointwise multiplication in Z[phi], using phi^2=1+phi
    x,y = a
    z,w = b
    return x*z+y*w, x*w+y*z+y*w

def run(n):
    title = "H4" if n==4 else f"E{n}"
    if n==4:
        sizes,params,ext,X,fams = h4()
    else:
        _,sizes,params,ext,x,e,m,fams = scan(n)
        X = x,np.zeros_like(x)
    degrees = {4:[2,12,20,30],6:[2,5,6,8,9,12],7:[2,6,8,10,12,14,18],
               8:[2,8,12,14,18,20,24,30]}[n]
    g = math.prod(degrees)
    N = sum(d-1 for d in degrees)
    r = len(params)
    assert g == sum(sizes) and len(ext)==n+1
    assert sorted(sum(fams,[])) == list(range(r)), fams
    x,y = X
    assert x.shape == y.shape == (r,r)
    assert x[:,0].tolist() == [p[0] for p in params] and not y[:,0].any()
    assert not y[0].any() and all(x[0]==1)
    sizes = np.array(sizes,dtype=object)
    names = ["_".join(map(str,p)) for p in params]
    assert len(set(names))==r

    def char(i):
        return x[i],y[i]
    def inner(Z):
        # X is real. Projection to irreducibles must have nonnegative integer entries.
        a,b = Z
        a,b = a*sizes,b*sizes
        m = a@x.T+b@y.T
        assert not ((a+b)@y.T+b@x.T).any()
        assert not (m%g).any() and (m>=0).all()
        return m//g
    assert np.array_equal(inner(X), np.eye(r,dtype=object))
    h = char(ext[1]-1)
    j, = [j for j in range(r) if sizes[j]==N and h[0][j]==n-2 and h[1][j]==0]
    assert not y[:,j].any() and not ((N*x[:,j])%x[:,0]).any()
    E = N*x[:,j]//x[:,0]
    assert all(len(set(E[f]))==1 for f in fams)
    print(f"{title} order={g}, irreducibles={r}, Euler fibres={len(set(E))}, Lusztig families={len(fams)}")
    print("  Each [ ] is one Lusztig family inside the indicated Euler fibre.")
    for a in sorted(set(E),reverse=True):
        print(" ",a," ".join("["+",".join(names[i] for i in f)+"]" for f in fams if E[f[0]]==a))
    # R(t) = prod(1-t^d) / sum((-t)^i wedge^i h), computed on each conjugacy class.
    num = [1]
    for d in degrees:
        num = [a-b for a,b in zip(num+[0]*d,[0]*d+num)]
    R = []
    for k,c in enumerate(num):
        a,b = c*x[0], c*y[0]
        for i in range(1,min(k,n)+1):
            u,v = mul(char(ext[i]-1),R[k-i])
            a -= (-1)**i*u
            b -= (-1)**i*v
        if k>N:
            assert not a.any() and not b.any()
        R.append((a,b))
    F = inner(tuple(np.stack(c) for c in zip(*R[:N+1])))
    assert all(F.sum(axis=0)==x[:,0])
    assert all(np.nonzero(F[:,i])[0][0]==p[1] for i,p in enumerate(params))

    # Independently reconstruct Lusztig families from Schur data and special characters.
    # No family labels enter this computation. Schur rows start with [constant, -a, ...].
    file = "coxh4.jl" if n==4 else f"weyle{n}.jl"
    raw = Path(__file__).with_name(file).read_text()
    table = raw.split(":CycPolSchurElements,",1)[1].split("chevieset",1)[0]
    schur = re.findall(r"\[([^,\[]+),\s*(-?\d+),",table)
    assert len(schur)==r
    a = [-int(row[1]) for row in schur]
    sign = inner(mul(char(ext[-1]-1),X))
    assert (sign.sum(axis=1)==1).all() and np.array_equal(sign,sign.T)
    dual = sign.argmax(axis=1)
    recovered = {}
    for i in range(r):
        # For E7,E8 only, every Schur factor after q^(-a) has constant coefficient 1.
        isolated = n in (7,8) and int(schur[i][0])==1
        key = a[i], a[dual[i]], (i if isolated else None)
        recovered.setdefault(key,[]).append(i)
    assert all(sum(a[i]==params[i][1] for i in c)==1 for c in recovered.values())
    assert sorted(recovered.values())==sorted(fams)

    # A_k(i,j) = [R_k tensor V_i:V_j], B_k(i,j) = [h* tensor R_(k-1) tensor V_i:V_j].
    A,B = {},{}
    graph = np.zeros((r,r),dtype=int)
    for k in range(1,5):
        A[k] = inner(mul(R[k],X))
        B[k] = inner(mul(mul(R[k-1],h),X))
        assert (B[k]>=A[k]).all()
        graph[(graph==0)&(2*A[k]>B[k])&(E[:,None]==E[None,:])] = k
    assert np.array_equal(graph,graph.T)

    # Try to disprove the singleton hypothesis for V_i. If singleton,
    # [R(t) V_i:T] / (t^{-b_i} f_i) must have nonnegative coefficients.
    def obstruct(i):
        b0 = params[i][1]
        den = F[b0:,i]
        if den[0]!=1:
            print("   singleton impossible",names[i],"initial fake coefficient",den[0])
            return True
        numer = F@inner(mul(char(i),X))
        rem = numer.copy()
        for k in range(N+1):
            for j in range(r):
                if rem[k,j]<0:
                    print("   singleton impossible",names[i],"T="+names[j],f"degree={k} coefficient={rem[k,j]}",
                          "numerator prefix",numer[:k+1,j].tolist(),"denominator prefix",den[:k+1].tolist())
                    return True
            q = min(N-k,len(den)-1)
            rem[k+1:k+1+q] -= den[1:q+1,None]*rem[k,None,:]
        return False

    result = []
    count = 0
    print("  Edges (Euler, V, U, k, A_k, B_k) and singleton obstructions")
    for a in sorted(set(E),reverse=True):
        I = np.where(E==a)[0]
        comps = cc(I,graph)
        for c in comps:
            seen = {c[0]}
            while len(seen)<len(c):
                k,i,j = min((graph[i,j],i,j) for i in seen for j in set(c)-seen if graph[i,j])
                print("  ",a,names[i],names[j],k,A[k][i,j],B[k][i,j])
                seen.add(j)
                count += 1
        # Merge two components only when one would otherwise be a singleton.
        if len(comps)==2 and any(len(c)==1 and obstruct(c[0]) for c in comps):
            comps = [sorted(sum(comps,[]))]
        result += comps
    assert sorted(result)==sorted(fams)
    print(f"  Verified {count} tree edges. All {len(fams)} Lusztig families lie separately inside CM blocks.")
if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Do not disable assertions.")
    for n in (4,6,7,8):
        run(n)
