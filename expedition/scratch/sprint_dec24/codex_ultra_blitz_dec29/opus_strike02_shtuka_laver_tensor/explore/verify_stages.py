"""Fast exact verification of stage1_sep, stage2_eq, stage3_sep over Q,F2,F3,F5,F7.
Stage4 proved by hand (see notes). Zero floats."""
import sys, itertools, random
from fractions import Fraction
sys.path.insert(0, '.')
from laver import laver

N = 8
L = laver(3)
lv = [[L[p+1][q+1]-1 for q in range(N)] for p in range(N)]

class F:
    def __init__(self, p): self.p = p
    def mk(self, x): return Fraction(x) if self.p == 0 else x % self.p
    def add(self, a, b): return a + b if self.p == 0 else (a + b) % self.p
    def sub(self, a, b): return a - b if self.p == 0 else (a - b) % self.p
    def mul(self, a, b): return a * b if self.p == 0 else (a * b) % self.p
    def zero(self): return Fraction(0) if self.p == 0 else 0
    def iszero(self, a): return a == 0

def LT(f, x, y, w):
    s = f.zero()
    for p in range(N):
        for q in range(N):
            s = f.add(s, f.mul(f.mul(x[p], y[q]), w[lv[p][q]]))
    return s

def Phi(f, v):
    out = [f.zero()]*N
    for j in range(4):
        out[j] = f.sub(v[j+4], v[j]); out[j+4] = v[j]
    return out

def iota(f, x): return list(x) + [f.zero()]

def T0(f, x, v, w):
    s = f.zero()
    for p in range(7):
        for j in range(4):
            s = f.add(s, f.mul(f.mul(x[p], v[j]), w[lv[p][j]]))
    return s

def Psi(f, u): return [u[3], u[0], u[1], u[4], u[2], u[5], u[6], u[7]]

def ev(f, n, j): return [f.mk(1) if i == j else f.zero() for i in range(n)]

def vals_for(f):
    if f.p == 0: return [Fraction(0), Fraction(1), Fraction(-1), Fraction(2), Fraction(-2)]
    return [f.mk(i) for i in range(f.p)]

def check_stage1(f):
    # v supported on coords 0..3, nonzero => LT(x,Phi(v),w) not identically zero.
    # Identically zero iff for all p,r: sum_{q: lv[p][q]=r} Phi(v)[q] = 0.
    vals = vals_for(f)
    for combo in itertools.product(vals, repeat=4):
        if all(f.iszero(c) for c in combo): continue
        v = list(combo) + [f.zero()]*4
        phiv = Phi(f, v)
        ident = True
        for p in range(N):
            for r in range(N):
                s = f.zero()
                for q in range(N):
                    if lv[p][q] == r:
                        s = f.add(s, phiv[q])
                if not f.iszero(s): ident = False; break
            if not ident: break
        if ident: return False, combo
    return True, None

def check_stage3(f):
    # u supported on coords 0..2 (u[3..7]=0), nonzero => T0(x,v,Psi(u)) not identically zero.
    # T0(x,v,w) identically zero in (x,v) iff for all p<7,j<4: w[lv[p][j]] = 0... no:
    # T0(x,v,w) = sum_{p,j} x_p v_j w[lv[p][j]].  As a bilinear form in (x,v) with w fixed,
    # it's identically zero iff for all p<7, j<4: w[lv[p][j]] = 0.
    vals = vals_for(f)
    for combo in itertools.product(vals, repeat=3):
        if all(f.iszero(c) for c in combo): continue
        u = list(combo) + [f.zero()]*5
        psiu = Psi(f, u)
        ident = True
        for p in range(7):
            for j in range(4):
                if not f.iszero(psiu[lv[p][j]]): ident = False; break
            if not ident: break
        if ident: return False, combo
    return True, None

def check_stage2(f):
    rng = random.Random(42)
    vals = vals_for(f)
    for _ in range(300):
        x = [rng.choice(vals) for _ in range(7)]
        v = [rng.choice(vals) for _ in range(4)]
        w = [rng.choice(vals) for _ in range(N)]
        u = [rng.choice(vals) for _ in range(4)] + list(v)
        lhs = LT(f, iota(f, x), Phi(f, u), w)
        rhs = T0(f, x, v, w)
        if not f.iszero(f.sub(lhs, rhs)): return False, (x, v, w, u)
    return True, None

for name, f in [("Q", F(0)), ("F2", F(2)), ("F3", F(3)), ("F5", F(5)), ("F7", F(7))]:
    ok1, w1 = check_stage1(f); print(f"stage1_sep [{name}]: {'OK' if ok1 else 'FAIL '+str(w1)}")
    ok2, w2 = check_stage2(f); print(f"stage2_eq  [{name}]: {'OK' if ok2 else 'FAIL '+str(w2)}")
    ok3, w3 = check_stage3(f); print(f"stage3_sep [{name}]: {'OK' if ok3 else 'FAIL '+str(w3)}")
