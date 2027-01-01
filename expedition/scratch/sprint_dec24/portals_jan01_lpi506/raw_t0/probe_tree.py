"""
M2 probes part 3 — lean-ski Tree Calculus (Barry Jay Δ) + {F}-only SN conservation law.
TreeStep rules (Ski/TreeCalc.lean):
  leaf: Δ ▲ Δ ▲ y ▲ z       -> y
  stem: Δ ▲ (Δ ▲ x) ▲ y ▲ z -> (y ▲ z) ▲ (x ▲ z)
  fork: Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z -> z ▲ w ▲ x
SFExactPhase Part 1: every StepFOnly step strictly decreases sfSize  =>  {F}-only is SN.
"""
import sys, random
from collections import deque
sys.setrecursionlimit(1000000)

# ---------- Tree Calculus ----------
D = ('node',)
def tapp(f, a): return ('tapp', f, a)
def tshow(t):
    if t[0] == 'node': return 'Δ'
    return f"({tshow(t[1])} {tshow(t[2])})"
def tsize(t):
    if t[0] == 'node': return 1
    return 1 + tsize(t[1]) + tsize(t[2])

def tree_redexes(t):
    out = []
    def rec(node, rebuild):
        if node[0] == 'tapp':
            f = node[1]; a = node[2]
            # patterns: Δ ▲ X ▲ y ▲ z  = (((Δ X) y) z)
            if f[0] == 'tapp':
                f1 = f[1]; y = f[2]; z = a
                if f1[0] == 'tapp' and f1[1][0] == 'node':
                    X = f1[2]
                    if X[0] == 'node':
                        out.append(rebuild(y))                                    # leaf
                    elif X[0] == 'tapp' and X[1][0] == 'node':
                        x = X[2]
                        out.append(rebuild(tapp(tapp(y, z), tapp(x, z))))          # stem
                    elif X[0] == 'tapp' and X[1][0] == 'tapp' and X[1][1][0] == 'node':
                        w = X[1][2]; x = X[2]
                        out.append(rebuild(tapp(tapp(z, w), x)))                   # fork
            rec(f, lambda nf, a=a, r=rebuild: r(tapp(nf, a)))
            rec(a, lambda nf, f=f, r=rebuild: r(tapp(f, nf)))
    rec(t, lambda x: x)
    return out

results = []
def check(name, ok, detail=""):
    results.append((name, bool(ok), detail))
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {detail}")

y, z = D, tapp(D, D)
# leaf: Δ ▲ Δ ▲ y ▲ z -> y
t = tapp(tapp(tapp(D, D), y), z)
check("Tree leaf rule: Δ Δ y z -> y", y in tree_redexes(t), f"({tshow(t)})")
# stem: Δ ▲ (Δ ▲ x) ▲ y ▲ z -> (y z) (x z)
x = tapp(D, D)
t = tapp(tapp(tapp(D, tapp(D, x)), y), z)
check("Tree stem rule: Δ (Δ x) y z -> (y z)(x z)", tapp(tapp(y, z), tapp(x, z)) in tree_redexes(t), f"({tshow(t)})")
# fork: Δ ▲ (Δ ▲ w ▲ x) ▲ y ▲ z -> z ▲ w ▲ x
w, x2 = D, tapp(D, D)
t = tapp(tapp(tapp(D, tapp(tapp(D, w), x2)), y), z)
check("Tree fork rule: Δ (Δ w x) y z -> z w x", tapp(tapp(z, w), x2) in tree_redexes(t), f"({tshow(t)})")

# normal forms = binary trees: leaf/stem/fork and nothing else reducible
def is_tree_norm(t):
    if t[0] == 'node': return True
    if t[0] == 'tapp':
        f = t[1]
        if f[0] == 'node': return is_tree_norm(t[2])                    # stem Δ▲x
        if f[0] == 'tapp' and f[1][0] == 'node':
            return is_tree_norm(f[2]) and is_tree_norm(t[2])            # fork Δ▲w▲x
    return False
random.seed(3)
def rand_tree(sz):
    if sz == 1: return D
    l = random.randint(1, sz - 1)
    return tapp(rand_tree(l), rand_tree(sz - l))
ok = True
for _ in range(300):
    t = rand_tree(random.randint(1, 8))
    reds = tree_redexes(t)
    if is_tree_norm(t) and reds:
        ok = False; print("   norm but reducible:", tshow(t)); break
    if not is_tree_norm(t) and not reds:
        ok = False; print("   non-norm but irreducible:", tshow(t)); break
check("treeNorm_iff_normal: binary trees <-> irreducible (300 random terms)", ok)

# ---------- {F}-only SN conservation law (SFExactPhase Part 1) ----------
S = ('S',); F = ('F',)
def app(f, a): return ('app', f, a)
def is_atom(t): return t[0] in ('S', 'F')
def sf_compound(u, v):
    if u[0] in ('S', 'F'): return True
    if u[0] == 'app' and u[1][0] in ('S', 'F'): return True
    return False
def sfSize(t):
    if t[0] in ('S', 'F'): return 1
    return sfSize(t[1]) + sfSize(t[2])
def show(t):
    if t[0] == 'S': return 'S'
    if t[0] == 'F': return 'F'
    return f"({show(t[1])} {show(t[2])})"

def sf_redexes_Fonly(t):
    """One-step reducts using ONLY F_atom and F_comp (drop the S rule)."""
    out = []
    def rec(node, rebuild):
        if node[0] == 'app':
            f = node[1]; a = node[2]
            if f[0] == 'app':
                f1 = f[1]; y = f[2]
                if f1[0] == 'app' and f1[1][0] == 'F':
                    arg1 = f1[2]; z = a
                    if is_atom(arg1):
                        out.append(rebuild(y))
                    elif arg1[0] == 'app' and sf_compound(arg1[1], arg1[2]):
                        u = arg1[1]; v = arg1[2]
                        out.append(rebuild(app(app(z, u), v)))
            rec(f, lambda nf, a=a, r=rebuild: r(app(nf, a)))
            rec(a, lambda nf, f=f, r=rebuild: r(app(f, nf)))
    rec(t, lambda x: x)
    return out

# Conservation law: every F-only step STRICTLY decreases sfSize
random.seed(11)
def rand_sf(sz):
    if sz == 1: return random.choice([S, F])
    l = random.randint(1, sz - 1)
    return app(rand_sf(l), rand_sf(sz - l))
ok = True; nsteps = 0
for _ in range(500):
    t = rand_sf(random.randint(2, 9))
    for r in sf_redexes_Fonly(t):
        nsteps += 1
        if not sfSize(r) < sfSize(t):
            ok = False; print("   sfSize not decreasing:", show(t), "->", show(r)); break
check(f"CONSERVATION LAW: every {{F}}-only step strictly decreases sfSize ({nsteps} reducts sampled)", ok)

# Therefore {F}-only is SN: iterate F-only reduction to NF on random terms, count steps <= sfSize
ok = True; maxsteps = 0
for _ in range(200):
    t = rand_sf(random.randint(2, 10))
    cur = t; steps = 0
    while steps < 200:
        reds = sf_redexes_Fonly(cur)
        if not reds: break
        cur = reds[0]; steps += 1
    maxsteps = max(maxsteps, steps)
    if steps >= 200:
        ok = False; print("   F-only did not terminate:", show(t)); break
    if steps > sfSize(t):
        ok = False; print("   steps exceed sfSize bound:", show(t), steps, sfSize(t)); break
check(f"{{F}}-only SN: terminates within sfSize steps on 200 random terms (max {maxsteps} steps)", ok)

# Contrast: {S}-only can diverge at 7 atoms (sf7) — spot-check sf7 grows
# sf7 from SFTreeThresholds: classical 7-atom pure-S diverging term; we verify S-only steps can increase sfSize
def sf_redexes_Sonly(t):
    out = []
    def rec(node, rebuild):
        if node[0] == 'app':
            f = node[1]; a = node[2]
            if f[0] == 'app':
                f1 = f[1]; y = f[2]
                if f1[0] == 'app' and f1[1][0] == 'S':
                    x = f1[2]; z = a
                    out.append(rebuild(app(app(x, z), app(y, z))))
            rec(f, lambda nf, a=a, r=rebuild: r(app(nf, a)))
            rec(a, lambda nf, f=f, r=rebuild: r(app(f, nf)))
    rec(t, lambda x: x)
    return out
# S rule duplicates z: sfSize can INCREASE (x z)(y z) has size x+y+2z vs x+y+z+1... check on sample
t = app(app(app(S, S), S), app(S, S))   # S S S (S S): size 5
reds = sf_redexes_Sonly(t)
grew = any(sfSize(r) > sfSize(t) for r in reds)
check("S-only rule can INCREASE sfSize (no conservation law; divergence possible)",
      grew, f"(sfSize {sfSize(t)} -> {[sfSize(r) for r in reds]})")

print()
npass = sum(1 for _, ok, _ in results if ok)
print(f"TREE/F-ONLY PROBES: {npass}/{len(results)} passed")
