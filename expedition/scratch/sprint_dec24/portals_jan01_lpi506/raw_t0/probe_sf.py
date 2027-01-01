"""
M2 Phase-1 Discovery probes — sigilante/lean-ski  Barry Jay {S,F} calculus
FAITHFUL to Ski/SFReify.lean exact inductive definitions:
  SFTerm    := S | F | app f a                         (infixl ⋆)
  SFAtom a  := a = S or a = F
  SFCompound u v := u=S | u=F | u=(S⋆x) | u=(F⋆x)      -- head-exposed only!
  SFStep:
    S x y z        : (S⋆x⋆y⋆z)  -> (x⋆z)⋆(y⋆z)
    F_atom a y z   : (F⋆a⋆y⋆z)  -> y                    iff SFAtom a
    F_comp u v y z : (F⋆(u⋆v)⋆y⋆z) -> (z⋆u⋆v)           iff SFCompound u v
    appL / appR    : congruence
  SFSteps = reflexive-transitive closure (ANY path)
Verifies SFBasis.lean theorems by BFS over all one-step reducts.
"""
import sys
from collections import deque
sys.setrecursionlimit(1000000)

S = ('S',); F = ('F',)
def app(f, a): return ('app', f, a)
def is_atom(t): return t[0] in ('S', 'F')
def sf_compound(u, v):
    """SFCompound u v: u is S, F, (S⋆x), or (F⋆x)."""
    if u[0] in ('S', 'F'):
        return True
    if u[0] == 'app' and u[1][0] in ('S', 'F'):
        return True
    return False
def size(t):
    if t[0] in ('S', 'F'): return 1
    return size(t[1]) + size(t[2])
def show(t):
    if t[0] == 'S': return 'S'
    if t[0] == 'F': return 'F'
    return f"({show(t[1])} {show(t[2])})"

def one_step_redexes(t):
    """Return list of (position-path, reduct-term) for ALL one-step SFStep reducts of t."""
    out = []
    def rec(node, rebuild):
        # check redex at this node
        if node[0] == 'app':
            f = node[1]; a = node[2]
            # S rule: node = ((S x) y) z
            if f[0] == 'app':
                f1 = f[1]; y = f[2]
                if f1[0] == 'app' and f1[1][0] == 'S':
                    x = f1[2]; z = a
                    out.append(rebuild(app(app(x, z), app(y, z))))
                if f1[0] == 'app' and f1[1][0] == 'F':
                    arg1 = f1[2]; z = a
                    if is_atom(arg1):
                        out.append(rebuild(y))                       # F_atom
                    elif arg1[0] == 'app' and sf_compound(arg1[1], arg1[2]):
                        u = arg1[1]; v = arg1[2]
                        out.append(rebuild(app(app(z, u), v)))       # F_comp
            # congruence appL: step in f
            rec(f, lambda nf, a=a, rebuild=rebuild: rebuild(app(nf, a)))
            # congruence appR: step in a
            rec(a, lambda nf, f=f, rebuild=rebuild: rebuild(app(f, nf)))
    rec(t, lambda x: x)
    return out

def bfs_reach(start, target, max_nodes=2_000_000, max_depth=60):
    """BFS over SFSteps; return (reached?, depth, path_len_nodes)."""
    if start == target:
        return True, 0, 1
    seen = {start}
    q = deque([(start, 0)])
    nodes = 1
    while q:
        cur, d = q.popleft()
        if d >= max_depth:
            continue
        for nxt in one_step_redexes(cur):
            nodes += 1
            if nxt == target:
                return True, d + 1, nodes
            if nxt not in seen:
                seen.add(nxt)
                q.append((nxt, d + 1))
            if nodes > max_nodes:
                return None, -1, nodes
    return False, -1, nodes

results = []
def check(name, ok, detail=""):
    results.append((name, bool(ok), detail))
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {detail}")

# ---------- basic rules ----------
x, y, z = S, F, app(S, F)
t = app(app(app(S, x), y), z)
reds = one_step_redexes(t)
check("S rule: S x y z -> x z (y z)", app(app(x, z), app(y, z)) in reds, f"({show(t)})")

t = app(app(app(F, S), y), z)
reds = one_step_redexes(t)
check("F_atom rule: F S y z -> y (a atom)", y in reds, f"({show(t)})")

# F_comp fires only when arg1 = u⋆v with SFCompound u v
u, v = S, F                      # u=S atom -> SFCompound S F holds (S1)
t = app(app(app(F, app(u, v)), y), z)
reds = one_step_redexes(t)
check("F_comp rule: F (S⋆F) y z -> z S F (SFCompound holds)", app(app(z, u), v) in reds, f"({show(t)})")

# F_comp must NOT fire when head not exposed: arg1 = ((S F)(S F)) — u=(S F)(S F) not head-exposed
u2 = app(app(S, F), app(S, F))   # (S⋆F)⋆(S⋆F): head is app(S,F) applied again -> NOT SFCompound
t = app(app(app(F, app(u2, S)), y), z)
reds = one_step_redexes(t)
check("F_comp BLOCKED when head not exposed (intensional restriction)",
      app(app(z, u2), S) not in reds, f"({show(t)}): no F_comp reduct") 

# ---------- X2 = S⋆F unique 2-leaf basis (SFBasis.lean Part 1) ----------
X2 = app(S, F)
A = app(X2, X2)
B = app(A, X2)
eF2 = app(app(A, B), B)                       # A ⋆ B ⋆ B
ok, d, nodes = bfs_reach(eF2, F, max_depth=12)
check("X2 basis: eF2 ->* F (Lean: 7 steps)", ok is True and d <= 7, f"(BFS shortest depth={d}, nodes={nodes})")

eS2 = app(app(app(eF2, X2), eF2), app(eF2, eF2))   # eF2 ⋆ X2 ⋆ eF2 ⋆ (eF2 ⋆ eF2)
ok, d, nodes = bfs_reach(eS2, S, max_depth=40)
check("X2 basis: eS2 ->* S", ok is True, f"(BFS shortest depth={d}, nodes={nodes})")

# ---------- X3 = F⋆(F⋆S) 3-leaf basis ----------
X3 = app(F, app(F, S))
eS3 = app(app(X3, X3), app(X3, X3))
ok, d, nodes = bfs_reach(eS3, S, max_depth=8)
check("X3 basis: eS3 ->* S (Lean: 3 steps)", ok is True and d <= 3, f"(BFS depth={d})")
eF3 = app(app(app(app(X3, X3), X3), X3), X3)
ok, d, nodes = bfs_reach(eF3, F, max_depth=10)
check("X3 basis: eF3 ->* F (Lean: 6 steps)", ok is True and d <= 6, f"(BFS depth={d})")

# ---------- uniqueness lower bounds ----------
# pure-S cannot generate F: PureS closed under all one-step reducts
def is_pureS(t):
    if t[0] == 'S': return True
    if t[0] == 'F': return False
    return is_pureS(t[1]) and is_pureS(t[2])
def is_pureF(t):
    if t[0] == 'F': return True
    if t[0] == 'S': return False
    return is_pureF(t[1]) and is_pureF(t[2])

import random
random.seed(7)
def rand_term(sz, atom):
    if sz == 1: return atom
    l = random.randint(1, sz - 1)
    return app(rand_term(l, atom), rand_term(sz - l, atom))

ok = True; tested = 0
for _ in range(400):
    t = rand_term(random.randint(1, 8), S)
    tested += 1
    for r in one_step_redexes(t):
        if not is_pureS(r):
            ok = False; print("   PureS violated:", show(t), "->", show(r)); break
check(f"Conservation analogue: PureS closed under ALL one-step reducts ({tested} random terms)", ok)

ok = True; tested = 0
for _ in range(400):
    t = rand_term(random.randint(1, 8), F)
    tested += 1
    for r in one_step_redexes(t):
        if not is_pureF(r):
            ok = False; print("   PureF violated:", show(t), "->", show(r)); break
check(f"Conservation analogue: PureF closed under ALL one-step reducts ({tested} random terms)", ok)

# FS = F⋆S acts as K and OnlyFS fragment closed (FS_not_complete)
FS = app(F, S)
def is_onlyFS(t):
    if t == FS: return True
    if t[0] == 'app': return is_onlyFS(t[1]) and is_onlyFS(t[2])
    return False
ok = True
for _ in range(300):
    t = rand_term(random.randint(1, 8), FS) if False else None
# build random OnlyFS terms
def rand_onlyFS(sz):
    if sz == 1: return FS
    l = random.randint(1, sz - 1)
    return app(rand_onlyFS(l), rand_onlyFS(sz - l))
for _ in range(300):
    t = rand_onlyFS(random.randint(1, 7))
    for r in one_step_redexes(t):
        if not is_onlyFS(r):
            ok = False; print("   OnlyFS violated:", show(t), "->", show(r)); break
check("Conservation analogue: OnlyFS (F⋆S fragment) closed under all reducts", ok)

# F⋆S acts as K: (F S) x y ->* x
t = app(app(FS, x), y)
ok, d, _ = bfs_reach(t, x, max_depth=6)
check("F⋆S acts as K: (F S) x y ->* x", ok is True, f"(depth={d})")

# ---------- sizeSF leaf-count separation ----------
K_sf = FS
SKS_sf = app(app(S, K_sf), S)      # S ⋆ K ⋆ S
SKK_sf = app(app(S, K_sf), K_sf)   # S ⋆ K ⋆ K
check("sfSize(S K S) = 4", size(SKS_sf) == 4, f"(got {size(SKS_sf)})")
check("sfSize(S K K) = 5", size(SKK_sf) == 5, f"(got {size(SKK_sf)})")
# extensional equality on two args
f2, x2 = S, F
t1 = app(app(SKS_sf, f2), x2)
t2 = app(app(SKK_sf, f2), x2)
ok1, d1, _ = bfs_reach(t1, app(f2, x2), max_depth=10)   # S K S f x -> f x?  (S K S = B? no...)
# just check both reach a common NF: compute NF via BFS to any normal form
def any_nf(t, max_depth=30):
    seen = {t}; q = deque([(t, 0)])
    while q:
        cur, d = q.popleft()
        reds = one_step_redexes(cur)
        if not reds:
            return cur, d
        if d < max_depth:
            for r in reds:
                if r not in seen:
                    seen.add(r); q.append((r, d + 1))
    return None, -1
nf1, _ = any_nf(t1); nf2, _ = any_nf(t2)
check("SKS and SKK extensionally equal (common NF on args)", nf1 is not None and nf1 == nf2,
      f"(NF1={show(nf1) if nf1 else None}; NF2={show(nf2) if nf2 else None})")
check("...but intensionally distinct (leaf count 4 vs 5) — sizeSF separates", size(SKS_sf) != size(SKK_sf))

# S K K x ->* x (I behavior)
t = app(app(app(S, K_sf), K_sf), x)
ok, d, _ = bfs_reach(t, x, max_depth=8)
check("S K K x ->* x (I behavior)", ok is True, f"(depth={d})")

print()
npass = sum(1 for _, ok, _ in results if ok)
print(f"SF-CALCULUS PROBES: {npass}/{len(results)} passed")
for name, ok, detail in results:
    if not ok:
        print("  FAILED:", name, detail)
