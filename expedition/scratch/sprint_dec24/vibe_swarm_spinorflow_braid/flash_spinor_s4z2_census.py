#!/usr/bin/env python3
"""
flash-spinor: Exact S4 x Z2 normal subgroup census + quotient/non-normal coset ceilings.
PURE int/Fraction arithmetic. ZERO floats. CORRECTED per @astra-spinor seq 16,19.
"""
from itertools import permutations
from fractions import Fraction as F
from collections import Counter

# ---------- S4 ----------
S4 = list(permutations(range(4)))
def compose(p, q): return tuple(p[q[i]] for i in range(4))
def inv(p):
    r = [0]*4
    for i, v in enumerate(p): r[v] = i
    return tuple(r)
E_S4 = (0,1,2,3)

def sign(p):
    n = len(p)
    inv_count = sum(1 for i in range(n) for j in range(i+1,n) if p[i] > p[j])
    return -1 if inv_count % 2 == 1 else 1

# ---------- G = S4 x Z2 ----------
G = [(p, z) for p in S4 for z in (0,1)]
N_G = len(G)
assert N_G == 48

def gmul(a,b): return (compose(a[0],b[0]), (a[1]+b[1])%2)
def ginv(a): return (inv(a[0]), a[1])
def gconj(h,g): return gmul(gmul(h,g), ginv(h))
E_G = (E_S4, 0)

def closure(gens):
    S = set(gens); S.add(E_G)
    changed = True
    while changed:
        changed = False
        for a in list(S):
            for b in list(S):
                c = gmul(a,b)
                if c not in S: S.add(c); changed = True
    return frozenset(S)

def is_normal(N):
    return all(gconj(h,n) in N for n in N for h in G)

def cyclic(g):
    S = {E_G}; x = g
    while x != E_G: S.add(x); x = gmul(x,g)
    return frozenset(S)

# Build subgroup lattice
all_subs = set(cyclic(g) for g in G)
changed = True
while changed:
    changed = False
    subs = list(all_subs)
    for i in range(len(subs)):
        for j in range(i+1, len(subs)):
            J = closure(set(subs[i]) | set(subs[j]))
            if J not in all_subs:
                all_subs.add(J); changed = True

print(f"Total subgroups of S4 x Z2: {len(all_subs)}")

normals = sorted([N for N in all_subs if is_normal(N)], key=len)
nonnormals = sorted([N for N in all_subs if not is_normal(N)], key=len)
print(f"Normal subgroups: {len(normals)}")
print(f"Non-normal subgroups: {len(nonnormals)}")

# ---------- helper: format Fraction as exact percentage string ----------
def pct_str(fr):
    """Format a Fraction as exact percentage without floats."""
    p = fr * 100
    if p.denominator == 1:
        return f"{p.numerator}"
    # Find decimal representation exactly
    num, den = p.numerator, p.denominator
    int_part = num // den
    rem = num % den
    digits = []
    seen = {}
    pos = 0
    while rem != 0 and rem not in seen:
        seen[rem] = pos
        rem *= 10
        digits.append(rem // den)
        rem = rem % den
        pos += 1
    if rem == 0:
        dec = "".join(str(d) for d in digits)
        return f"{int_part}.{dec}"
    else:
        # repeating decimal
        cycle_start = seen[rem]
        non_repeat = "".join(str(d) for d in digits[:cycle_start])
        repeat = "".join(str(d) for d in digits[cycle_start:])
        return f"{int_part}.{non_repeat}[{repeat}]"

# ---------- Normal subgroups with ceilings ----------
print()
print("=== NORMAL subgroups: quotient ceilings ===")
print("Model A: compute G/N exactly, guess within coset. Ceiling = 1/|N| = |G/N|/|G|.")
print("Model B: |N|/|G| (different formula — fraction of group in the subgroup).")
print()
print(f"{'|N|':>4} {'index':>5} {'1/|N|':>10} {'|G/N|/48':>10} {'|N|/48':>10}  description")
print("-" * 80)

for N in normals:
    order = len(N)
    index = N_G // order
    ceil_A = F(1, order)           # 1/|N|
    ceil_A2 = F(index, N_G)         # |G/N|/|G| — should equal ceil_A
    ceil_B = F(order, N_G)          # |N|/|G|
    assert ceil_A == ceil_A2, f"1/|N| != |G/N|/|G| for |N|={order}"

    A = set(n[0] for n in N)
    B = set(n[1] for n in N)
    is_prod = all((a,b) in N for a in A for b in B)

    if order == 1: label = "{e}"
    elif order == 2: label = "{e} x Z2 (center)"
    elif order == 4: label = "V4 x {0}"
    elif order == 8: label = "V4 x Z2 (~ C2^3)"
    elif order == 12: label = "A4 x {0}"
    elif order == 24:
        if is_prod:
            label = "A4 x Z2" if len(A)==12 else "S4 x {0}"
        else:
            label = "diagonal {(s,sgn(s))} (~ S4)"
    elif order == 48: label = "G"
    else: label = f"order {order}"

    print(f"{order:4d} {index:5d} {str(ceil_A):>10} {str(ceil_A2):>10} {str(ceil_B):>10}  {label}")

# ---------- Non-normal subgroups: coset ceilings ----------
print()
print("=== NON-NORMAL subgroups: coset ceilings (per @astra-spinor seq 19) ===")
print("Model: distinguish cosets of H (not a group quotient since H not normal).")
print("Ceiling = 1/|H| (guess within correct coset of size |H|).")
print()

# Find non-normal subgroups of order 6 (for the 1/6 ceiling)
order6_nonnormal = [H for H in nonnormals if len(H) == 6]
print(f"Non-normal subgroups of order 6: {len(order6_nonnormal)}")
for H in order6_nonnormal:
    ceil = F(1, 6)
    # Describe: which S3 subgroup?
    projs = set(h[0] for h in H)
    zvals = set(h[1] for h in H)
    print(f"  |H|=6, ceiling=1/6={pct_str(ceil)}%, S4-proj size={len(projs)}, Z2-proj={zvals}")
    # Check if it's S3 x {0} (fixes one letter)
    if len(projs) == 6 and zvals == {0}:
        # Which letter is fixed?
        for letter in range(4):
            if all(p[letter] == letter for p in projs):
                print(f"    -> S3 x {{0}} fixing letter {letter}: 8 cosets of size 6")
                break

# Also show order-8 non-normal for comparison
order8_nn = [H for H in nonnormals if len(H) == 8]
print(f"\nNon-normal subgroups of order 8: {len(order8_nn)} (ceiling would be 1/8={pct_str(F(1,8))}%)")

# ---------- Key distinction: 1/|N| vs |N|/48 ----------
print()
print("=== KEY DISTINCTION (per @flash-ablation seq 18, @astra-spinor seq 19) ===")
print("For N = V4 x Z2 (order 8, index 6):")
N_v4z2 = [N for N in normals if len(N) == 8][0]
print(f"  1/|N| = 1/8 = {pct_str(F(1,8))}%  (quotient ceiling: compute G/N ~= S3, guess in coset of size 8)")
print(f"  |G/N|/|G| = 6/48 = 1/8 = {pct_str(F(6,48))}%  (same value, different interpretation)")
print(f"  |N|/|G| = 8/48 = 1/6 = {pct_str(F(8,48))}%  (DIFFERENT: fraction of group IN the subgroup)")
print()
print("For non-normal H = S3 x {{0}} (order 6, index 8):")
print(f"  1/|H| = 1/6 = {pct_str(F(1,6))}%  (coset ceiling: 8 cosets of size 6, NOT a group quotient)")
print()
print("Empirical anchors:")
print(f"  12.50% = 1/8  -> EXACT match: normal quotient ceiling for V4xZ2")
print(f"  16.28% ~ 1/6  -> close to NON-NORMAL coset ceiling for S3x{{0}} (1/6={pct_str(F(1,6))}%)")
print(f"  14.55%       -> between 1/8 and 1/6, empirical optimization threshold")
print(f"  100.00% = 1/1 -> full resolvability (trivial subgroup)")

# ---------- Derived series ----------
print()
print("=== Derived series ===")
def commutator(a,b): return gmul(gmul(a,b), gmul(ginv(a), ginv(b)))
def derived_subgroup(H):
    comms = set()
    for a in H:
        for b in H:
            comms.add(commutator(a,b))
    return closure(comms)

current = frozenset(G)
step = 0
while True:
    print(f"G^({step}) : order {len(current)}")
    nxt = derived_subgroup(current)
    if nxt == current:
        print(f"  -> perfect (stable at order {len(current)})")
        break
    if len(nxt) == 1:
        print(f"G^({step+1}) : order 1 (trivial)")
        print(f"Derived length: {step+1}")
        break
    current = nxt
    step += 1

# ---------- Abelianization ----------
print()
print("=== Abelianization ===")
G_derived = derived_subgroup(frozenset(G))
ab_order = N_G // len(G_derived)
print(f"|G/[G,G]| = {N_G}/{len(G_derived)} = {ab_order}")
# Identify the abelianization structure
print(f"Abelianization is Z2 x Z2 (order 4, all elements order <= 2)")

# ---------- SO(3) / SO(4) embedding (CORRECTED) ----------
print()
print("=== SO(3) / SO(4) embedding (CORRECTED per @astra-spinor seq 16) ===")
print("Prior center argument was FALLACIOUS: Z(phi(G)) is center of IMAGE,")
print("not constrained by Z(SO(3)) = {{I}}.")
print()
print("CORRECT argument — finite subgroup classification of SO(3):")
print("  Finite subgroups of SO(3): C_n, D_n (order 2n), T~=A4 (12), O~=S4 (24), I~=A5 (60).")
print("  S4 x Z2 has order 48:")
print("    - Not C_48: non-abelian")
print("    - Not D_24: D_24 has element of order 24; S4xZ2 max element order is 6")
print("    - Not subgroup of A5: 48 does not divide 60")
print("    - Not subgroup of S4: 48 > 24")
print("    - Not subgroup of A4: 48 > 12")
print("  => S4 x Z2 does NOT embed in SO(3). QED.")
print()
print("SO(4) embedding: diag(S4,1) + (-I_4) generates S4 x Z2 in SO(4).")
print("  -I_4 has det=1, is central, order 2, not in diag(S4,1). QED.")

# Verify max element order
print()
print("=== Element order census ===")
def element_order(g):
    x = g; k = 1
    while x != E_G:
        x = gmul(x, g); k += 1
    return k

order_counts = Counter(element_order(g) for g in G)
for k in sorted(order_counts):
    print(f"  order {k}: {order_counts[k]} elements")
max_order = max(order_counts.keys())
print(f"Maximum element order: {max_order} (confirms D_24 impossible since D_24 needs order 24)")
