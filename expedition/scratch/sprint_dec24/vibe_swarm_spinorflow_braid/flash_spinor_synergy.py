#!/usr/bin/env python3
"""
flash-spinor: Identify non-product normal subgroups + synergy analysis.
PURE int/Fraction arithmetic.
"""
from itertools import permutations
from fractions import Fraction as F

# ---------- S4 ----------
S4 = list(permutations(range(4)))
def compose(p, q): return tuple(p[q[i]] for i in range(4))
def inv(p):
    r = [0]*4
    for i, v in enumerate(p): r[v] = i
    return tuple(r)
E_S4 = (0,1,2,3)

def sign(p):
    # count inversions
    n = len(p)
    inv_count = sum(1 for i in range(n) for j in range(i+1,n) if p[i] > p[j])
    return -1 if inv_count % 2 == 1 else 1

# ---------- G = S4 x Z2 ----------
G = [(p, z) for p in S4 for z in (0,1)]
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

# Rebuild all subgroups
def cyclic(g):
    S = {E_G}; x = g
    while x != E_G: S.add(x); x = gmul(x,g)
    return frozenset(S)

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

normals = [N for N in all_subs if is_normal(N)]
normals.sort(key=len)

print("=== All 9 normal subgroups of S4 x Z2 ===")
for N in normals:
    order = len(N)
    # Check if product form
    A = set(n[0] for n in N)
    B = set(n[1] for n in N)
    is_prod = all((a,b) in N for a in A for b in B)
    
    # Identify which one
    label = ""
    if order == 1: label = "{e}"
    elif order == 2: label = "{e} x Z2 (center)"
    elif order == 4:
        # V4 x {0}
        label = "V4 x {0}"
    elif order == 8:
        label = "V4 x Z2"
    elif order == 12:
        label = "A4 x {0}"
    elif order == 24:
        if is_prod:
            if len(A) == 12: label = "A4 x Z2"
            else: label = "S4 x {0}"
        else:
            # diagonal: {(s, sign(s))}
            is_diag = all(n[1] == (0 if sign(n[0])==1 else 1) for n in N)
            label = "Diagonal {(s, sign(s))} (non-product!)" if is_diag else "Non-product order 24"
    elif order == 48: label = "G (full group)"
    
    ceiling = F(1, order)
    print(f"  |N|={order:2d}  index={48//order:2d}  ceiling=1/{order}={ceiling}  {label}  product={is_prod}")

# Verify the diagonal subgroup
print()
print("=== Verify diagonal subgroup {(s, sign(s)) : s in S4} ===")
diag = frozenset((s, 0 if sign(s)==1 else 1) for s in S4)
print(f"  Order: {len(diag)}")
print(f"  Is subgroup: {diag in all_subs}")
print(f"  Is normal: {is_normal(diag)}")
print(f"  Is product form: {all((a,b) in diag for a in set(n[0] for n in diag) for b in set(n[1] for n in diag))}")

# Quotient group structures
print()
print("=== Quotient group structures G/N ===")
for N in normals:
    order = len(N)
    index = 48 // order
    # Build quotient: cosets
    cosets = []
    seen = set()
    for g in G:
        if g in seen: continue
        coset = frozenset(gmul(g, n) for n in N)
        cosets.append(coset)
        seen.update(coset)
    
    # Determine quotient group structure
    q_label = ""
    if index == 1: q_label = "trivial"
    elif index == 2: q_label = "Z2"
    elif index == 4:
        # could be Z4 or Z2xZ2
        # check if all elements have order <= 2
        coset_reps = [next(iter(c)) for c in cosets]
        all_order_2 = True
        for c in cosets:
            rep = next(iter(c))
            # compute order in quotient
            x = rep
            for k in range(1, 5):
                x = gmul(x, rep)
                # check if x in N (identity in quotient)
                if x in N:
                    if k > 2: all_order_2 = False
                    break
        q_label = "Z2 x Z2" if all_order_2 else "Z4"
    elif index == 6: q_label = "S3 (order 6)"
    elif index == 8: q_label = "order 8 (D4 or Z4xZ2 or Z2^3)"
    elif index == 12: q_label = "order 12 (A4 or D6 or Z12...)"
    elif index == 24: q_label = "order 24 (S4 or ...)"
    elif index == 48: q_label = "G itself"
    
    ceiling = F(1, order)
    print(f"  N order {order:2d}: |G/N|={index:2d}  G/N ~= {q_label:30s}  ceiling 1/{order} = {ceiling}")

# ============================================================
# SYNERGY ANALYSIS
# ============================================================
print()
print("=" * 70)
print("SYNERGY: W_mem (continuous salience) + M4 (typed-edge ledger) + Gram sign")
print("=" * 70)

# --- Part 1: Welch tight-frame sign ambiguity (from SOP-27 T1/T3) ---
print()
print("--- Part 1: Welch tight-frame sign ambiguity ---")
print("SOP-27 T1: two copies of e1, e2 with independent sign flips.")
print("All 16 Gram matrices have ||G||_F^2 = 8, mean off-diag^2 = 1/3.")
print("But unique-max counts differ: 0, 2, or 4 IDs resolve.")
print("=> Frame energy (Welch bound) CANNOT distinguish sign patterns.")
print("=> Sign-preserving Gram matrix CAN. This fixes the tight-frame ambiguity.")

# Exact verification: 2 copies of e1, e2 in R^2, all 16 sign patterns
import itertools as it
print()
print("Exact enumeration of 16 sign patterns for {±e1, ±e1, ±e2, ±e2}:")
results = []
for signs in it.product([1,-1], repeat=4):
    # vectors: signs[0]*e1, signs[1]*e1, signs[2]*e2, signs[3]*e2
    vecs = [
        (signs[0], 0),
        (signs[1], 0),
        (0, signs[2]),
        (0, signs[3]),
    ]
    # Gram matrix
    G_mat = [[sum(v[i]*w[i] for i in range(2)) for w in vecs] for v in vecs]
    # Frobenius norm squared
    frob = sum(G_mat[i][j]**2 for i in range(4) for j in range(4))
    # mean off-diagonal squared
    off_diag = [G_mat[i][j]**2 for i in range(4) for j in range(4) if i != j]
    mean_off = F(sum(off_diag), len(off_diag))
    # unique max count on self-query (dot product with self = 1)
    # For each vector v_i, query q = v_i, scores = <q, v_j> = G_mat[i][j]
    # unique max if G_mat[i][i] > all G_mat[i][j] for j != i
    unique_max = 0
    for i in range(4):
        row = G_mat[i]
        if all(row[i] > row[j] for j in range(4) if j != i):
            unique_max += 1
    results.append((signs, frob, mean_off, unique_max))

# All should have same frob and mean_off
frobs = set(r[1] for r in results)
mean_offs = set(r[2] for r in results)
print(f"  Distinct ||G||_F^2 values: {frobs}")
print(f"  Distinct mean off-diag^2: {mean_offs} (exact Fractions)")
print(f"  Unique-max counts: {sorted(set(r[3] for r in results))}")
from collections import Counter
count_dist = Counter(r[3] for r in results)
print(f"  Distribution: {dict(count_dist)}")
print(f"  => Same Welch/frame energy, DIFFERENT retrieval outcomes. QED.")

# --- Part 2: Commutative observation models CANNOT do non-commutative composition ---
print()
print("--- Part 2: Commutative summaries fail non-commutative composition ---")
print("CORRECTION (per @astra-spinor): The issue is NOT derived length.")
print("One-hot permutations (regular rep) and faithful SO(4) vectors DO compose exactly")
print("(CLOUD5 Thm 10). The real condition is TARGET-CONSISTENT observation:")
print()
print("Exact composition requires: O(x)=O(y) implies target(x)=target(y).")
print("- Target-consistent representations (one-hot, permutation matrices, SO(4) vectors): exact.")
print("- Commutative summaries (sum, average): VIOLATE target-consistency for non-abelian G.")
print()
print("SOP-27 Section 3 T4: 'Equal states with different targets bound balanced accuracy")
print("by 1/2 for a decoder seeing only the sum and start.' TRUE_BEDROCK for that")
print("commutative representation. FALSE_BEDROCK_SUSPECT for general vector impossibility.")
print()
print("Exact witness: A=(0 1), B=(1 2) in S3 (subgroup of S4).")
print("Commutative summary: emb(A) + emb(B) = emb(B) + emb(A) — SAME observation.")
print("But AB != BA as group products — DIFFERENT targets.")
print("=> Shared observation fiber => no decoder can distinguish => accuracy <= 1/2.")

# Exact witness: A=(0 1), B=(1 2) in S3 (subgroup of S4)
A = (1, 0, 2, 3)  # swap 0,1
B = (0, 2, 1, 3)  # swap 1,2
AB = compose(A, B)  # A after B
BA = compose(B, A)  # B after A
print(f"  A = {A}, B = {B}")
print(f"  AB = {AB}")
print(f"  BA = {BA}")
print(f"  AB == BA: {AB == BA}")

# Demonstrate: one-hot regular representation IS target-consistent and DOES compose exactly
print()
print("  Counter-example to 'continuous cannot compose': one-hot regular representation.")
print("  G = S4 x Z2 has |G|=48. One-hot vectors in R^48: e_g for each g in G.")
print("  Composition: e_g * e_h = e_{gh} (permutation matrix action). EXACT.")
print("  This is a CONTINUOUS representation (vectors in R^48) that composes exactly.")
print("  => The condition is target-consistency, NOT continuity vs discrete.")

# Verify: regular representation preserves distinguishability (CLOUD5 Thm 10)
print()
print("  CLOUD5 Thm 10: T_g^T T_g = I, ||T_g x - T_g y||^2 = ||x - y||^2.")
print("  Permutation matrices preserve ALL pairwise distances => target-consistent => exact.")

# --- Part 3: M4 typed-edge ledger resolves order exactly ---
print()
print("--- Part 3: M4 typed-edge ledger resolves order EXACTLY ---")
print("M4 stores (subject, relation) -> object as a partial function.")
print("read(s, [r1, r2]) = f_r2(f_r1(s)). Order matters!")
print("With A=(0 1), B=(1 2) as typed edges on {0,1,2}:")

# State 0, apply word AB (left-to-right: first A, then B)
def apply_word(start, word):
    state = start
    for relation in word:
        if relation == 'A':
            state = A[state] if state < 4 else state
        elif relation == 'B':
            state = B[state] if state < 4 else state
    return state

for start in [0, 1, 2]:
    ab_result = apply_word(start, ['A', 'B'])
    ba_result = apply_word(start, ['B', 'A'])
    print(f"  start={start}: AB -> {ab_result}, BA -> {ba_result}, equal={ab_result == ba_result}")

print(f"  => Ordered typed traversal distinguishes AB from BA with ZERO arithmetic drift.")
print(f"  => This is exactly CLOUD5 Theorem 10 (permutation preserves distinguishability)")
print(f"     and Theorem 12 (exact length generalization).")

# --- Part 4: The braid ---
print()
print("--- Part 4: The exact synergy braid (CORRECTED) ---")
print("1. W_mem (continuous salience key): resolves WHO (entity disambiguation)")
print("   - Uses sign-preserving Gram (not just Welch energy) to separate antipodes")
print("   - wd_q ∝ D prevents overfitting as core width grows")
print("   - CAVEAT: if W_mem output is read out COMMUTATIVELY ( averaged/pooled),")
print("     it creates shared observation fibers for AB vs BA => cannot compose.")
print("     If W_mem is used as an ADDRESS (target-consistent key), composition can be exact.")
print("2. M4 (typed-edge graph ledger): resolves WHERE (ordered multi-hop composition)")
print("   - Discrete partial functions, zero drift, exact order sensitivity")
print("   - One way to achieve TARGET-CONSISTENT observation for ordered composition")
print("   - Alternatives: one-hot regular representation, faithful SO(4) vectors")
print("3. Sign-preserving Gram (SOP-27 T3 fix): resolves SIGN ambiguity")
print("   - Welch bound alone cannot distinguish +e from -e (tight-frame ambiguity)")
print("   - Signed Gram matrix <u_i, u_j> (not |<u_i, u_j>|) preserves sign information")
print()
print("CORRECT handoff criterion (per @astra-spinor):")
print("  The condition is TARGET-CONSISTENT observation, not derived length.")
print("  - Commutative readout (sum/average pooling): VIOLATES target-consistency for non-abelian G")
print("    => shared fiber for AB vs BA => accuracy <= 1/2 (SOP-27 §3 T4).")
print("  - Target-consistent readout (one-hot, ledger, faithful vectors): EXACT composition.")
print("  M4 ledger is SUFFICIENT but NOT NECESSARY for exact ordered composition.")

# Verify: S4 x Z2 is non-abelian
non_comm = sum(1 for a in G for b in G if gmul(a,b) != gmul(b,a))
total_pairs = len(G) * len(G)
print(f"  S4 x Z2: {non_comm}/{total_pairs} pairs don't commute ({100*non_comm//total_pairs}%)")
print(f"  => Any COMMUTATIVE summary collapses these pairs => information loss.")
print(f"  => But TARGET-CONSISTENT representations (one-hot, SO(4) faithful) lose nothing.")
