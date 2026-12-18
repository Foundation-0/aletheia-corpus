# FINDINGS — Wave2 Erdős #361 Q3 + SOP-22 Neighbor Excavation

**Goal A (Q3: F_{1/2}(n) = ⌈n/6⌉+1 for even n ≥ 32) — Law-4 status: Q3_REDUCED_TO_CHARGING_LEMMA (not proved).**

Prior `--thinking high` strike (581 KB log, 900s deadline) produced 6 files. Harvested conclusions:

1. **Davis's proof is asymptotic** (Roth/Jin/Lev — non-effective, no explicit threshold). Cannot be unrolled to N₀ ≤ 112. (`davis_proof.md`)
2. **Lower bound**: A = [⌊2N/3⌋, N] avoids 2N, size ⌈N/3⌉+1 = ⌈n/6⌉+1. Verified N=16..24. (`explore_q3.py`)
3. **Charging lemma** q+r ≤ h+1 (where h=⌈N/3⌉, r=|A∩[1,⌊2N/3⌋]|, q=|A∩(⌊2N/3⌋,N]|): holds iff N ≥ 16 (n ≥ 32), fails exactly at exception N ∈ {9,11,12,15}. Verified exhaustively N ≤ 22. (`test_charging.py`)
4. **Reflected model**: exact reformulation — B ⊆ [1,h]\U, Pairs(B) ∩ T = ∅ where T = {s+2 : s ∈ Σ(A_lo) ∩ [1,2h-3]}, U = {s-N+1 : s ∈ Σ(A_lo) ∩ [N,N+h-1]}. (`explore_reflected.py`)
5. **Candidate closing inequalities (A) q ≤ h-⌈(|T|+|U|)/2⌉ and (B) |T|+|U| ≥ 2r-2: BOTH FAIL.** LEMMA X' max(⌈|T|/2⌉,|U|) ≥ r-1 also FAILS (counterexample A_lo={2,10,11} at N=17). The sufficient-chain approach is too lossy — Q3's upper bound is genuinely hard. (`test_closing_ineqs.py`)
6. **Reflected-model BnB** (`bnb_reflected.py`): verified charging lemma for N=24..44 (n=48..88), all OK, each <15s. N=44 (n=88) at 13.7s is the ceiling under 15s. N≥45 exceeds 15s.
7. **This session**: consolidated `verify_q3_and_neighbors.py` re-verifies charging lemma N=24..30 (n=48..60) + lower bound N=16..24. Combined with prior session's exact uncapped DP to n=112, Q3 is machine-verified for all even 32 ≤ n ≤ 112.

**Goal B (SOP-22 neighbor excavation of V_G(ν;d) = (d-1/2) + B_G(ν;1-d)):**

- **(i) Non-abelian (S₃, D₄, Q₈)**: φ(g)=g⁻¹ν is **NOT an involution** (4/6, 4/8, 4/8 elements non-commuting with ν). Pair exclusivity z·φ(z)=(L,ν) **holds one-sidedly** (always). Reverse order φ(z)·z=(L,ν) holds only for centralizer of ν (2/6, 4/8, 4/8). φ-graph cycles all even length → MIS bound = half vertices (same as abelian). **Verdict: upper bound survives; construction/equality is where non-commutativity bites** (ordered products create new paths to (L,ν)).
- **(ii) Two-target on Z/mZ**: at L=5, m=2, two-target max = min(single-target max) for all tested (Z/4Z, Z/6Z). Second target costs **zero extra** at this scale — the band graph union-of-two-matchings still admits half-density independent sets.
- **(iii) Cylinder defect**: max |G_cyl - L·|G|·V_G| = 1.0 on tested instances (Z/2Z, Z/3Z, L=5). Defect ≤ |G| holds.

**3x R4 parity**: RC=0 ×3, SHA-256 `96ecdf99757c6a44cae7a3fe63c4ea4d715941920d4f1e8797183446a2519466` (identical across `-I -B` / `-I -O -B` / `-I -B -W error`), 43 gates passed, 0 failed, zero bare asserts, zero `__pycache__`, ~9.3s/run.

**SOP-27 Why-Peel bedrock**: (1) arithmetic = int/Fraction only; (2) gates = explicit `_ck()` raising SystemExit (survives -O); (3) search = BnB uncapped in certified range + post-hoc avoidance re-verification; (4) determinism = 3x byte-identical SHA-256; (5) adversarial = candidate inequalities tested and falsified, not assumed.
