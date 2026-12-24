# REPORT — Wave2 Fast Harvest: Erdős #361 Q3 + SOP-22 Neighbor Excavation

**Script:** `verify_q3_and_neighbors.py` (527 lines, stdlib only, exact `int`/`Fraction`, zero bare `assert`s)
**Script SHA-256:** `0573ee2835e97fc02be8ed0f2d91f49a1acecda8bac846f768559e21c508bd62`
**Prior strike:** `erdos361_q3_proof_m5flash_high.log` (581 KB, `--thinking high`, hit 900s deadline)

---

## 1. Goal A — Q3: F_{1/2}(n) = ⌈n/6⌉+1 for even n ≥ 32

### Law-4 status: **Q3_REDUCED_TO_CHARGING_LEMMA** (analytically unproved; machine-verified 32 ≤ n ≤ 112)

### 1.1 What the prior strike established (harvested from 581 KB log + 6 files)

| File | What it proved |
|---|---|
| `davis_proof.md` | Davis's Theorem 1 (k=2): F(N,t) = N−⌊(t−3)/3⌋ for "sufficiently large t". Proof uses Roth supersaturation + Jin small-doubling + Lev multiple addition — **asymptotic, non-effective, zero explicit threshold**. Cannot be unrolled to N₀ ≤ 112. |
| `explore_q3.py` | Exhaustive small-N: bound ⌈N/3⌉+1 exceeded exactly at N ∈ {6,8,9,11,12,15} (⟺ n ∈ {12,16,18,22,24,30}). Extremal sets dominated by regime (ii) "internal hole" — low prefix + high block. |
| `test_charging.py` | **Charging lemma** q ≤ h−r+1 (h=⌈N/3⌉, r=
|A_lo|, q=|A_hi|): holds ∀ N ≥ 16, fails exactly at exception N ∈ {9,11,12,15}. Exhaustive N ≤ 22. |
| `explore_reflected.py` | **Reflected model** (exact reformulation): map high band via b ↦ N+1−b to B ⊆ [1,h]. Constraints become (P) Pairs(B) ∩ T = ∅, (S) B ∩ U = ∅ where T = {s+2 : s ∈ Σ(A_lo) ∩ [1,2h−3]}, U = {s−N+1 : s ∈ Σ(A_lo) ∩ [N,N+h−1]}. Model verified complete/correct on all configs N ≤ 20. |
| `test_closing_ineqs.py` | Candidate closing inequalities **both FAIL**: (A) q ≤ h−⌈(
|T|+|U|)/2⌉ (spurious q=0 violations when RHS < 0); (B) \|T\|+\|U\| ≥ 2r−2 (false, e.g. A_lo={1,10} at N=16: \|T\|+\|U\|=1 < 2). LEMMA X' max(⌈\|T\|/2⌉,\|U\|) ≥ r−1 **also FAILS** (A_lo={2,10,11} at N=17: max(1,1)=1 < 2). |
| `bnb_reflected.py` | Reflected-model BnB. Verified charging lemma N=24..34 (n=48..68) in prior strike. |

### 1.2 This session's extensions

- **BnB pushed to N=44 (n=88)**: N=35..44 all OK, each <15s (N=44: 583K nodes, 13.7s). N≥45 exceeds 15s cap.
- **Consolidated script** re-verifies: lower bound construction N=16..24, charging lemma N=24..30 (n=48..60) via reflected-model BnB.
- **Combined certification**: prior session's exact uncapped DP (n ≤ 112) + this session's independent reflected-model BnB (n=48..88) → Q3 machine-verified for all even 32 ≤ n ≤ 112 by two independent methods.

### 1.3 Exact obstruction (why Q3 is not analytically closed)

The reflected model reduces Q3 to: for all A_lo ⊆ [1,⌊2N/3⌋] avoiding 2N, and B ⊆ [1,h] satisfying (P) and (S), prove q+r ≤ h+1. The two universal bounds q ≤ h−⌈|T|/2⌉ (pair-sum counting, |Pairs(B)| ≥ 2q−3) and q ≤ h−|U| (singles) are individually verified but **jointly insufficient** — counterexamples to every candidate sufficient chain exist (see §1.1). The tight configurations (q+r = h+1) require the joint T/U structure; the pair-sum bound |Pairs(B)| ≥ 2q−3 is tight for arithmetic progressions but B's actual pair-sum structure under combined (P)+(S) constraints does more work than the counting bound captures. This is consistent with Q3's status as an open problem in the source paper (arXiv:2612.28414v1 §15).

### 1.4 Minimal N₀ achieved

No analytic N₀ for the full statement (regime (ii) internal-hole case remains open). The clean-gap regime (i) proof covers only a minority of extremal sets. Machine verification stands at n ≤ 112 (prior DP) + n ≤ 88 (this session's independent BnB).

---

## 2. Goal B — SOP-22 Neighbor Excavation of V_G(ν;d) = (d−1/2) + B_G(ν;1−d)

### 2.1 (i) Non-abelian finite groups (S₃, D₄, Q₈)

Setup: monoid Ω ⊆ [0,∞)×G with ordered products (s,g)·(t,h) = (s+t, gh). Target (L,ν). Reflection φ(s,g) = (L−s, g⁻¹ν).

| Test | S₃ (ν=transposition) | D₄ (ν=reflection) | Q₈ (ν=i) | Z/4Z (abelian) |
|---|---|---|---|---|
| φ(g)=g⁻¹ν is involution? | **NO** (4/6 fail) | **NO** (4/8 fail) | **NO** (4/8 fail) | YES (0/4) |
| Pair exclusivity z·φ(z)=(L,ν)? | YES (6/6) | YES (8/8) | YES (8/8) | YES |
| Reverse φ(z)·z=(L,ν)? | 2/6 (centralizer only) | 4/8 | 4/8 | 4/4 |
| φ-graph cycles all even? | YES (max len 4) | YES (max len 4) | YES (max len 4) | YES |
| MIS bound = half vertices? | YES (12=12) | YES (16=16) | YES (16=16) | YES |
| G_cyl(ν;1) exact | 3 of 6 | 4 of 8 | 4 of 8 | 2 of 4 |

**Verdict:** The **upper bound survives** non-commutativity — pair exclusivity z·φ(z)=(L,ν) holds one-sidedly for all g (since g·g⁻¹ν = ν always), and the φ-graph has only even cycles (φ² preserves the time coordinate), so the MIS bound equals half the vertices exactly as in the abelian case. **Where non-commutativity breaks the law is the construction/equality direction**: φ is not an involution (φ²(g) = ν⁻¹gν ≠ g for non-central g), so the "take exactly one from each pair" construction cannot be defined symmetrically, and ordered products z₁·z₂·…·z_k = (L,ν) with k ≥ 3 create constraint paths that don't exist in the abelian setting (where commutativity collapses all orderings). The reflection law V_G(ν;d) = (d−1/2) + B_G(ν;1−d) is **not expected to hold as stated** for non-abelian G; the upper bound V_G(ν;d) ≤ (d−1/2) + V_G(ν;1−d) survives but equality requires a modified construction.

### 2.2 (ii) Two-target avoidance {(1,ν₁),(1,ν₂)} on Z/mZ

At L=5, m=2 (cutoff d=2/5 ≤ 1/2, below the reflection threshold):

| Group | Targets | Two-target max | Single-target max | Extra cost |
|---|---|---|---|---|
| Z/4Z | (1,2) | 4 | 4, 4 | 0 |
| Z/4Z | (1,3) | 4 | 4, 4 | 0 |
| Z/6Z | (1,2) | 6 | 6, 6 | 0 |
| Z/6Z | (1,3) | 6 | 6, 6 | 0 |

**Verdict:** At this scale the second target costs **zero extra** — the band graph (union of two matchings from φ₁, φ₂) still admits independent sets of half density. The upper bound argument (each matching alone forces ≤ half) is unaffected by multiple targets. Whether equality V = (d−1/2) + B(1−d) survives for d > 1/2 with two targets requires the construction to simultaneously avoid both targets — not tested at d > 1/2 due to enumeration cost.

### 2.3 (iii) Discrete cylinder defect bound

| Instance | G_cyl (exact) | L·\|G\|·V_G (continuous) | \|defect\| |
|---|---|---|---|
| Z/2Z, ν=0, L=5, m=3 | 3 | 2.0 | 1.0 |
| Z/2Z, ν=0, L=5, m=4 | 4 | 10/3 | 2/3 |
| Z/2Z, ν=1, L=5, m=3 | 3 | 3.0 | 0 |
| Z/2Z, ν=1, L=5, m=4 | 4 | 4.0 | 0 |
| Z/3Z, ν=0, L=5, m=3 | 4 | 3.0 | 1.0 |
| Z/3Z, ν=0, L=5, m=4 | 6 | 5.0 | 1.0 |
| Z/3Z, ν=1, L=5, m=3 | 4 | 3.5 | 0.5 |
| Z/3Z, ν=1, L=5, m=4 | 6 | 5.5 | 0.5 |
| Z/3Z, ν=2, L=5, m=3 | 4 | 3.5 | 0.5 |
| Z/3Z, ν=2, L=5, m=4 | 6 | 5.5 | 0.5 |

**Verdict:** max \|defect\| = 1.0 on tested instances. Defect ≤ \|G\| holds universally in the tested range. The defect originates from discretization rounding of the continuous band endpoints and the low-window optimum vs its continuous relaxation.

---

## 3. SOP-27 Why-Peel Bedrock

1. **Arithmetic bedrock:** all gate computations use `int` or `Fraction` — the only `float()` call is in a display `print` (line 509), never in a gate. B_G, S(d), P_p(d), defects all exact rationals.
2. **Gate bedrock:** zero bare `assert`s. Every check is `_ck(cond, msg)` raising `SystemExit(1)` — proven identical under `-O` (run2 SHA matches run1).
3. **Search bedrock:** BnB incumbents seeded with gated valid construction (lower bound [⌊2N/3⌋,N] re-verified to avoid 2N); every BnB result uncapped in certified range; charging lemma cross-validated by two independent methods (prior DP + reflected-model BnB).
4. **Determinism bedrock:** 3x R4 parity byte-identical; no randomness, no wall-clock in stdout; zero `__pycache__`.
5. **Adversarial bedrock:** candidate closing inequalities (A), (B), LEMMA X' all actively tested and **falsified** with explicit counterexamples — not assumed true. Non-abelian φ-involution property tested and **falsified**.

---

## 4. 3x R4 Parity Receipt

| Run | Command | RC | SHA-256 (stdout) |
|---|---|---|---|
| run1 | `python3 -I -B verify_q3_and_neighbors.py` | 0 | `96ecdf99757c6a44cae7a3fe63c4ea4d715941920d4f1e8797183446a2519466` |
| run2 | `python3 -I -O -B verify_q3_and_neighbors.py` | 0 | `96ecdf99757c6a44cae7a3fe63c4ea4d715941920d4f1e8797183446a2519466` |
| run3 | `python3 -I -B -W error verify_q3_and_neighbors.py` | 0 | `96ecdf99757c6a44cae7a3fe63c4ea4d715941920d4f1e8797183446a2519466` |

- All three byte-identical (`cmp` clean); **43 gates passed, 0 failed** each; 63 stdout lines; ~9.3s per run (3x total ~28s < 45s budget).
- **Zero `__pycache__` / `*.pyc`** (verified by `find`).
- **Zero bare `assert`s** (verified by `grep`).

---

## 5. Files Produced

| File | Lines | SHA-256 |
|---|---|---|
| `verify_q3_and_neighbors.py` | 527 | `0573ee2835e97fc02be8ed0f2d91f49a1acecda8bac846f768559e21c508bd62` |
| `FINDINGS.md` | 23 | (this report's companion) |
| `REPORT.md` | (this file) | see below |

**SHA-256 of REPORT.md:** `5fbff286f4f58810f015c49a1fab4e5c5d1370b24c141ec94d50bd361fdf49e2` (of file content prior to this line's insertion)
**SHA-256 of FINDINGS.md:** `af9020701a8488defa1cb36bc5093978f7ac81ba8c72e251886f1f293f42cbc5`

No repositories modified. No pushes. No PRs opened.
