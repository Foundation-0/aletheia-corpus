# Vector 1 Findings: Non-Exchangeable SDP Analysis for (7,30,75)

## Revision 3: 3-Tier Seidel Hierarchy and Sphere-vs-Cube Obstruction

Incorporates coordinator's unified structural principle directions and
adversarial verification corrections.

---

## CONFIRMED Results (Independently Verified)

### Parameter Resolution

**(7, 30, 75) = (angle_denom=7, dimension=30, n=75)**

Cauchy-Schwarz: mult(-7) ≤ n(n-1)/(λ²+n-1) = 5550/123 = 45.
Rank constraint: mult(-7) ≥ n-d. Therefore d ≥ 30.
Brief's d=20 is spectrally IMPOSSIBLE. d=30 forces mult(-7)=45 exactly.

### 3-Tier Seidel Hierarchy (NEW Framework)

**Tier 1 (CS bound -- SPECTRAL):** mult(-7) ≤ 45, d ≥ 30.

**Tier 2 (tr(S³) mod 4 -- ARITHMETIC):** tr(S³) = n(n-1)(n-2) - 12T⁻.
For n≡3 (mod 4): tr(S³) ≡ 2 (mod 4). Universal for all Seidel matrices.

**Tier 3 (entrywise M ≡ 3J mod 4 -- ENTRYWISE):** q_ij even for all i≠j.
Depends on actual matrix entries, not just spectrum. Margin 630 = 2×315.

### Candidate Spectra at Each Tier

**REFUTED at Tier 2:** (x+7)⁴⁵(x²-21x+109)¹⁵
- tr(S³) = 20475 ≡ 3 (mod 4). Fails universal law.

**PASSES Tiers 1-2, falls to Tier 3:** (-7)⁴⁵, 9⁹, 11²⁰, 14¹
- tr(S) = 45(-7) + 9(9) + 20(11) + 1(14) = -315+81+220+14 = 0 ✓
- tr(S²) = 45(49) + 9(81) + 20(121) + 1(196) = 2205+729+2420+196 = 5550 ✓
- tr(S³) = 45(-343) + 9(729) + 20(1331) + 1(2744) = 20490 ≡ 2 (mod 4) ✓
- T⁻ = (405150-20490)/12 = 32055 (integral) ✓
- Sum of positive eigenvalues = 81+220+14 = 315, margin = 2×315 = 630
- Falls ONLY to Tier 3 (entrywise mod-4 condition on actual matrix)

### Sphere-vs-Cube Obstruction (NEW -- PROVED)

For any real S' with S'_ii=0, |S'_ij|≤1:
  tr(S'²) = sum_{i≠j} (S'_ij)² ≤ n(n-1) = 5550.
Equality iff |S'_ij|=1 for all i≠j, i.e., S'_ij = ±1.

**Consequence:** No single continuous matrix in [-1,1] can be non-integral
while preserving tr(S'²)=5550. The single-matrix witness approach (Revision
1's S'=1/2) is PROVABLY IMPOSSIBLE. Real-SDP blindness must be demonstrated
via pseudo-expectation / Terwilliger moment matrices where E[S_ij²]=1
without forcing individual S_ij=±1.

### 4-Anchor Gram Determinants (Adjudicated)

{2048, 2112, 2160}/2401 are 4-anchor (4x4) dets at angle 1/7.
All 64 sign patterns yield exactly these values with counts {8, 48, 8}.
3-anchor (3x3) formula gives {320, 324}/343. Brief mislabeled anchor order.

### Prior Denominator Analysis

All three prior SDP denominators divisible by 7⁵ = 16807.
45395707 = 7⁵ × 2701 = 7⁵ × C(74,2). Links to triangle counts.

---

## Target 1A: 3-Tier Seidel Hierarchy -- PARTIAL

**PROVED:**
- 3-tier obstruction framework (CS → tr(S³) mod 4 → entrywise mod-4)
- Sphere-vs-cube obstruction (single-matrix witness impossible)
- Passing spectrum (-7)⁴⁵, 9⁹, 11²⁰, 14¹ identified
- tr(S³) ≡ 2 mod 4 universal law for n≡3 mod 4

**NOT constructed:**
- Explicit pseudo-expectation / moment matrix witness at n=75
- Formal proof that Tier 3 is jointly infeasible with Tiers 1-2

**Verdict: PARTIAL.** Structural framework complete; explicit moment
matrix witness remains open.

---

## Target 1B: 4th-Clause Test via F_PP(z) -- PARTIAL

**Witness pair:** Self-dual rank-1 even-weight biextension F_PP(z) at c=1
(ε=+1), comparing β=1 vs β=2.

**Shared (Clauses 1-3):** rank-1 graded pieces, zero torsion, trivial
real signature, depth=1, same quadratic form.

**Separating (Clause 4):** z = -βc²/2.
- β=1: z=-1/2, v₂(z)=-1, z ∉ Z_2 (OBSTRUCTED)
- β=2: z=-1, v₂(z)=0, z ∈ Z_2 (NOT obstructed)

**Computed 2-adic valuations:**
- β=1,c=1: v₂(βc²)=0, v₂(z)=-1, z∉Z_2
- β=2,c=1: v₂(βc²)=1, v₂(z)=0, z∈Z_2
- β=1,c=2: v₂(βc²)=2, v₂(z)=1, z∈Z_2
- β=3,c=1: v₂(βc²)=0, v₂(z)=-1, z∉Z_2

**NOT formally verified:** Clause 1-3 invariant equivalence (requires
defining the biextension category and computing depth/Tor/signature
explicitly).

**Verdict: PARTIAL.** Concrete valuations computed; full Clause 1-3
equivalence proof remains open.

---

## Files

- `vector1_nonexch_sdp.py` -- Revision 3, standalone exact-Q module
  (pure int/Fraction, zero floats, zero assert, zero / operator, AST-clean)
- `VECTOR1_FINDINGS.md` -- This document (Revision 3)
