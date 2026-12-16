# Portal excavation: `1337isnot1337/solved-conjectures`, 14–16 December 2026 wave

**Date:** 2026-12-16. Read-only HTTPS clone (`--depth 150 --no-single-branch`), removed after the run.
**Verifier:** `verify_1337_dec16_wave.py`, 41/41 exact checks. `CERT_SHA256 6b611c13a7ed7dab2704506cc4df55d5b60bbff3343d3e2d544668e2b94ff77a`.
**Parity:** identical output and certificate under `-I -B`, `-I -O -B` and `-I -B -W error`. `aletheia audit-check` PASS (R4 1/1, PYCACHE=0, bare asserts 0).

## Phase 1: what landed

* There are **159 commits on `main`** since 2026-12-14 and 179 on `research`. 23 PRs are open; none touches the five target folders.
* The busiest results folders are `chvatal-toughness` (232 file touches), `feldheim-weighted-tail` (78) and the `hajdu-sarkozy` pair (71+52).

| Commit | Result | Read in full | Verdict |
|---|---|---|---|
| `0f77022` | trifference: weighted fourth moment (1) ≤ 9(2+2t)^n A², signed triples (4) ≤ 5M(9/2)^{n/4}, transfer to the GDLL polynomial (5), (6) | README, MOMENT, REVIEW, check.py, check_transfer.py | No gap found. Sharpened below (A). |
| `7ab4f7d` (#2553) | Shannon capacity: promise reduction, product-test limits, finite LP criterion | all 7 notes | No gap found. Exact quantification below (B). |
| `29b87bb` | Černý bound (n−1)² for connected transposition/3-cycle families plus one singular letter | README, TWO-POSITIONS, ROUTING-AUDIT, checker, research HANDOFF | No gap found. The bound is **not sharp for n ≥ 4** (C). |
| `4930a2a` (#2548) | edge decks: 12 path orders, Laplacian multiplicity ≥ 3, symmetry bounds | README, CORE, REDUCTION, RESOLVENT, SLOTS, AUDIT | The sign-character step reproduces (D). No strike. |
| `b4ba3a9` (#2495) | abelian planar difference sets: noncyclic multiplier orders ≤ X^{3/5+o(1)} | README plus the splitting argument only | Listed. No strike. |
| `dadaaae` (#2571) | **repository housekeeping**: 1,346 files, −386,669 lines moved to a release | diff stat, HISTORY | Not mathematics. Excluded from the strikes. |

## Phase 2: Turn-0 interpositions

The output is in `interpositions.json`. Pillar hits were 1/7 (trifference), 3/7 (Shannon), 1/7 (Černý) and 2/7 (edge decks). All four carry `law5_guard=TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`. No retrieved node supplied a ready operator, so every finding below comes from new exact computation.

## Phase 3, Strike A: the trifference fourth-moment operator against Delsarte/Krawtchouk

**A1. Sharpened row lemma (N1, constant only).** Let C be trifferent and ρ ≤ 1/2. Then for every x in C:

  Σ_{y≠x} ρ^{d(x,y)} ≤ 2ρ,

and this is tight. The reason is that every distance is at least 1, so ρ^d = 2^{−d}(2ρ)^d ≤ 2ρ·2^{−d}. Then the upstream box bound Σ 2^{−d} ≤ 1 applies. Equality holds when two neighbours sit at distance 1 in the same coordinate. The verifier confirms the exact maximum 2ρ for ρ ∈ {1/2, 1/3, 1/5, 1/7} on all 4,879 codes with n ≤ 3, the tetracode and its extension.

With ρ = (1−t)/(1+t), substituting into upstream step (3) gives:

  E_I[4^{|I|} Σ_v |R_v|²] ≤ 2(1+2ρ)(2+2t)^n A²   (instead of 4(2+2t)^n A²),
  Σ_v t^{|v|}|S(v)|⁴ ≤ ( √(2+4ρ) + ((1+3t)/(2+2t))^{n/2} )² A² (2+2t)^n.

* The constant 9 becomes ≤ (1+√(2+4ρ))² for every n, and tends to 2+4ρ as n grows. At t = 1/2 that limit is 10/3. At t = 1/3 there is no gain, because ρ = 1/2 there.
* In (4), the constant 5 becomes 219/50 for every n. As n grows the factor in front of M(9/2)^{n/4} tends to (40/3)^{1/4} ≈ 1.911; the upstream proof gives 36^{1/4} ≈ 2.449.
* The exponent is unchanged.
* Exact checks: the averaged-energy step, the sharpened moment bound at t ∈ {1/3, 1/2, 1} (2,766 codes, two weight systems each), an independent MacWilliams–Krawtchouk route that matches the direct moment exactly, and exhaustive ±1 signed-triple maxima.
* The largest observed ratio LHS/((2+2t)^n A²) is 55/18 at t = 1/2, attained by the n=1 full code. So the best possible constant lies in [55/18, 10/3+o(1)].

**A2. Delsarte + averaged-box LP (N0).** The repo's row bound, averaged over x, is the linear constraint Σ_{i≥1} A_i 2^{−i} ≤ 1 on the distance distribution. Added to the Delsarte LP on H(n,3), with exact primal and dual certificates, it gives:

  T(5) ≤ 12, T(6) ≤ 18, T(7) ≤ 26, T(8) ≤ 38, T(9) ≤ 56, T(10) ≤ 82, T(11) ≤ 118, T(12) ≤ 174.

The elementary box bound 2(3/2)^n gives 15, 22, 34, 51, 76, 115, 172, 259. The recursive box constraints never bind.

* **Wall (exact obstruction):** the distribution A_i = (M−1)·C(n,i)·2^i/(3^n−1), with M = 1+(3^n−1)/(2^n−1), satisfies every constraint. So pair-distance LPs, including the gfq-codes Delsarte machinery, are stuck at rate 3/2 and can gain only a constant factor. LP/(3/2)^n falls from 1.29 to 1.14 between n = 14 and n = 24.
* The q-hash analogue uses π = (q−2)/(q−1) and Σ A_i π^i ≤ q−2. It is certified for q = 4, 5, 7 and n ≤ 8, and also gains only a constant factor.
* Bhandari–Khetan (polynomial factor) and GDLL (exponential) are asymptotically stronger. I did not check the small-n literature values.

**A3. Where the operator stops (exact obstructions, N1 within the stated scope).**
* **A 6th-moment route needs B₃, and B₃ fails.** The maximum trifferent code {000, 011, 102, 121, 212, 220} satisfies x₀+x₄+x₅ = x₁+x₂+x₃ in (F₂²)³. There are 360 such collisions across all length-3 codes, while the tetracode happens to satisfy B₃ (84 distinct triple sums). Higher moments therefore cannot reuse the Sidon step.
* **q ≥ 4 transfer.** The GDLL parity identity counts pairwise disagreements modulo m. Rainbow detection needs a minimum modulus m(q) = 2, 4, 7, 8, 8, 17, 17 for q = 3..9.
  * The Smith form of J−I over ℤ is diag(1,…,1,q−1), so the smallest group carrying such a pairing has order m^q/gcd(q−1,m) = 4, 256, 16807, … .
  * For q = 4, an exhaustive search finds no symmetric Gram matrix mod 2 or mod 3 (1,024 + 59,049 tested, any diagonal) that detects 4-rainbows.
  * The rank lemma (2) also needs every third word to be rainbow with an edge, and that fails for q ≥ 4.
  * The row lemma does generalise, tightly: Σ_{y≠x} ρ^d ≤ (q−1)ρ.

## Phase 3, Strike B: Shannon capacity and Černý against quotient-LP

**B1. Černý (29b87bb): exact extremal witnesses (N1).** I computed the exact maximum reset threshold over the whole class: a minimal connected transposition/3-cycle family plus any singular letter. Removing letters never shortens the reset word, so this suffices. Breadth-first search was run over every S_n-orbit of families against every singular letter.

| n | orbits | labelled families (upstream count) | max reset | n(n+1)/2−2 | (n−1)² |
|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 5 (5) | 4 | 4 | 4 |
| 4 | 5 | 64 (64) | 8 | 8 | 9 |
| 5 | 14 | 1045 (1045) | 13 | 13 | 16 |
| 6 | 54 | 22896 (—) | 19 | 19 | 25 |

* Every automaton in the class synchronises.
* **Witness family:** path transpositions plus the idempotent that merges an end vertex into its neighbour. Its reset threshold is exactly n(n+1)/2 − 2 for n = 3..14 by breadth-first search. The verifier also replays the explicit word c·∏_{r=1}^{n−2}(s₀ s_r s_{r−1} ⋯ s₁ c), where s_j = (j j+1), for n ≤ 12.
* At n = 6, singular letters of rank below n−1 never reach the top four threshold values.
* **Conclusion:** (n−1)² is tight only at n = 3. **Conjecture:** the class maximum is n(n+1)/2 − 2.
* **Research-branch HANDOFF (unreviewed; an (n−1)-cycle, the transposition (∞ 0), any c):** the maxima are 4, 8, 14, 19, 25 for n = 3..7. This covers all ranks for n ≤ 7, rank n−1 at n = 8 gives 30 in exploration, and every value is ≤ (n−1)². This is small-n support for the claimed rank-(n−1) argument and for its open general-rank gap.
* The quotient-LP potentials from `quotient-lp-bounds` were not needed: exhaustive search on the orbit quotient is already exact at these sizes. I make no claim of a sharper bound from LP or Schur-complement techniques here.

**B2. Shannon (7ab4f7d) (N0 reproductions, plus one exact quantification).**
* Reproduced: the telescoping identity (2) symbolically for k ≤ 8; α(C₅) = 2 and α(C₅²) = 5; P = 5/2 (LP certificate) for C₅ and C₅∨K₁; universal-vertex invariance on five test graphs; the weighted complement Y ≅ C̄₅ with α(Y⊠C₅) = 5; and the Lovász umbrella, which certifies ϑ(C₅) ≤ √5 < 5/2.
* **Exact effectivity of the INITIAL-POWERS reduction** (G = E₂, a = 1, b = 2): the minimal C is 17. The first s meeting **every** stated integer condition is **s\* = 1,055,985**, and the final rational check fails at s\*−1. That instance has log₂N of bit-length 1,056,023, so N ≈ 2^{2^{1,056,022}}, with h(N) ≈ 2^{1,055,982} promised powers. C = 17 is the best choice: C = 18, 19, 20 need s = 1,075,069, 1,102,999 and 1,137,895.
* The quotient-LP and Schur-complement techniques give **no sharper finite bound** on the Shannon side; this negative result is N0. The results there are existential and asymptotic, and the finite LP s_m is too large to enumerate even at m = 5 for C₅.

## Phase 4, D: edge decks (N0)

The three signed rules force F = λ·sgn: reversal-invariant, anti-invariant under rotation and under an adjacent swap. The 24×24 rational system has a one-dimensional nullspace, which gives 12 undirected orders split 6+6.

## SOP-27 Why-Peel

**Černý sharpness (B1).**
* L0: In this class the reset maximum is n(n+1)/2 − 2, not (n−1)².
* L1: The proof pays the worst-case routing cost 2r+1 in every round.
* L2: 2r is sharp only for an arbitrary occupied set, but after a compression the image is structured: the hole sits next to the merge pair.
* L3: On the extremal path, round r costs r+2 letters (r+1 swaps plus c), not 2r+1.
* L4: Taken together over the rounds, the cost is 1+Σ(r+2) = n(n+1)/2 − 2.
* L5: To prove the sharper upper bound one needs an amortised routing potential that tracks where the images actually sit, instead of a bound uniform over occupied sets.

**Trifference constant (A1).**
* L0: The constant 9 drops to 2+4ρ (+o(1)).
* L1: The collision term used Σ 2^{−d} ≤ 1 and threw away the factor (2ρ)^d.
* L2: d ≥ 1 always, and the box lemma is tight only at distance 1.
* L3: The row bound enters linearly as 2(1+row).
* L4: The exponent does not move, because the per-projection rank term 2^{k+1} is tight (Mergen-type matching).
* L5: The real bottleneck is the F₂-rank 2^k of (J−I)^{⊗k}. Any exponential gain must come from averaging over projections, which is open.

## LPI-95 neighbour excavation

* **U-1, generalise.**
  * Černý: allowing 4-cycles (the HANDOFF class) gives 14 > 13 at n = 5, so the extremal value depends on the class.
  * Trifference: the row lemma lifts to q-hash; the Fourier embedding does not (A3).
* **U-2, specialise.** Trees of transpositions with paths and caterpillars are among the extremal families at n = 5, 6. Linear trifferent codes were not examined.
* **U-3, dual.** The pair-LP wall (A2) is the dual statement of A1's limits: no pair-distance certificate beats rate 3/2.
* **U-4, higher moment.** The B₃ witness (A3) blocks a sixth-moment Sidon route at n = 3.
* **U-5, transfer.** The improved constant carries to (5) and (6), giving 219/50 instead of 5. The exponent is unchanged.

## Law-4 novelty tags

* **N1:**
  * B1, Černý extremal table and path family: not found in the upstream review's search. I ran no external literature search.
  * A1, sharpened constants.
  * A3, scoped obstructions.
  * B2, s\* quantification (minor).
* **N0:** A2, the q-hash LP, the B2 reproductions and D1.
* **N2:** none claimed.

## Candidate upstream contributions (logged only; no PR opened)

1. **`results/cerny-two-positions`:** a sharpness note.
   * The exact class maxima 4/8/13/19 for n = 3..6, the path plus end-merge family reaching n(n+1)/2 − 2 (breadth-first search, n ≤ 14), and the conjecture.
   * Small-n computational support for `research/cerny-conjecture/HANDOFF.md`.
   * This would answer the README's "no claim of sharpness".
2. **`results/trifference/MOMENT.md`:** the two-line row-lemma refinement Σ_{y≠x} ρ^d ≤ 2ρ.
   * It improves (1) to (√(2+4ρ)+((1+3t)/(2+2t))^{n/2})² and (4), (5), (6) from 5 to 219/50.
   * It would also carry the sixth-moment B₃ obstruction witness.
3. A minor footnote for `results/shannon-capacity/INITIAL-POWERS.md`: the explicit first admissible s\* = 1,055,985.

## Limits

* Every finite statement is certified only on the stated ranges.
* The Černý conjecture n(n+1)/2 − 2 is proved by exhaustive search for n ≤ 6 only. For n ≤ 14 only the lower bound is shown, by the path family.
* The A1 inequalities are proved in writing above. The verifier checks the instances.
* Exploration scripts live in `explore/`. They are not part of the certificate.
