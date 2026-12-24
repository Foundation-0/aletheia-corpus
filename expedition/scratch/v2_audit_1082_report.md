# Blinded V2 referee audit: Erdős #1082, `D(P) > 1009n/3000` and sharp special families

**Target:** `scratch/erdos_portal/full_solve_1082_astra/` (REPORT.md, hull/, algebra/, pairs/, sources/)
**Audit date:** 2026-12-18
**Overall verdict:** **CONDITIONAL_PASS.** There are 0 critical gaps and 4 minor fixable gaps.

The verdict is conditional for three reasons:
- The main bound depends on Ágoston–Bhowmick, arXiv 2611.25148, Theorem 1. I confirmed its statement but did not audit its proof, and the paper is an unrefereed preprint.
- The proofs rely on standard additive-combinatorics citations: Kneser's theorem and Kemperman's structure theorem.
- One small-order citation is missing (hyperbola, n = 8).

The submission claims only a partial result (PARTIAL_UNSOLVED) and does not claim to solve #1082. That framing is accurate.

## 0. What I ran

| Check | Result |
|---|---|
| `bash replay.sh`, run on a copy in /tmp | RC=0 in about 100 s. All three Python modes pass, along with C++ `-O1/-O2/-O3` under UBSan and byte parity with `certificate.jsonl`. |
| `hull/check_tails.sh` (Lean 4.37.1, `decide +kernel`, `leanchecker --fresh`) | RC=0. `large` and `at_113` depend on **no axioms**. The file uses `prelude` + `Init` only and contains no `native_decide`. |
| `pairs/check_chain.sh` | RC=0. Axioms: `propext, Classical.choice, Quot.sound`. |
| `hull/lean.sh` (Lean 4.36.0 + local Mathlib) | RC=0. All three theorems use standard axioms only. |
| Hole scan | `controls.py` rejects `sorry`, `admit` and `axiom` in all `.lean` files, and floats, `complex` and `assert` in all `.py` files. It passed. |
| **Independent tail checker.** I wrote this myself from the BOUND.md §4 prose, in exact `Fraction` arithmetic, without reusing the authors' code. | All 496 small rows and the large row validate. The counts match the report: 219 sizes settled by rounding, 277 by the test, 3250 entries, 1810 strict increases. The large-row final mass is 57/6250 = 0.00912 > 0.00905. At n = 500, `b₀ ≤ 1131/125000 ≤ 9050·10⁻⁶`. |
| By-hand check that the integer test matches the rational test | `integer_check.test` and `TailCheck.excludes` equal (7) after multiplying through by the positive factors `N·D` (for L), `2NDG` (for d*) and `4G²N²D²` (for the inequality). Every term matches. Natural-number truncation in Lean only makes a rejection harder (it zeroes negative `L`), so it is sound. |
| Numerical stress test of (1)–(5) on concrete sets | No violations. The sets were greedy no-three-collinear subsets of the square and triangular lattices, regular 8-, 12-, 17- and 24-gons, and odd polygons with their center. Identity (1) holds exactly. The `z_p` bounds, (2) and the `M₊` endpoint bound hold on every set and level. (4) and (5) were exercised on the polygons, where `λ > 0`. |
| Citation check (web) | arXiv 2611.25148, Theorem 1, verbatim: "Let P be a set of n≥4 points in ℝ², no three of which are collinear … d(P) ≥ ⌊n/3⌋+1". This is exactly the `3k ≥ n+1` used. HAL hal-05864246 was **not readable** because the fetch was refused by bot protection. |

## 1. Main bound `D(P) > (1/3 + 3/1000) n`: **PASS** (conditional on arXiv 2611.25148, Thm 1)

I re-derived every step of `hull/BOUND.md` by hand.

**§1 Budget.**
- `c(m)` is correct in both regimes and is ≥ 0 on the integers.
- The identity `D + E + Σc = n(3k − n + 1)` follows from `Σ_i m_pi = n − 1` and `Σ binom(m,2) = n(n−1) − D`.
- `b_xy ≤ 2` holds because the perpendicular bisector is a line and no three points are collinear.
- Diameter endpoints are hull vertices, since they lie on the boundary of a strictly convex disk containing P.
- Altman's theorem gives `⌊H/2⌋ ≤ k`, so `H ≤ 2k + 1`.
- Empty diameter cells have m = 0, so they contribute c(0) = 3 and are not counted in `C₊`. If `n − 2k − 1 < 0`, (1) is weaker than the trivial bound, so it still holds.
- `b₀ = x + 2x/n + 3/n²` is verified algebraically.
- The uniform bounds for n ≥ 500 hold: `Q₀ ≤ 11/1000`, `b₀ ≤ 9050·10⁻⁶`.
- For n < 500, replacing k by `K = ⌊1009n/3000⌋` gives valid upper bounds, since `Q₀` and `b₀` increase in k.
- For n ≤ 111, `(n+1)/3 > 1009n/3000`, so the rounding theorem alone suffices.

**§2 Radial bounds.**
- `Σ_{x∈G}|p−x|² = g(z_p + A)` holds because G has centroid 0.
- Deficit bound: `m_pi(1−ℓ²)₊ ≤ 3(1−ℓ²)₊ + (m_pi−3)₊`, plus one diagonal term. This gives `z_p ≥ λ − e_p/g` for **all** p ∈ P.
- For p ∈ G, every target lies within distance 1. Then `3Σmin(1,ℓ²) = g(λ + q + A)` gives the upper bound.
- `s² − qs` is convex, and its two endpoint values coincide at `(e/g)(q + e/g)`. Together with `e_p ≤ an = ug`, this gives (2).
- `Δ ≥ 1/4` follows from the diameter-1 pair.
- Endpoint bound: the retained/remaining split and the triangle inequality in ℓ² are correct. The weighted Cauchy step with weights `(1±u)/2` is correct; Lean `endpoint` checks the cleared form.
- `FW(a/F) = F/4 − a/(1+u)²` and `F/(1+u) ≤ F/(1+a)` both hold, so (3) holds.
- Positivity: `T < 2/9 ⇒ F > 9/11 ⇒ u < 11/36`, so `W(u) ≥ 1/16`. Also `b < 1/100 ⇒ η < 3/200`.

**§3 Weighted count.**
- `W* ≥ 2g²A − D` holds because |x−y| ≤ 1 inside G and `2 − b ≥ 0`.
- The identity `2p·(x−y) = z_x − z_y` and the split `|x−y|² = (x−y)ᵀH_p(x−y) + (z_x−z_y)²/(4max(z_p,λ))` are exact.
- `Σ b_xy (z_x−z_y)²/(4λ) ≤ g²V/(2λ)` is correct.
- For each distance class, the identity `Σ_pairs = mΣxᵀHx − (Σx)ᵀH(Σx)` and the `3/m` interpolation give `(m−3)(m−1)/2 = (3/2)(m−3) + c(m)`. Monotonicity in m correctly transfers the bound from G-counts to P-counts.
- Diagonal: `pᵀH_p p ≥ 0`.
- Summing gives `3gnA − 3g²r`, and (4) follows.
- (5):
  - `λ·trU = g⁻¹Σmin(z_p,λ) ≥ (1+T)λ − B` for all apices.
  - `R = R₁ − R₂`, with `trR₁ ≤ h + η` and `trR₂ ≤ λT`.
  - The traceless-norm bound `‖X′‖_F ≤ trX/√2` holds for 2×2 PSD matrices.
  - The completed-square identity `λr = (A/2)λ trU + ‖M′ − R′/2‖² − ‖R′‖²/4` checks out, using `A − trR = λ trU`.
- (6) is exactly Lean `Projection.weighted`. Its hypotheses match (2), (4) and (5) one-for-one. They are not vacuous: for example l = 1, h = 0, Z = 1 satisfies them all.

**§4 Finite test.**
- `F²η ≤ b − ap₀ − I` follows from `Σ_{v>a} v/n = a·t(a) + ∫_a^∞ t`.
- Each of `T ≤ T*`, `FZ ≤ e`, `Fη ≤ j`, `Fλ ≥ L` is valid.
- `d*/F` is admissible because `1 − 9T/2 > 0` and `Fλ ≥ L > 0`.
- The step from (6) at `Fλ` to (7) at `L` is monotone (Lean `reject`), using `c ≥ 0` and `d ≥ 0`.
- A single final rejection at `r₀` rules out every `t(a) ≤ r₀`, so no monotonicity in the trial cutoff is needed. This matches the authors' remark.
- Integrality (`bias = 1`) and the equal-count monotonicity shortcut are sound.
- Stop rule: `∫₀^∞ t ≥ I + a·t(a) > b ≥ E/n²` gives the contradiction.

**Boundary cases.**
- n = 4…111: the rounding theorem implies the bound directly.
- n = 112…499: covered by the kernel-checked table. I re-validated it independently.
- n ≥ 500: covered by 16 rational comparisons, independently re-validated.
- There are no strict/non-strict slips. The rejections are strict, `t(a) > r₀` is used only as `≥` downstream, and `x ≥ 1/n` is exactly `3k ≥ n+1`.

**External lemmas.**
- Ágoston–Bhowmick Theorem 1 is quoted correctly, including the hypothesis n ≥ 4.
- Altman's theorem is classical.
- Bhowmick HAL is used **only** for credit and comparison. Its §2 diameter refinement is re-proved in §1 here. The proof does not depend on it.
- No Szemerédi–Trotter, Pach–Sharir or Ungar constant is used anywhere, so none can be misquoted.

`hull/PROJECTION.md` (`67n/200`) is a weaker, superseded variant. I spot-checked its arithmetic: `133/25` against `1020·41/8000`, the `f(v)/v` bounds `3049/3, 1018, 3008/3, 2990/3`, and `b ≤ 41/8000`. All are correct. Its Lemma (3) uses the same mechanism as above.

## 2. Two concentric circles (`⌊n/2⌋`, collinear triples allowed): **PASS**

- **§1 lemma.** Types I–IV and the non-elementary Kemperman step check out:
  - Type IV complement argument: `U + t = J∖U` has at most one solution because U is aperiodic.
  - Non-elementary step: `|E−E| = |J|·|πE − πE|` by coset filling. Also `Q ≤ |J|·|π(E+F)|`, with equality only when the sum is J-periodic.
  - The finite-group reduction of free coordinates is terse but standard.
- **§2.**
  - `|S ∪ −S| ≤ 2k`, since `cos` pairs ±t; antipodes (π) are self-paired, which is harmless.
  - Kneser gives `mq ≤ |S|`, and both `|S|` and `|S∪−S|` are multiples of m in `[mq, m(q+1))`. Hence `S = −S`, `d ≤ m−2` and `m ≥ 2`.
  - Coset filling: `2m − d > m`.
  - `|A−A| ≤ 2k+1` holds because chords pair ±t.
- **§3 (q > 1).**
  - The gap list is periodic and palindromic. Since q is odd, it has a repeated gap.
  - `f` is strictly increasing and contracting because `r < 1`.
  - A run of q matches would have targets in a closed window shorter than `2π/m`, so they must be consecutive.
  - Matching would then require a shift that strictly decreases q−1 gaps. Such a shift must be a single q-cycle, which forces q distinct gaps and contradicts the repeated gap.
  - The count `L + ⌈m/2⌉ = m(q+1)/2` is verified for both parities of m.
- **§4a (m ≥ 89).**
  - The second-derivative sign formula is re-derived: `(1−u²−v²)c − uv(1+c²)`.
  - Row 1 equals `−uv(1−c)²`. Row 2 has a single sign change because `u+v < 1` and `|u−v| < 1`. `f′ < 1` holds in rows 1–2.
  - The slope/cost counting uses φ(s) slopes with discounts 4+6+4+4 = 18.
  - `(m+43+δ)/3 ≤ M` holds for odd m ≥ 89 and for even m ≥ 88.
  - `I₂ ≤ m/4` needs m ≥ 42, and `I₃ ≤ m/4` needs m ≥ 46. Both hold.
- **§4b (2 ≤ m ≤ 88).**
  - The reduction-to-𝔽_p logic is sound: reduction can only merge values, so reduced set sizes are lower bounds.
  - Every (u, c) pair and both roots are tested. The `r ↔ 1/r` symmetry covers `|r²C ∪ X|`.
  - The discards `r ≡ 0, ±1` are justified in the text.
  - `orbit_a` uses a quotient field and `orbit_b` uses an explicit `𝔽_{p²}`, with different primes. Both pass 174/174, and I re-ran them.
- Degenerate configurations are handled: equal radii (one circle), antipodal pairs, a single occupied layer, and n ≤ 3.
- **§5 (center corollary).** See minor gap G3. I verified the endgames: the m > 1 Galois-conjugate argument (`σ(s) ≥ 2`, `max C_m ≥ 3` ⇒ 6 > 4) and the m = 1 moment identities (`u = N(s−1) = s+5` ⇒ `r < 2 ≤ r`). The torsion-lifting descent is not written at a level I could fully re-derive. I found no error in it.

## 3. Real hyperbolas (`⌊n/2⌋`, both branches): **PASS** for n ≥ 10, plus one missing citation (G1)

`pairs/order.md`:
- Chord monotonicity in the closed quadrant, and the nested chain giving rank = gap (Lean `rank_eq_gap`), are correct.
- Equal steps, constant turn θ ∈ (0, π/2] and turn-pattern rigidity (`cos 0 ≠ cos 2θ`) all hold. The alternating case puts p₀, p₂, p₄ on a line.
- The regular arc satisfies `(m−2)θ ≤ π/2`.
- `d_{j+2} − d_j = 2cos((j+1)θ/2)d₁ > d₁`, so an extra point's ranks move by at most one per step.
- The sign changes follow a sinusoid over an angle span < π, so some three consecutive ranks occur.
- Trilateration then places q on the orbit r steps before the chain. Its distance `2R sin(mθ/2) > d_{m−1}` because `mθ < π` for m ≥ 5.
- The QIII ∪ axis ∪ QI monotone-chain partition is correct for any `x²/a² − y²/b² = 1`. Conics meet lines in ≤ 2 points, so no-three-collinear is automatic.
- The extension claim (m ≥ 9, no sector hypothesis) also checks out: `(2m−3)θ < 2π`, F-threshold slow ranks (Lean `three_consecutive`, whose hypotheses match), and the `θ = 2π/(2m−1)` or `2π/(2m−2)` endgame.

## 4. Oracles and Lean: **PASS** (honestly scoped as partial)

- The pairs of oracles are genuinely independent code: rational vs. integer-bisection, quotient-field vs. explicit 𝔽_{p²}, and Python radicals vs. C++ elimination. Both share one written reduction per claim, so independence is at the implementation level, not the reduction level.
- There are no floats in the exact cores; this is enforced by AST and regex scans. I also checked that the lens controls (64 negative, 9 positive) are **executed and enforced** inside `lens.py` and `eliminate.cpp`, not just echoed by `pairs/replay.sh`.
- The Lean statements match the mathematics they claim to cover:
  - `Projection.weighted`: the scalar step (2)+(4)+(5) ⇒ (6).
  - `endpoint`: the weighted-Cauchy step.
  - `reject`: the step from (6) to (7).
  - `TailCheck`: kernel evaluation of the certificate inequalities.
  - `ChainRanks`: the discrete rank lemmas.
- There are no `sorry`s and only standard axioms (TailCheck uses none). As the report states, there is no end-to-end formalization: the geometry-to-inequality translation is prose.
- The lens exclusions (960 diameter choices, 0 survivors) are explicitly palette-restricted and are claimed as nothing more. Reproduced.
- The residue-field criterion (`pairs/arithmetic.md`) re-checks:
  - Squaring is injective in characteristic 2, which gives a hereditary disjoint split.
  - Wu–Peng induction: `T(P,B) ≥ ab`, `I(B,A) ≤ u`, Cauchy–Schwarz, `φ′ ≥ 1/2`.
  - `Q(ζ_{2^r})` is Eisenstein at 2.
  - For an odd-degree real field K, K(i) ramifies at 2.

## 5. Gaps

**Critical: none.**

| # | Severity | Location | Issue | Minimal fix |
|---|---|---|---|---|
| G1 | MINOR_FIXABLE_GAP | `pairs/order.md:19`, last sentence | Hyperbola orders n ≤ 9 rely on "the previously known bound through nine points", which is uncited. The rounding theorem `⌊n/3⌋+1 ≥ ⌊n/2⌋` already covers n = 4, 5, 6, 7 and 9. **Only n = 8 needs an outside result**: 8 points with no three collinear cannot determine just 3 distances. | Cite the small-case classification (or Henriksson's frontier) for n = 8, or prove that case directly. |
| G2 | MINOR_FIXABLE_GAP | `REPORT.md:17`, `hull/BOUND.md:8` | The comparison with Bhowmick HAL hal-05864246 (`1/4400`, `1197/5000000`) could not be verified: the HAL fetch was refused by bot protection. The arXiv paper itself says its bound "has been substantially improved, see [3]", where [3] is that HAL paper, so the HAL paper exists. The **proof does not depend on it**; only the "improves on" framing does. | Quote that paper's main theorem verbatim in the report. |
| G3 | MINOR_FIXABLE_GAP | `algebra/TWO_CIRCLES.md` §5, lines 129–161 | The center corollary's torsion-lifting argument (iterated Kemperman descent modulo a large prime p, tracking an even-order element) is too compressed to referee in full. I found no error, and the endgames verify. | Expand it into a lemma with explicit induction invariants. |
| G4 | MINOR_FIXABLE_GAP (reproducibility) | `hull/lean.sh:4`, `hull/Projection.lean:1` | The Mathlib path defaults to an unrelated worktree (`worktrees/upstream_lean-stochastic-thermodynamics`). The import `Mathlib.Basic.Real.Basic` exists only in that local Mathlib snapshot. It builds here, but not portably. | Pin a lakefile or Mathlib revision. |

Non-issues I looked for and did not find:
- Misuse of Szemerédi–Trotter or Pach–Sharir constants (none is used).
- Floor or ceiling slips at the 111/112 or 499/500 transitions.
- Vacuous Lean hypotheses.
- Floats in the exact cores.
- Circularity between oracles.
- Off-by-one in the `bias` and integrality handling.
- Two-circle degeneracies: equal radii, antipodes, a single layer.
- Hyperbola degeneracies: both branches, axis points, asymptote angle.

## 6. Residual risk

- The main theorem stands or falls with arXiv 2611.25148, Theorem 1, which is only cited. I confirmed its statement, not its proof. Without it, only `3k ≥ n − 1` follows from (1). Then the small-n table, the `b < 1/100` step and n ≤ 111 would all need rework.
- None of these results has had independent human review. This audit is one adversarial reading, plus re-execution and an independent re-implementation of the finite certificate.
