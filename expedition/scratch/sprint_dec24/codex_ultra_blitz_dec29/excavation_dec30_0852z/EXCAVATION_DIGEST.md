# Excavation Digest — continuum#102 (d5c6033c), solved-conjectures #3910–#3914, gln#150

Read-only `gh` fetch, 2026-12-30. Zero GitHub writes. All facts below are quoted or paraphrased from the fetched records; no speculation.

## 1. Foundation-0/continuum #102 — third bounce (edd114cc..d5c6033c)

PR: https://github.com/Foundation-0/continuum/pull/102 — "Entropic Madelung follow-up: curvature walls fail beyond spherical symmetry; a clock wall gives charged black holes a healthy, regular interior" (OPEN, living draft).
Commit: https://github.com/Foundation-0/continuum/commit/d5c6033cc9e9f418895ff81be2364c0b10e4629d

Commits in range edd114cc..d5c6033c (3):
- `63b0e16c` "Third bounce check: say what the momentum error is divided by, before the counting runs"
- `e9f0baca` "Third bounce check: outcome of the first attempt, and what the second one changes"
- `d5c6033c` "Third bounce: one case counts and passes all seven predictions of #106"

Files in d5c6033c: adds `THIRD_BOUNCE_CHECK.md` (+64), `verify_third_bounce.py` (+296); modifies CI workflow + `CHARGE_AND_SPIN.md`, `CLOCK_WALL.md`, `QUIET_STRETCH_SPIN.md` (1 line each).

### Numerical finding (commit d5c6033c, from THIRD_BOUNCE_CHECK.md)
Case (Q, a, E_c) = (0.9, 0.1, 30) "goes through a third bounce, and all seven predictions hold" (second attempt; units G=c=1, M=1). COMPUTED values vs #106 predictions T1–T7:
- T1: max σ²/E_c over phases 2.4–2.6 = 1.00000 (pass band 0.99–1.01)
- T2: pole rates at 2.5 over √E_c = 0.40825, 0.40825, −0.81650 (exact match, tol 0.01)
- T3: pole length growth 2.4→2.6 = 1.23735, 1.23735, 0.65315 (within 1%)
- T4: largest twist share at 2.5 = 1.2·10⁻⁸ (< 0.01)
- T5: σ², |Ric₃|, light below E_c over 2→2.9: 1.0000, 4.0·10⁻⁷, 1.5·10⁻⁷ (in E_c)
- T6: smallest cross-section 2→2.9 = 2.2·10¹² vs 4.5·10⁴ at 1.9 (larger)
- T7: closed solution holds on 100% of cross-section, max diff 8·10⁻⁶ (tol 0.02 on 95%)
Bounce comparison (same case): bounce 3 at phase 2.5 has σ²=1.0000, |Ric₃|=3.7·10⁻⁷, light=1.2·10⁻⁷ (in E_c), cross-section 2.8·10¹¹ / 4π — "each bounce finds the interior larger and emptier".

### First attempt vs second attempt (e9f0baca + d5c6033c)
- Counting rule: a case counts if the two finest grids agree to 5% on every number used and both constraint errors stay below 5% from phase 2.4 to 2.6.
- First attempt (grids keep moving): all T1–T7 inside limits on every grid, but |Ric₃| in T5 differed 15% between 560 and 800 points (4.8·10⁻⁷ vs 5.6·10⁻⁷ E_c) → does NOT count. Cause: code moves grid points each step; after phase 2.1 the per-move error exceeds |Ric₃| itself; smaller time steps made it worse (|Ric₃| up to 0.3).
- Second attempt (points held still from phase 2.001 on, nothing else changed): two finest grids differ 0.04% in |Ric₃|, constraint errors 4·10⁻⁶ → COUNTS, all seven predictions pass.
- Open reading issue (registered before the counting runs): momentum-constraint error divided by its own (near-zero) terms is ~100%, so under the stricter reading the case would not count; checker uses the energy-constraint terms for both, matching Ahrazzle's `interior_solver.py` @ `184ea79`. Both readings reported.

### Still open / unresolved (no Bounce-4 challenge stated)
- (0.5, 0.5, 100): stops shortly before phase 2 on 800/1120 points; 1600/2240-point runs under way.
- (0.2, 0.9, 100): stops at 2 − 10⁻¹¹ at best; checker does not expect its code to get through; no further runs.
- "What this does not show": one case with much charge and little spin; nothing on whether spin and charge behave alike at the third bounce.
- "Not covered": cases other than the three, anything after phase 2.9, slices without symmetry round the axis, and no proof (one-case calculation).
- PR #102 body lists open directions (rotation in 4D without axial symmetry, back-reaction of bounce quanta, independent-code repeats incl. a = 0.3, E_c = 300, Lean proofs). No "Bounce-4"/"fourth bounce" challenge appears anywhere in the PR body or the new files.

## 2. 1337isnot1337/solved-conjectures PRs #3910–#3914 (all MERGED, Lean 4, standard axioms only)

- #3910 https://github.com/1337isnot1337/solved-conjectures/pull/3910 — Uniformly recurrent subgroups (URS). Bare invariant: conjugation-invariant minimal closed set of closed subgroups. Proved: for every prime p ≥ 5 a topologically simple, totally disconnected lcsc group, non-elementary, whose only URS are {1} and the whole group (answers Caprace–Monod Problem 9.5 second sentence in the negative); example has closed subgroup with quotient SL₂(ℚ_p), not compactly generated. Seam: group actions / subgroup dynamics — adjacent to spinor/operator-dynamics tracks only via t.d.l.c. group machinery; no direct seam with K_G(d), Hubbard SOS, or quotient-LP.
- #3911 https://github.com/1337isnot1337/solved-conjectures/pull/3911 — Graph rigidity (Haslegrave–Michaeli–Nixon Conjecture 1.7). Bare invariant: generic (infinitesimal) rigidity of frameworks. Proved: if F has n vertices and max degree D(n) = o(n), the complement of F is generically rigid in dimension (1−o(1))n, uniformly in F; plus explicit Theorem 1 bounds, Krivelevich–Lew–Michaeli minimum-degree condition, and k-regular rigidity for k ≥ (3n−6)/4 (strict or n ≤ 17). Seam: rigidity matrix / symmetric-matrices-supported-on-a-graph dimension bound — structurally adjacent to quotient-LP / combinatorial bounds tracks; no direct seam with K_G(d) or Hubbard SOS.
- #3912 https://github.com/1337isnot1337/solved-conjectures/pull/3912 — Multi-word-representability (Kenkireth–Sajith–Sasidharan, 4 questions). Bare invariant: μ(G) = least number of word-representable graphs whose union is G (and c(G) for comparability graphs). Proved: Q1 lexicographic-product sums μ(G₁)+μ(G₂) all occur, max occurs in open range, and (μ(G₁), μ(G₂), c(G₂)) do not determine μ(G₁∘G₂); Q2 no — c unbounded on minimal non-word-representable graphs; Q3 yes — every minimal non-word-representable G₁ has a partner G₂ with μ(G₁∘G₂) = 3; Q4 no for every μ(G) ≥ 2; corona-product statement and the three authors' bounds. Seam: graph parameters/union invariants — no direct seam with the active tracks.
- #3913 https://github.com/1337isnot1337/solved-conjectures/pull/3913 — Packing constant of separable spaces (De Bernardi–Russo–Sezgek–Somaglia Problem 7.5). Bare invariant: packing constant γ(X) (and lattice constant γ*(X)) of Banach spaces. Proved: every separable normed space has γ(X) < 2, and γ(X) ≤ 16/9 if its completion contains c₀; every super-reflexive Banach space has γ(X) < 2, and in infinite dimension γ(X) ≤ 2 − Δ(1/3)/20 (Δ = modulus of any equivalent uniformly convex norm); same bounds for γ*; γ*(C(K)) = 1 for compact metrisable K; no bound below 2 for all separable Banach spaces since γ(ℓ_p) ≥ 2^(1−1/p). Also proved: needed Nash-Williams partition case, Bessaga–Pełczyński case, James' distortion theorem for c₀; Enflo renorming neither proved nor assumed (depth-of-dyadic-trees bound used instead). Seam: Banach-space geometry / packing-covering constants — natural neighbor of quotient-LP bounds and K_G(d) tracks (both are quantitative geometric invariants); no direct overlap stated.
- #3914 https://github.com/1337isnot1337/solved-conjectures/pull/3914 — Mean dimension of minimal actions (García-Ramos–Li Question 4.48). Bare invariant: mean dimension (topological dynamical entropy dimension; Følner-independent via Ornstein–Weiss lemma). Proved: every countably infinite amenable group has a minimal action on a compact metrisable space with >1 point in which every open cover by two non-dense sets has positive mean dimension; Theorem 1 for every countably infinite group: a minimal subshift of [0,1]^Γ in which any two points are independent in terms of continuous cubes; finiteness obstruction (no such action for finite groups). Also proved: Lebesgue covering theorem for cubes from Brouwer fixed point, and existence/Følner-independence of the mean-dimension limit. Seam: topological dynamics / mean dimension — adjacent to operator-dynamics tracks via entropy-type invariants; no direct seam with K_G(d), Hubbard SOS, or quotient-LP.

Common check pattern in all five: modules compile with `-DwarningAsError=true`; audited theorems use only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `native_decide`, or custom axioms; agent adversarial review (not independent human review).

## 3. constantterm/gln #150 — block-preserving permutation codes

PR: https://github.com/constantterm/gln/pull/150 — "Strengthen block-preserving permutation codes via fixed-subset counting" (OPEN). Single file: `GaussianModel/MaassForms/HardSubspace/SeparatingFlags/Mixing/PermutationCode.lean`.

Adds `Mixing.BlockPermutationCode.exists_perms_sharp` and ball bound `card_close_mul_le`; original `Mixing.exists_perms` and all callers unchanged. Setting: alphabet size m = 2^(4n), N = r·m positions in r blocks; theorem fixes the first coordinate and retains 2d_H > N for distinct indices.

| Lemma | Sufficient n | Smallest m covered | Guaranteed family size |
|---|---|---|---|
| `exists_perms` | n ≥ 3 | 4,096 | 2^(nN) |
| `exists_perms_sharp` | n ≥ 2 | 256 | 2^((2n−2)N) |

Argument: count subsets fixed pointwise by a relative permutation; for total agreements X, E[(1+t)^X] ≤ e^(rt) for t ≥ 0; with q = 2^(2n−1), t = q²−1, within the ball q^(2X) ≥ q^N and the moment ≤ 2^N, so the ball occupies at most a 2^(−(2n−2)N) fraction of the product. Body states this "leaves downstream parameter choices alone"; verification on GLN `9924a353b78b`, Lean 4.34.1, Mathlib `d13f23b723b8`, `#print axioms` clean.

Tightening scope (factual): the PR strengthens the combinatorial packing bound inside `Mixing/PermutationCode.lean` only. Nothing in the title, body, or file list mentions the arithmetic tensor complexity lower bound or an absolute shtuka construction; no such files were touched.
