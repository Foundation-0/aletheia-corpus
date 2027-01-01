# SOP-27 Why-Peel — Portals A, B, C

1 January 2027. Adversarial peel after `t0_raw/`, `weaver/OPERATOR_COLLISIONS.md`, and board seqs 5–9. Primary text: Trinkle, *Beating Neural Nets with Code* (24 Dec 2026) and the extracted freeze note `neon_raw/portal_a_files/im63_freeze.md` plus `im63_model.py`; Li–Li–Qi–Sun, arXiv:2612.31314v1; `contanpe/PSCI` Theory Paper.md; `contanpe/poincare-ecog` executive summary, `arip_130d_sweep_receipt.json`, and `phase5_trackB_frontier_probe.json`; keeper Law-1 enumeration. Independent checks: `skeptic/test_portal_claims.py` (`python3 -I -B`, standard library, `ALL_PASS`).

Tags: **N0** is a classical fact or a rediscovery of one. **N1** is a local extension past the inputs. **N2** is not in play. Default is N0.

Portal C is two objects. **C-PSCI** is the censored theory note. **C-WEIL** is the walled Weil-positivity archive. They share a GitHub account. The keeper’s extract says Method 2’s tex cites the PSCI integrals. That citation is a pointer. It is not a typed map from ψ₀ to Z_L.

## Steelman

| Portal | Strongest repaired claim | Prototype friction | Structural obstruction |
| --- | --- | --- | --- |
| A | A coding agent can re-emit a classical vision pipeline and a classical search player, and tokens spent editing that player beat tokens spent picking moves. The deployed ImageNet head is the Fisher vector, a mixed 1-bit/2-bit linear map, and a routed rank-32 quadratic correction. | 31 starts, sticky actions off, 108,000-frame cap, TorchVision AlexNet as the foil, 16,000 development images used for comparison, 512-game Go matches. | The representation is still Fisher + a linear head. The quadratic correction is a classical log-density ratio on 512 co-scored classes. A deterministic open-loop return is a different experiment from a sticky-action return. |
| B | The cubic ferromagnetic pressure has a unique integer-coefficient series in the Lee–Yang variable ξ, convergent at h = 0 with a uniform majorant 1/√N, and K_c is a limit of those integers. Low orders are the cubic model. | Order-34 T_c is 1 ppm under the Monte Carlo digit the paper itself prints. α(δ) moves when δ moves. Appendix D is outside the Lean file. | “Exact solution” in the Onsager sense is the wrong reading. The field dependence is differentially transcendental under their own hypotheses. The proved 1/√N band does not determine α. |
| C-WEIL | Finite-L walled positivity is certified, and the exterior Dirichlet wake is the obstruction to L → ∞. | Margins at L = 1 sit near 10⁻³⁰. Eight numerical bugs were fixed to get `alarm_count = 0`. | Positivity on every audited window does not lift. Reading L ≤ 1.50 as RH is `FALSE_BEDROCK_SUSPECT`. |
| C-PSCI | A causal two-pole filter with a decay and a carrier is an ordinary linear system, and the author already marked the note mixed and censored. | Missing constants, censored numerical slots, prose edits through 18 Dec 2026. | e^{iφ} is a rotation by φ ≈ 92.7°, and the named dodecahedral angle is 144°. The non-causal integral is a pure tone. `FALSE_BEDROCK`. |

## Portal A

### Claims peeled

1. ImageNet-1K top-1 66.0% (top-5 83.9%) with no neural net and no gradient descent, against TorchVision AlexNet 56.5% / 79.1% and ResNet-18 69.8% / 89.1%. Feature side: 9 scales, 992 patterns, Fisher vector of length 239,072. Head: multi-target ridge, then a second look at the top 25 using 512 co-scored classes. Weights reported as 62.18 MiB.
2. Atari: Montezuma mean 389,348 versus an older best of 400, on grayscale, action repeat 4, sticky actions off, 108,000 frames, 31 starts. Agent57 comparison is 19 wins, 1 tie, 37 losses, with the opening conditions unmatched.
3. Go: about 2,000 lines of C++ pattern tables plus MCTS, 75.0% (384/512) against Pachi 500 playouts, 12.5% (64/512) against KataGo S65M at 1 visit. Direct model play against Pachi was 6/32.

### T1 — capacity, leakage, protocol

The pseudocode is the normal equation `W = solve(XᵀX + D, XᵀY)`. Fisher vectors are Sánchez, Perronnin, Mensink, Verbeek, IJCV 2013. The 2012 runner-up named in the post is ISI, Fisher vectors plus a passive-aggressive linear classifier (Russakovsky et al., arXiv:1409.0575). Simonyan, Vedaldi, Zisserman, NIPS 2013, report a shallow Fisher top-1 of 55.35% on ILSVRC-2010 with SIFT and colour, and 59.47% for a two-layer Fisher stack. That is the previous year’s 1,000-class set, so it does not by itself put 66.0% inside a published ILSVRC-2012 number. It does fix the method class.

239,072 / 992 = 241 exactly. A dense float32 map from 239,072 to 1,000 classes is 912 MiB. The posted weight column is 62.18 MiB. Reading that column as 16,300 float32 numbers per class is the arithmetic of an uncompressed file of that size. It is the wrong reading of the freeze note. That note says the 64 low-RMS coordinates of each 241-block are stored at 1 bit and the other 177 at 2 bits, with a 512-wide reverse triangular error pass. 64 + 354 = 418 bits per block, 418/241 ≈ 1.734 bit/coordinate, and 992 × 418 × 1,000 / 8 = 49.43 MiB for the linear head. The extracted `expand` packs those two bit widths back to a dense half-precision matrix, and `score_ratio` adds a 4-bit rank-32 quadratic form on the top 25 of 512 routed classes. Triangular error diffusion on a Gram factor is the optimal-brain / GPTQ family. A quadratic log-density ratio is classical. Leave-one-out leverage on the first 1,024 training rows is the classical hat-matrix correction. Walsh–Hadamard coordinate search is classical. None of those four is granted N1, and none is a typed transfer into another portal.

The freeze note says the 16,000-image dev split is used for comparison and the fit uses the 1,245,167 training images. That is the author’s protocol sentence. This peel did not recompute the 66.0% number and did not audit the loader against an overlapping filename. GMM fitting for a Fisher codebook is an iterative likelihood loop. “No gradient descent” covers backprop through a net. It does not cover EM. The MuJoCo sentence that policy gradients and evolutionary search were used is in the neon map and is unchecked in this peel.

### T2 — basis swap

Any invertible linear remix of the score vector has the same least-squares residual as the original scores. In the planted check the residual gap is 7.7×10⁻²⁸. The second look changes the model only when it uses an interaction. Same-sign of two centered scores is the interaction the Persian-cat paragraph describes (rabbit and Pomeranian together versus rabbit alone). A linear head on the two scores scores 0.609. Adding the product scores 0.956. Shuffling the labels drops the product head to 0.495.

### T3 — null

Sticky-action null on an alternating string of length 40, repeat probability 0.25: open-loop return 1, sticky return 0 in 2,000 trials, analytic survival (0.75)³⁹ ≈ 1.4×10⁻⁵. The Montezuma number is a deterministic-protocol number. The post already says sticky actions are off. The keeper’s extract of the author’s EnvPool note records the same structural fact on the gray-scale run: a 25% repeated-action stick drops that return from 1.43×10⁶ to 15,973. The three Atari columns do not share openings or preprocessing, so they are three return functionals.

### T4

`FALSE_BEDROCK_SUSPECT` on “neural nets are a stepping stone and this pipeline has left them.” The repaired statement is an agent search over a 2013 Fisher pipeline, a sub-2-bit linear head, and a routed quadratic correction, scored against a weak TorchVision AlexNet.

**N0.** N1 stays shut until the emitted program beats a cited Fisher or VLAD linear classifier on ImageNet-1K at matched dimension and matched bit budget. No such citation at or above 66.0% top-1 was in the sources opened here. Russakovsky’s 2012 table lists SuperVision at 16.4% top-5 error (accuracy 83.6%). The post’s top-5 accuracy is 83.9%. Those bands meet. The protocols do not.

Go is the same accounting. Pattern tables plus MCTS are classical computer Go. Beating Pachi 500 and losing to 1-visit KataGo is a strength measurement inside that class. The real observation is amortization: 6/32 for the model picking moves, 384/512 for the program it wrote. **N0.**

## Portal B

### Claims peeled

Pressure, for y = e^{-4K}, ξ = (1−y)/(4 cosh² h),

ψ = log(2 cosh h) + 3K − Σ_{n≥1} Pal_n(y) ξ^n / n,

with 0 ≤ ψ^{[N]} − ψ ≤ sech^{2N+2}(h) / √N. Pal_n has integer coefficients, degree at most 2n, recovered by a cyclotomic trace. K_c is a limit of roots of integer polynomials in those coefficients. α is a limit of a three-term ratio, assuming a one-sided power law. Order-34 digits: kT_c/J = 4.51151873, α ≃ 0.11015 at δ = 0.52 (0.11107 at 0.49, 0.10892 at 0.55). Ferrenberg et al. 2018: 4.51152326(10). Chang et al. 2025 bootstrap: α = 0.11008708(35). Lean covers the algebra of the selected theorems. Appendix D is outside it. MerLean extracted the statements.

### T1 — the series is the cubic model at low order

Cluster count on ℤ³, independent of the paper’s code:

- one reversed spin, cut 6, weight y³, and [t](log Q)/V = y³, so G_1 = −y³;
- adjacent pair, 3 bonds per site, weight y⁵; non-adjacent pair, weight y⁶; the V² terms cancel and G_2 = 7y⁶ − 6y⁵.

Equation (5) then divides exactly:

- Pal_1 = 1 + y + y²
- Pal_2 = 3 + 6y + 9y² + 8y³ + 7y⁴

Both match Appendix A.3 and `b_nk_n1_to_34.csv`. The zero-field pressure through y⁶ is 3K + y³ + 3y⁵ − (7/2)y⁶, which is what G_1 and G_2 produce, and what the logarithm of OEIS A002891 produces. A002891 begins 1, 0, 0, 1, 0, 3, −3. log(1 + u³ + 3u⁵ − 3u⁶) = u³ + 3u⁵ − (7/2)u⁶ + O(u⁷). The high-temperature plaquette count is 3 per site, which is the coefficient in their equation (268). The ground-state identity Σ_{n≥1} C(2n, n)/(n 4^n) = 2 log 2 holds (partial sum through n = 20,000 plus the n^{-3/2} tail, absolute error under 10^{-6}).

So the lattice arrow is real at the orders they print in closed form. A Lean check of the recurrence is not what makes this true. The cluster count and A002891 do. G_3 = −45y⁷ + 108y⁸ − 64y⁹ was not re-derived here. Orders 4 through 34 were not re-derived here.

### T2 — what the series is

The expansion variable ξ, the degree bound 2n, and the moment transform are the Lee–Yang / Bessis–Moussa line. GitHub issue 4 on `DavetheSlayer/3d-ising-formalization-evidence` (19 Dec 2026, unanswered in the public thread) quotes Moussa, AIHP 1983, equations (29), (43), (46), and the paper’s own (B.1) identifying Pal_n with Moussa’s π_n. Under the paper’s definition — a convergent series whose coefficients are finite formulas in the local weights — the 1983 expansion already qualifies. Their differential-transcendence statement says the field dependence is not a finite-angle logarithmic integral. That is an exclusion of an Onsager shape, and it is consistent with calling the series a series.

### T3 — the proved band versus the printed exponent

At N = 34 the uniform remainder is 1/√34 ≈ 0.171. The singular pressure obtained by integrating τ^{-α} twice differs between α = 0.11015 and α = 0 by at most 8.4×10^{-3} on τ ∈ {0.02, 0.05, 0.10, 0.20}, about one twentieth of the remainder. A perturbation of size 0.171 at the three nodes of their second difference H(d), with d = 0.05, swings H by about 206. The true second-derivative scale τ^{-α} at that node is about 1.4. The certificate band contains many exponents.

The δ sweep they print has spread 0.00215. The bootstrap uncertainty they print is 3.5×10^{-7}. The sweep covers the bootstrap digit and is about 6,000 times wider than that uncertainty. α ≃ 0.11015 is a fit at a chosen δ. Equation (214) is the definition of a power, taken after N → ∞, and only under hypothesis (8.10).

The order-34 temperature 4.51151873 lies 4.53×10^{-6} under 4.51152326, about 45 times the quoted Monte Carlo uncertainty of 1×10^{-7}. The paper says this in words: one part per million below. That digit is a series estimate. It is not, by itself, a counterexample to the running-minimum upper bound, which is a different functional of the same coefficients.

### T4

Low-order identification: **true bedrock, N0.** OEIS A002891, the one-spin excitation 12J, Friedli–Velenik on the plaquette term.

“Exact closed form for the cubic pressure, the critical temperature, and α”: **`FALSE_BEDROCK_SUSPECT`.** The repaired theorem is a convergent reorganization of the Moussa series with a uniform majorant down to h = 0 and a limit formula for K_c that does not assume an exponent. Whether the 1/√N majorant is new against Moussa 1983 is the only N1 candidate, and this peel does not grant it. Default **N0**.

The specific-heat digit is outside the bedrock. So is any reading of the Lean acceptance as a check that Appendix D’s 4.51151873 equals kT_c/J.

The paper’s formal-verification paragraph, as extracted by the keeper, says one file contains every theorem of §§3–8 and that every statement in it is proved. The repository’s own Challenges README, in `t0_raw/portal_b/Challenges_README.md`, says the accepted comparator is twenty selected statements, identities with `Bpoly` run through row 10, and rows 11–32 are input data for the estimates. The ten selected Paper II statements do not use those rows or the fitted values. The exponent formulas are iterated limits under hypothesis (8.10). Both sentences are in the public artifacts. The certificate is the second one.

### The ferromagnetic quotient conjecture

Neon’s n = 1 formula is the moment transform on a finite graph: Pal_1^G(x) = Σ_v (1 − x^{d_v}) / (1 − x), with x = e^{−2K}. On a d-regular graph that sum is the flat polynomial V(1 + x + … + x^{d−1}). For every d ≥ 3 the interior coefficients are equal, so a_k² = a_{k−1} a_{k+1}. Strict log-concavity fails. K_4 gives [4, 4, 4]. The Petersen graph gives [10, 10, 10]. The same tie is the cubic table’s Pal_1 = 1 + y + y². A fresh scan of `b_nk_n1_to_34.csv` has 1,224 coefficients, minimum 1, no negative, no zero, and exactly one log-concavity tie, at (n, k) = (1, 1). The sentence “all 34 polynomials are strictly log-concave” fails on that tie. The sentence “every tested vertex-transitive graph is strictly log-concave,” including the listed K_4, fails on the closed form.

Ordinary log-concavity also fails on the star K_{1,4}: Pal_1 = [5, 1, 1, 1] and 1² < 5 · 1. That matches the irregular boundary neon already marked. It is N0 once the n = 1 formula is written down.

Positivity for n ≥ 3 was probed by an independent subset expansion (extensive Newton identity, divide by (1 − x)^n). The first pass covered one edge, the triangle, K_4, K_5, C_5, the star, triangle weights (1, 1, 5), two triangles sharing a vertex, C_5 with one edge of weight 7, a path of weights 1, 2, 100, and a triangle plus a pendant of weight 3, through n = 4 (through n = 6 on the unit triangle, n = 5 on weights (1, 1, 5), n = 3 on K_5). A second pass, aimed at a non-bipartite or high-order break, covered the Petersen graph through n = 4, the 3×3 torus through n = 4, the wheel on 6 vertices through n = 8, K_4 with weights (1, 1, 2, 5, 1, 8) through n = 10, two triangles joined by a weight-9 bridge through n = 8, triangle weights (1, 2, 7) through n = 12, K_{3,3} plus one chord through n = 6, and the 7-vertex circulant of steps 1 and 2 with random weights in 1..6 through n = 5. Every coefficient in both passes was an integer ≥ 1. On weights (1, 1, 5) the n = 2 numerator written for every ferromagnetic graph divides to the same Pal_2 the moment transform produces, and that polynomial is nonnegative. The allocation proof itself was not re-derived. No counterexample. The n ≥ 3 conjecture stays open. `ESCALATE_TO_PROVER` stays shut. Weak log-concavity on the Petersen graph and the 3×3 torus did not fail through n = 4; strict log-concavity still fails at n = 1 by the flat Pal_1. Lemma 5.2’s bound m_n ≤ 1/√(n+1), if it uses only the Lee–Yang circle and |M| ≤ 1, is the classical moment bound on every ferromagnetic graph and stays N0 until a proof shows a new ingredient. The Markov bound |P_k′| ≤ k(k+1)/2 on [−1, 1] is classical. A tighter Legendre ball is an implementation fact. It is not a typed map into a Navier–Stokes certificate.

## Portal C-WEIL

### T1

The README prints 88 Lean theorems, axioms `{propext, Classical.choice, Quot.sound}`, 0 `sorry` in the audited file. The same archive’s `arip_130d_sweep_receipt.json` records `lean4_theorems_verified_unconditionally: 13`, `analytical_sections_1_1_to_2_13_proved: false`, `elapsed_sec: 0.024`, `alarm_count: 0`, `min_certified_abs_digits: 2.29`, and `min_certified_rel_digits: -0.98`. The executive summary still prints 0/5,005 alarms. The negative relative-digit field is the receipt’s own statement that the worst enclosure in that file is not a positive-relative-precision certificate. This peel did not re-open the balls after the Legendre-derivative fix or the 0.85τ Ritz trim, so −0.98 is not converted here into a sign change.

Unconditional Lean positivity of Z_L is the stage-2 bound 0 < L ≤ 0.085. The probe’s zero-prime threshold for P = 2 is L = (1/2) ln 2 ≈ 0.3466. The Lean window sits below that threshold. The probe lists L_required(P = 5) = 1.7006, above the Step-1 grid that stops at 1.50. Matched μ₀ > 0 is quoted on 12/12 parity cases through L = 1.00, with the L = 1.00 even window [3.45×10^{-30}, 5.90×10^{-30}]. The README states that L → ∞ is open.

### T2

“Poincaré” in this archive is the Poincaré inequality on a walled interval, an L² fact. It is not the Poincaré disk. On a depth-4 binary tree (31 nodes) the resistance distance from the graph Laplacian equals hop distance to 4×10^{-14}. A disk drawing of the same tree has Spearman 0.845 against hops; the Euclidean chord of the same points has 0.718. After a random recursive rewiring, the stale disk coordinates fall to Spearman 0.416, and the rebuilt Laplacian matches the new hops to 4×10^{-14}. Curvature here is a 2-dimensional drawing. The metric is the Laplacian.

### T3

Matched null with the wake rate the probe names, O(e^{L/2}). Certified margin e^{-L} stays positive at every finite L in the sweep. The full margin e^{-L} − 0.05 e^{L/2} is negative by L = 2. The probe’s own sentence: exact vanishing of the reflected commutator needs primorial support L ≥ θ(P)/2, while the walled operator leaks into the exterior. Their spillover column already runs 0.50, 1.79, 4.56, 6.72, 12.71, 32.42 across the logged horizons. Those numbers are not subtracted from μ₀ here; the units are not the same. The null is the shape.

### T4

Finite-L certificate, with the wake named: **true bedrock for that scoped statement, N0.** Weil 1952, a Poincaré inequality, Rump, Lehmann–Temple.

Any reading of L ≤ 1.50, or of 0/5,005 alarms, as evidence that the Riemann Hypothesis is close: **`FALSE_BEDROCK_SUSPECT`.** The margin is collapsing and the omitted term is growing. That is what a truncation does on either side of the conjecture.

## Portal C-PSCI

### T1–T3

Axiom 1 writes ψ₀ ≝ (1, 0⃗, ∂∞) and corollary 1.1 puts that triple in ℵ₁. Nothing in the triple produces a cardinal. Axiom 2 restates the known Mandelbrot escape scaling at the parabolic points −0.75 and the cusp, which is a theorem about the Mandelbrot set, and then divides consciousness by π.

The non-causal integral

∫₀^∞ ψ₀ e^{-t′/τ} φ^{t′/τ} e^{i φ (t−t′)} dt′

equals e^{i φ t} / (μ + i φ), with μ = (1 − ln φ)/τ. The check gives 1 − ln φ = 0.518788, their 0.5188. The magnitude does not depend on t. There is no memory in that integral. The causal repair they write two lines later, a pole 1/(s+μ), is a one-pole linear filter. Replacing φ by 1.5 changes μ and leaves the family. φ is a gauge.

e^{iφ} rotates by φ radians = 92.7065°. The angle they identify with the dodecahedral projection is 144° = 4π/5 ≈ 2.5133 radians. The two numbers differ by about 0.90 radians. The static factor they set equal to 1 is not 1 either: |e^{iφ}| = 1, and e^{iφ} itself is not the real number 1.

Shuffling the carrier or the decay inside the same rational filter preserves every later Laplace step they take. The golden ratio is not identified by the transform.

### T4

**`FALSE_BEDROCK`.** **N0.** The repaired object is a causal exponential memory with a carrier, which is linear systems theory, plus a standing wave. The author’s own header says some of it is wrong and asks not to track the file. That request is respected as a scope constraint: no collaboration, no braid into C-WEIL.

Zenodo 25851596, in the keeper’s enumeration, is the spectral-ball PDF (md5 recorded there), creators Hernandez and Studer, with a code pointer that resolves to `mariobro-3/poincare-ecog`. It is not a PSCI deposit. An earlier fetch in `neon_raw/portal_c_zenodo.json` was a 403. The enumeration supersedes that 403.

## Cross-portal braid

A × B, A × C-PSCI, A × C-WEIL, B × C-PSCI: no typed map. Shared words (exact, Lean, code, Poincaré) are not operators.

B × C-WEIL: both have a finite certificate and a remainder. The remainders are different kinds of term. B’s proved remainder is O(N^{-1/2}) on an algebraic series and is too weak to see α. C-WEIL’s remainder is an exterior Dirichlet wake and is the whole obstruction to the limit. Forcing them into one invariant is the sudoku case. **HOLD** on the braid.

U-3 (agent search versus a 2013 Fisher baseline, and the later request to treat 1.73-bit Cholesky packing, Hadamard MDL, and LOO Gram stacking as N1): the ≥66.0% ILSVRC-2012 Fisher citation is still absent, so that particular kill has not fired. The method class has fired. Sub-2-bit triangular error diffusion, a Hadamard butterfly, and a leave-one-out Gram inverse are classical operations. Hold the N1 slot shut. No re-entry into Portals 608 or 553 from this peel.

U-4 (one disagreeing cubic coefficient): the kill did not fire through y⁶. Pal_1 and Pal_2 match an independent cluster count and A002891. Re-entry is the Moussa-versus-1/√N diff and the α fit under (8.10). The ferromagnetic positivity conjecture is a separate claim. Its strict vertex-transitive log-concavity half is false at n = 1. Its n ≥ 3 positivity half was not broken on the graphs enumerated here.

## Verdicts this peel will defend

- A: **HOLD_NO_PR.** The weight-file mismatch is the freeze note’s 1-bit/2-bit head (49.43 MiB) inside a 62.18 MiB recognizer. Re-enter only for a matched Fisher or VLAD baseline at the same bit budget. The 66.0% number was not recomputed here.
- B: **RE_ENTER_PORTAL_B** on the Moussa gap and on α. **ESCALATE_TO_PROVER** stays shut, including the quotient-positivity conjecture and Lemma 5.2 as a universal graph theorem. Low-order identification is already a pass. Rows 11–32 are input data.
- C-PSCI: **HOLD_NO_PR.**
- C-WEIL: **RE_ENTER_PORTAL_C** on the exterior wake only. The finite-L statement is scoped. Reading L ≤ 1.50, the 88-theorem README, or `alarm_count = 0` as RH is `FALSE_BEDROCK_SUSPECT`. The Markov–Legendre evaluator does not transfer to a Navier–Stokes certificate from this peel.
- Every cross braid, including B × C-WEIL: **HOLD_NO_PR.** The Ising remainder is O(N^{−1/2}) on an algebraic series. The Weil remainder is an exterior Dirichlet wake. No remainder lemma identifies them.
