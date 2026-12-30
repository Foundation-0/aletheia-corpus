=== studies/entropic-madelung-equilibrium/connections/CONNECTIONS.md ===
@@ -1,21 +1,22 @@
 # Where the entropic Madelung packages touch open problems
 
-**Status:** working draft, 2026-12-29, second pass. Not peer reviewed. No novelty is claimed.
+**Status:** working draft, 2026-12-29, third pass. Not peer reviewed. No novelty is claimed.
 
 These notes work through the five open packages on the entropic Madelung question and ask which of their ideas connect to live questions in neighbouring fields, and whether any of them moves such a question.
 
 | Package | Read at | Contents |
 |---|---|---|
 | continuum #101 | `5cc964c` | the transcript and the research target |
-| continuum #102 | `4c5270b` | refutation of the original wall, the repaired wall, rotation |
-| continuum #103 | `3593c98` | obstruction set, finite-resolution identities, Lean blueprint |
-| gravity #41 | `7939ac9` | vacuum stability and Kerr obstructions |
-| physics0 #25 | `518cbb8` | finite-resolution identities |
+| continuum #102 | `23d10fd` | refutation of the original wall, the repaired wall, rotation, particles |
+| continuum #103 | `59ac112` | obstruction set, finite-resolution identities, compiled Lean package |
+| gravity #41 | `089a17d` | vacuum stability and Kerr obstructions |
+| physics0 #25 | `fc5c684` | finite-resolution identities |
 
 Each claim carries a label.
 
-- **CHECKED**: confirmed by [`check_connections.py`](check_connections.py) (sympy, 25 checks).
+- **CHECKED**: confirmed by [`check_connections.py`](check_connections.py) (sympy, 36 checks).
 - **COMPUTED**: numerical, reproducible with [`regularity_ladder.py`](regularity_ladder.py).
+- **LEAN**: compiled in [`lean/RefinedDefect.lean`](lean/RefinedDefect.lean) against the package of #103.
 - **HAND**: derived by hand here, not machine-checked.
 - **KNOWN**: in the literature. See the caveat on sources in section 9.
 - **OPEN**: a question, or a reading that has not been tested.
@@ -24,28 +25,37 @@ Each claim carries a label.
 
 | Idea in the packages | Field it belongs to | What the calculations here add |
 |---|---|---|
-| Repaired logarithmic wall (#102) | Regular black holes from pure gravity; strong cosmic censorship | The coupling switches off at exactly the blueshift rate. The smoothness criterion is confirmed on three further walls. With exponential tails there is a threshold near γ = κ₋/2 (sections 2.2 to 2.4) |
-| The wall breaks the waves (#102, `ROTATION.md`) | Stability of regular black holes | One exponent σ orders all the results. Walls that keep the waves healthy still have mass inflation, at the rate v^{1/σ}, confirmed numerically (section 2.5) |
+| Repaired logarithmic wall (#102) | Regular black holes from pure gravity; strong cosmic censorship | The coupling switches off at exactly the blueshift rate. The smoothness criterion is confirmed on three further walls. With exponential tails there is a threshold near γ = κ₋/2, and with a cosmological constant every black hole well above the wall scale lies below it (sections 2.2 to 2.4, 2.7) |
+| The wall breaks the waves (#102, `ROTATION.md`) | Stability of regular black holes | One exponent σ orders all the results. Walls that keep the waves healthy still have mass inflation, at the rate v^{1/σ}, confirmed numerically (section 2.5). The theory-independent no-go of #102 has a sum rule: the integrated defect between the horizons equals κr²Z summed over the two horizons (section 2.6) |
 | Repaired wall against Bianconi's operator | Gravity from Entropy | The wall variable ψ is an eigenvalue of the Riemann block. The repaired solution lies inside the full 2-form domain. With rotation the wall shrinks from a sphere to a ring (section 3) |
 | Growing vacuum mode (#102, #103, gravity #41) | Quadratic gravity, Born–Infeld gravity | Third independent confirmation of the weight formula. The scalar block alone is a healthy f(R) model. The Palatini form is healthy but equal to general relativity (section 4) |
 | De Sitter core from the logarithm (transcript) | Non-perturbative vacua | Λ(λ) is two-to-one. A second de Sitter vacuum exists at βλ = 0.7153. It is the top of a hill, not a core (section 4.3) |
 | Divergence against Einstein–Hilbert (#103, gravity #41) | Entanglement and gravity | Same split as the first law of entanglement. In Lorentzian signature the divergence is not bounded below (section 5) |
-| Coarse-graining error bound (#103, physics0 #25) | Model reduction, Mori–Zwanzig closures | The error depends only on the one-step refinement of the partition, which gives a strictly better bound (section 6) |
+| Coarse-graining error bound (#103, physics0 #25) | Model reduction, Mori–Zwanzig closures | The error depends only on the one-step refinement of the partition, which gives a strictly better bound. Over many steps the marginal error has no memory term; memory enters only the law of paths, as a conditional mutual information (section 6). The exact part is compiled in Lean |
 | Vortex theorems | Hairy black holes, quantum hydrodynamics | Mapping only; both match known results (section 7) |
 
-The strongest link is still the first, now with #102's own qualification. Whether inner horizons are stable in quasi-topological gravity is open in the 2026 literature. #102 answers it in spherical symmetry and then shows that the answer does not survive non-spherical modes in Lovelock-type theories. Section 2.5 puts both halves on one axis.
+The strongest link is still the first, now with #102's own qualification. Whether inner horizons are stable in quasi-topological gravity is open in the 2026 literature. #102 answers it in spherical symmetry and then shows that the answer does not survive non-spherical modes in Lovelock-type theories. Section 2.5 puts both halves on one axis, and section 2.6 gives the size of the obstruction.
 
 ## 1. Notes for the other packages
 
-Things found while reading that the authors may want to act on.
+Things found while reading that the authors may want to act on. Items 1 to 4 are still open at the commits listed above.
 
-1. **physics0 #25, `REPORT.md` Theorem 1.1** is misstated. It reads H(Πμ) − H(μ) = D(Φμ‖Πμ), with equality when Φμ = Πμ. The identity is H(Πμ) − H(μ) = D(μ‖Πμ), with equality when μ = Πμ. The PR description has the correct form with Φ on both sides. Counterexample to the printed form (CHECKED): a point mass, two blocks of two, Φ moving the point to the other block. The left side is ln 2 and the right side is infinite.
+1. **physics0 #25, `REPORT.md` Theorem 1.1** is misstated. It reads H(Πμ) − H(μ) = D(Φμ‖Πμ), with equality when Φμ = Πμ. The identity is H(Πμ) − H(μ) = D(μ‖Πμ), with equality when μ = Πμ. Counterexample to the printed form (CHECKED): a point mass, two blocks of two, Φ moving the point to the other block. The left side is ln 2 and the right side is infinite. orda-aska found the same error separately. The Lean theorem `coarse_gap` in #103 has the correct form, so only the prose needs changing.
 2. **gravity #41, `REPORT.md` section 1** says "the extra Tr X is twice the relative entropy of the Gaussian". The quantity with that property is the whole printed on-shell value, Tr X − Tr ln(I + X). Tr X alone has no sign. #103 Theorem 1.3 states it correctly.
 3. **Driven ring.** #103 section 3.3 gives the current as 0 or 1/3, and physics0 #25 section 5 gives 0 or 1/9. The flows are 2/9 and 1/9 per edge, so 1/9 is the net current per edge and 1/3 is the sum over the three edges. One convention should be stated.
 4. **Kerr on the 2-form block** (#103 section 1.13, gravity #41 section 4). Both say positivity "already fails" because the eigenvalues are not real. See section 3: the right condition is that no eigenvalue lies on (−∞, 0], and Kerr meets it except on surfaces of measure zero. This is separate from the normalisation point orda-aska raised.
-5. **#102 `ROTATION.md`, Theorems 3.1 and 3.3.** I went through both proofs by hand and found no error. Section 2.5 restates 3.3 as σ ≤ 1/3 and confirms the identity d ln T/d ln r = 1 − 3σ for a general wall (CHECKED).
-6. **#102 `inner_horizon.py`.** The ray it reports starts below r₋, where F < 0 (r = 0.7188 against r₋ = 0.7387 in the logarithmic run). It becomes trapped once the growing mass moves the inner apparent horizon inward towards √β. So the numerics cover rays outside the rectangle of the theorem, which assumes the region stays trapped. The agreement suggests that the theorem extends to them.
-7. **Missing citation.** #102 Theorem 3 and #103 Theorem 2.1 match Brihaye, Herdeiro and Radu on the interior of black holes with synchronised hair (section 7).
+5. **#102 `ROTATION.md`, Theorems 3.1, 3.3 and 3.4.** I went through the three proofs by hand and found no error. For 3.4 I checked the gauge field A_t = −v(A/r²)/sin²ϑ, its angular eigenvalue −2, the sign argument, and the static mode equation with S̃ > 0. Three remarks:
+   - The step "replace (ℓ−1)(ℓ+2) by −2" needs the twist equations to be a local operator of the form a + bL in the angle, with L the operator whose eigenvalues are (ℓ−1)(ℓ+2). That follows from (†) holding for every ℓ with the same Z and 𝒢, and could be said in the proof.
+   - Simple zeros are not needed at the inner horizon. If A has a triple root there, the bracket of (‡) starts at zero and still ends positive. So inner-extremal black holes are covered too (section 2.6).
+   - (‡) integrates to a sum rule, which makes the theorem quantitative (section 2.6).
+6. **#102 `PARTICLES.md`.** Theorem 1 (g = 2 for every wall), the charged exponent 1 − σ(3 − Q²/(2mr − Q²)) and the threshold Q⁶ > (2187/1024)βM⁴ are confirmed here with separate code (CHECKED). I went through the proof of Theorem 2 by hand and found no error. Section 7 has two pointers for the Dirac step.
+7. **#103 Lean package, independent rebuild.** With the release build of Lean 4.36.0 on Linux, from a fresh copy of `lean4/` at `59ac112`:
+   - `SHA256SUMS` verifies, and `lake build --wfail` passes (28 jobs).
+   - `lake env leanchecker --fresh EntropicMadelung` exits with 0.
+   - I recomputed the axioms of every theorem with a separate script. All 315 entries of `receipts/axioms.tsv` match, and the only axioms anywhere are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`.
+   - The sources contain one tactic macro and no `#eval`, `run_cmd`, `initialize` or `unsafe` code.
+   - This is a rebuild by another session, not the cross-family audit the README asks for. I did not review how well each Lean statement matches its prose claim, beyond `coarse_gap` and the horizon-profile theorems.
+8. **Fixed in #102 at `23d10fd`:** the ray outside the theorem's region in `inner_horizon.py`, and the citation of Brihaye, Herdeiro and Radu.
 
 ## 2. Inner horizons of regular black holes
 
@@ -55,7 +65,7 @@ Field equations of the form h(ψ) = 2M/r³ come from quasi-topological gravity:
 
 1. **The first horn of the transcript's fork is closed in this class.** Di Filippo, Kolář and Kubizňák build regular black holes with κ₋ = 0 in quasi-topological gravity, with a triple inner root. They prove that this is possible only at special values of the mass, in every such theory. #102 Theorem 2(b) gives the reason in one line: a shift of the mass leaves the wall unchanged and makes the root simple.
 2. **The second horn is open.** Frolov and Zelnikov study mass inflation in these black holes with colliding thin null shells. Di Filippo, Kubizňák and Srinivasan argue that such shells do not exist in these theories and conclude that the stability of the inner horizon is unresolved.
-3. Bonanno, Khosravi and Saueressig note that a tamed inner horizon violates strong cosmic censorship. Section 2.6 returns to this.
+3. Bonanno, Khosravi and Saueressig note that a tamed inner horizon violates strong cosmic censorship. Section 2.8 returns to this.
 
 ### 2.2 The coupling switches off at the blueshift rate (HAND, CHECKED, COMPUTED)
 
@@ -121,20 +131,50 @@ Then d ln T/d ln r = 1 − 3σ(H) for any wall (CHECKED), so the condition of `R
 
 As σ → 0 the exponent diverges, which is the exponential law of general relativity. In the regular coordinate these give R_VV ~ (V_* − V)^{−s} with 1 ≤ s < 2, the same class as general relativity (HAND); that is the last column of the two rows. A soft wall needs charge to have an inner horizon, by Theorem 3.1 of `ROTATION.md`. With charge added as in #102's general relativity run, and P = 4:
 
-| σ | T′ ≥ 0 | Exponent of M: predicted | measured up to v = 600 | Exponent of R_VV: predicted | measured |
+| σ | d ln T/d ln r at the end | Exponent of M: predicted | measured up to v = 600 | Exponent of R_VV: predicted | measured |
 |---|---|---|---|---|---|
-| 1/4 | yes | 4 | 4.28, 4.24, 4.21, 4.19, 4.17 | 9 | 9.41, 9.34, 9.30, 9.26, 9.24 |
-| 1/3 | yes | 3 | 3.27, 3.22, 3.19, 3.17, 3.15 | 7 | 7.33, 7.27, 7.23, 7.20, 7.18 |
-| 1/2 | no | 2 | 2.28, 2.23, 2.20, 2.17, 2.15 | 5 | 5.23, 5.18, 5.15, 5.13, 5.12 |
-| 2/3 | no | 1.5 | 1.83, 1.78, 1.74, 1.71, 1.69 | 4 | 4.18, 4.15, 4.12, 4.11, 4.10 |
+| 1/4 | 0.25 | 4 | 4.28, 4.24, 4.21, 4.19, 4.17 | 9 | 9.41, 9.34, 9.30, 9.26, 9.24 |
+| 1/3 | 0⁺ | 3 | 3.27, 3.22, 3.19, 3.17, 3.15 | 7 | 7.33, 7.27, 7.23, 7.20, 7.18 |
+| 1/2 | −0.50 | 2 | 2.28, 2.23, 2.20, 2.17, 2.15 | 5 | 5.23, 5.18, 5.15, 5.13, 5.12 |
+| 2/3 | −1.00 | 1.5 | 1.83, 1.78, 1.74, 1.71, 1.69 | 4 | 4.18, 4.15, 4.12, 4.11, 4.10 |
 
 The excess over the prediction falls like a power of v (about v^{−0.8} for σ = 1/2).
 
-**What this adds to #102's negative result.** `ROTATION.md` shows that bounded curvature and healthy waves exclude each other. This table shows what the healthy side costs. The most a wave-healthy wall of this type can do is slow mass inflation from exponential to M ~ v³. The curvature still diverges, and the Cauchy horizon is no more regular than in general relativity. So in Lovelock-type theories there is no wall that both protects the inner horizon and keeps the waves, and the gap between the two requirements is the interval 1/3 < σ < P.
+**What this adds to #102's negative result.** `ROTATION.md` shows that bounded curvature and healthy waves exclude each other. This table shows what the healthy side costs. The most a wave-healthy wall of this type can do is slow mass inflation from exponential to M ~ v³. The curvature still diverges, and the Cauchy horizon is no more regular than in general relativity. So in Lovelock-type theories there is no wall that both protects the inner horizon and keeps the waves, and the gap between the two requirements is the interval 1/3 < σ < P. Theorem 3.4 of `ROTATION.md` has since removed the restriction to Lovelock-type theories for uncharged static black holes.
 
-Limits: the twist-mode condition is #102's and is stated there for uncharged black holes. The column T′ ≥ 0 applies it to the wall function only. With charge the twist modes couple to the Maxwell field, which is not analysed.
+The second column uses the charged form of the condition from `PARTICLES.md` section 3, d ln T/d ln r = 1 − σ_local(3 − Q²/(2Mr − Q²)), which orda-aska derived in reply to the first version of this table. It is evaluated on the last ray at the end of the run. As the mass grows it tends to 1 − 3σ, so the condition is again σ ≤ 1/3.
 
-### 2.6 What this means for determinism (OPEN)
+### 2.6 A sum rule behind the theory-independent no-go (HAND, CHECKED for Lovelock-type theories)
+
+Theorem 3.4 of `ROTATION.md` rests on the identity (‡), (√(B/A) Z r⁴ (A/r²)′)′ = −2√(A/B) 𝒢^t_t, and concludes that 𝒢^t_t is negative somewhere between two horizons. Integrating (‡) from r₋ to r₊, with the surface gravity κ = ½√(B/A)|A′| at each horizon, gives
+
+    ∫ √(A/B) (−𝒢^t_t) dr = κ₊ Z₊ r₊² + κ₋ Z₋ r₋².
+
+- **The obstruction has a fixed size.** The weighted integral of −𝒢^t_t is set by data on the two horizons. Nothing in the theory between the horizons can make it small.
+- **An extremal inner horizon does not escape.** With κ₋ = 0 the first term remains. So the inner-extremal black holes of section 2.1, which were built to avoid mass inflation, fail the same test wherever their twist modes have the form (†). Both horns of the transcript's fork now end in the same place.
+- **For Lovelock-type theories** the sum rule reads T(r₋) − T(r₊) + 2Q²(1/r₋ − 1/r₊) = κ₊r₊²h′₊ + κ₋r₋²h′₋ (CHECKED, for any wall). Without charge T must fall between the horizons, which is Theorem 3.1. The charge term shows how charge can pay the bill instead, as in `PARTICLES.md` section 3.
+- **Reading through the first law (CHECKED without charge).** dM = κ₊r₊h′ dr₊, so h′ at the horizon is the entropy per quarter area, dS/d(A/4), and κ₊Z₊r₊² = T_H dS/d ln r₊ with T_H = κ₊/2π. The outer term of the sum rule is the Hawking temperature times the logarithmic derivative of the entropy. Whether Z on the horizon is dS/d(A/4) in the general setting of Theorem 3.4 is OPEN.
+
+### 2.7 With a cosmological constant (COMPUTED, CHECKED, HAND)
+
+orda-aska left the de Sitter version open. A cosmological constant enters the reduced system only as a constant added to H, so the predictions of section 2.4 should hold unchanged with the new r₋ and κ₋. They do (COMPUTED, βΛ = 0.05):
+
+| γ/κ | M_v/μ₀ | d ln W/dv ÷ κ | d ln R_VV/dv ÷ κ | Predicted | R_VV |
+|---|---|---|---|---|---|
+| 0.35 | 0.6500 | −0.6567 | −0.3067 | −0.3067 | bounded |
+| 0.65 | 0.3500 | −0.3536 | +0.2964 | +0.2964 | diverges |
+
+So what matters is γ/κ₋, and the two rates are set by different scales.
+
+- **κ₋ is set by the wall.** For M well above √β the inner horizon sits at r₋ ≈ √β with κ₋√β → 1 (CHECKED: 0.87 at M = 2√β, 0.9993 at 5√β).
+- **The decay rate is set outside**, by the mass and by Λ. A field that decays like e^{−αv} gives a flux with γ = 2α. For the modes of the cosmological horizon α = κ_c for ℓ = 1 and 2κ_c for ℓ = 0, taken from the spectrum of pure de Sitter space (KNOWN, from memory). Every such rate is at most of order 1/M.
+- **Result (CHECKED).** For M ≥ 1.6√β and every Λ with three horizons, 4κ_c/κ₋ ≤ 0.28, below the threshold 1/2. Only within a few per cent of the smallest mass, where κ₋ → 0, does the ratio pass through the divergent window (2.15, 0.59, 0.30 at M = 0.98, 1.00, 1.05 √β for βΛ = 0.001).
+
+In general relativity a charged black hole in de Sitter space keeps a singular Cauchy horizon except close to extremality (Cardoso and co-authors). With the logarithmic wall it is the other way round in spherical symmetry: the tidal curvature stays bounded for every black hole well above the wall scale, and the divergent case is confined to the smallest masses.
+
+Limits: the decay rates are those of general relativity outside the black hole, used as a stand-in. The quasinormal modes of this theory were not computed. In the bounded window the mass still grows linearly and W → 0, so the twist modes still break, as `ROTATION.md` shows.
+
+### 2.8 What this means for determinism (OPEN)
 
 For any bounded-curvature wall the metric is at least C¹ at the Cauchy horizon. The formulation of strong cosmic censorship due to Christodoulou, which asks that the metric not extend with square-integrable Christoffel symbols, then fails on geometric grounds. In general relativity it is mass inflation that makes that formulation plausible.
 
@@ -231,14 +271,35 @@ physics0 #25 shows that the constant is sharp. The divergence can still be repla
 
 By the chain rule (physics0 #25 Theorem 1.2), D(μ‖Πμ) = D(μ‖Π_∨μ) + D(Π_∨μ‖Πμ), so the new bound is never worse, and the part of the hidden entropy below the refinement does not count. On 300 random cases the two exact statements hold in rational arithmetic, and the refined divergence is on average 0.45 of the full one.
 
-Two consequences.
+For a point mass, the full bound uses ln|block|. The refined one uses ln(|B_i|/|B_i ∩ Φ⁻¹B_j|), which is zero when the block maps into a single block. The coarse law is then exact although all the entropy is hidden.
+
+The exact half, that the defect sees μ only through its averages over the refinement, is compiled in Lean (LEAN): `defect_refined`, `one_step_defect_refined` and `defect_blind_below_refinement` in [`lean/RefinedDefect.lean`](lean/RefinedDefect.lean), with no axioms. The file imports the package of #103 and is offered to it. The Pinsker step needs the logarithm and stays outside.
+
+### 6.2 Many steps: where memory enters and where it does not (CHECKED)
 
-- For a point mass, the full bound uses ln|block|. The refined one uses ln(|B_i|/|B_i ∩ Φ⁻¹B_j|), which is zero when the block maps into a single block. The coarse law is then exact although all the entropy is hidden.
-- Over t steps the error depends only on the refinement P ∨ Φ⁻¹P ∨ … ∨ Φ^{−t}P. These are the partitions whose entropy rate defines the Kolmogorov–Sinai entropy. So the growth of the coarse error is controlled by the same object as the dynamical entropy in section 6 of physics0 #25 (OPEN: the t-step statement is not checked here).
+Let X_t be the block at time t when the start is drawn from μ. The law P of the path X₀…X_T is the list of masses of the cells of P ∨ Φ⁻¹P ∨ … ∨ Φ^{−T}P. The coarse law is the Markov chain Q with kernel K(a, b) = |B_a ∩ Φ⁻¹B_b|/|B_a|, started from πμ.
 
-This is the approximate form of strong lumpability for Markov chains, and it bears on the open problem of error bounds for Mori–Zwanzig closures in reduced models.
+**The one-step mismatch is a relative entropy of transition probabilities.** With ν = Φ^tμ,
 
-### 6.2 Where the other identities sit (KNOWN)
+    m_t = D(Π_∨ν‖Πν) = Σ_a P(X_t = a) · D( P(X_{t+1} | X_t = a) ‖ K(a, ·) ).
+
+**The error of the coarse marginal has no memory term.** By the telescope identity of #103 (`defect_telescope` in its Lean package), and because K does not increase the ℓ¹ distance,
+
+    ‖πΦ^Tμ − K^Tπμ‖₁ ≤ Σ_{t<T} √(2 m_t).
+
+**Memory enters the law of paths, as a conditional mutual information.**
+
+    D(P‖Q) = Σ_t m_t + Σ_t I(X_{t+1}; X₀…X_{t−1} | X_t),     ‖πΦ^Tμ − K^Tπμ‖₁ ≤ ‖P − Q‖₁ ≤ √(2 D(P‖Q)).
+
+All of this holds on 300 random cases with T up to 4, the identities exactly. Memory is 72% of D(P‖Q) on average. Neither bound is always the better one: the second wins in 74 cases.
+
+- **Memory can be large while the marginal is exact.** Four points on a ring, two blocks of neighbours, uniform law: every m_t is zero and the coarse marginal is exact at all times, but only 4 of the 8 two-step block paths occur. So for this start the coarse marginal is exact although the hidden part feeds back, PUQ ≠ 0. The condition of #103's `no_memory` is what makes the coarse law closed for every start; a given start can need less.
+- **The second sum is the information-theoretic size of the Mori–Zwanzig memory term** of #103 section 3.2: the part of the next block that the past predicts and the present block does not.
+- Both bounds depend on μ only through its averages over the T-step refinement. The growth of D(P‖Q) per step is the cross-entropy rate of the coarse law minus the entropy rate of the block process, and for a generating partition the latter is the Kolmogorov–Sinai entropy (KNOWN). That is the link to section 6 of physics0 #25.
+
+This is the approximate form of strong lumpability for Markov chains, and it bears on the open problem of error bounds for Mori–Zwanzig closures in reduced models. Bounds of this kind are standard in information theory. No novelty is claimed.
+
+### 6.3 Where the other identities sit (KNOWN)
 
 | Result | Known as | Open question it touches |
 |---|---|---|
@@ -256,33 +317,51 @@ The gradient-flow result bears on the transcript's starting point. An equilibriu
 - **#103 Theorem 3.5 and physics0 #25 Theorem 6.1 are Wallstrom's objection.** The Madelung equations hold for any winding, and integer circulation is a separate condition. Wallstrom raised this in 1994 against deriving the Schrödinger equation from hydrodynamic or stochastic mechanics, and it is still the standard test for such programmes.
 - **#102 Theorem 3 and #103 Theorem 2.1 match the interior of hairy black holes.** Brihaye, Herdeiro and Radu argue that Kerr black holes with synchronised hair have no regular inner horizon, for the reason given in both packages: synchronisation cannot hold at both horizons.
 - The Newtonian limit of the transcript's system is the Schrödinger–Poisson system of fuzzy dark matter, where quantised vortex lines with empty cores are studied (Hui and co-authors). That is where the vortex ideas have observational content.
+- **Two pointers for the Dirac step in #102's `PARTICLES.md`** (KNOWN, from memory).
+  - The hydrodynamic form of the Pauli and Dirac equations is due to Takabayasi, and to Bohm, Schiller and Tiomno. In the Gordon decomposition the current splits into a convection part and a magnetisation part, and g = 2 is the weight of the second. So the fluid form already contains the factor that the scalar wave lacks.
+  - For a spinor fluid the velocity is not a gradient. Its curl is fixed by the spin texture, as in the Mermin–Ho relation for superfluid ³He-A. Wallstrom's objection then changes form: the extra condition is no longer integer winding around empty cores, but a local relation between vorticity and spin. The winding theorem of physics0 #25 section 6 would need restating for that case.
 
 ## 8. What to do next, in order of expected value
 
-1. **Test (∗) of `ROTATION.md` in a non-polynomial four-dimensional theory.** Both negative results on rotation rest on the Lovelock-type form of the twist-mode action. If a non-polynomial theory has a different angular coupling, the interval 1/3 < σ < P of section 2.5 may close. This is the one place where the tamed inner horizon could still survive.
-2. **A scattering matter model in spherical symmetry.** The dust energy diverges at the Cauchy horizon while the geometry stays smooth. A scalar field in the same reduced system would show whether the decay of the coupling survives backscatter.
-3. **De Sitter version of section 2.4.** Add a cosmological constant to the repaired wall and compute the decay rate of perturbations and κ₋. This asks whether the bounded window γ/κ₋ < 1/2 is reached.
-4. **Extend #102's spherical theorem** to exponential tails, to soft walls (section 2.5) and to rays that start below r₋. The numerics say all three hold.
-5. **The t-step form of the refined bound** (section 6.1), and its quantum version with Π a conditional expectation.
-6. **The r⁻⁴ coefficient** against arXiv:2602.13694 (section 3).
+1. **Whether the non-polynomial four-dimensional theories have twist modes of the form (†).** Theorem 3.4 of `ROTATION.md` answered most of the first item of the previous list. What is left is this, and the case with charge or crossing flux outside Lovelock-type theories.
+2. **Quasinormal modes of the logarithmic wall in de Sitter space.** Section 2.7 uses the rates of general relativity as a stand-in. The spherical sector is well posed, so the ℓ = 0 rate can be computed.
+3. **A scattering matter model in spherical symmetry.** The dust energy diverges at the Cauchy horizon while the geometry stays smooth. A scalar field in the same reduced system would show whether the decay of the coupling survives backscatter.
+4. **Extend #102's spherical theorem** to exponential tails, to soft walls (section 2.5) and to a cosmological constant. The numerics say all three hold. orda-aska has marked the soft-wall proof as free.
+5. **Whether Z on the horizon is dS/d(A/4) in general** (section 2.6). If so, the sum rule is a statement about temperature and entropy alone.
+6. **The quantum version of section 6**, with Π a conditional expectation, and a Lean proof of the telescope bound from `orbit_telescope` in #103.
+7. **The r⁻⁴ coefficient** against arXiv:2602.13694 (section 3).
+
+orda-aska is working on the Dirac field in place of the scalar wave.
 
 ## 9. Reproduction, sources and limits
 
 ```bash
 python3 -m pip install "sympy==1.14.0" numpy
-python3 -I -B check_connections.py      # about 15 s, 25 checks
-python3 -I -B regularity_ladder.py      # about 2 min on 4 cores, three tests
+python3 -I -B check_connections.py      # about 15 s, 36 checks
+python3 -I -B regularity_ladder.py      # about 2 min on 4 cores, four tests
 ```
 
-`regularity_ladder.py` uses the integration scheme of `inner_horizon.py` from continuum #102 with other wall functions and flux laws. The files here do not depend on the other branches, and no path collides with them.
+The Lean file needs the package of continuum #103. From a checkout of that branch at `59ac112`, with Lean 4.36.0:
+
+```bash
+cd studies/entropic-madelung-equilibrium/analysis/lean4
+cp <this folder>/lean/RefinedDefect.lean EntropicMadelung/
+lake build --wfail EntropicMadelung.RefinedDefect
+```
+
+It builds with no warnings, passes `leanchecker --fresh`, and its five theorems use no axioms.
+
+`regularity_ladder.py` uses the integration scheme of `inner_horizon.py` from continuum #102 with other wall functions and flux laws. The Python files do not depend on the other branches, and no path collides with them.
 
 **Limits.**
 
-- Sections 2.3 to 2.5 are numerical, at one set of parameters and one resolution, on the last outgoing ray. The Hölder statement in 2.3 and the reading in 2.6 are derived from #102's estimates and inherit their status.
-- Sections 2.4 and 2.5 are outside the hypotheses of #102's theorem. In 2.5 the charge is added by analogy with #102's general relativity run, assuming a minimally coupled Maxwell field.
+- Sections 2.3 to 2.5 and the table in 2.7 are numerical, at one set of parameters and one resolution, on the last outgoing ray. The Hölder statement in 2.3 and the reading in 2.8 are derived from #102's estimates and inherit their status.
+- Sections 2.4, 2.5 and 2.7 are outside the hypotheses of #102's theorem. In 2.5 the charge is added by analogy with #102's general relativity run, assuming a minimally coupled Maxwell field.
 - The spin-2 mass on the second vacuum (4.3) and the Palatini reduction for m ≠ 0 are not machine-checked. For m ≠ 0 the Palatini metric equation still forces X to be a multiple of the identity, now depending on the density, which suggests general relativity with a modified scalar potential.
 - The rotating statement in section 3 is about the Kerr background, which is not a solution of the three-block theory.
-- The refined bound of section 6.1 is checked for one step.
+- The sum rule of section 2.6 is derived by hand from (‡) of #102 and inherits the assumptions of its Theorem 3.4. Only the Lovelock-type form is machine-checked.
+- Section 2.7 takes decay rates from general relativity. They were not computed in this theory.
+- The bounds of section 6.2 are checked on random finite cases with at most four steps. Only the one-step identity is in Lean.
 
 **Sources.** arXiv was not reachable from this environment. The first group was confirmed on 2026-12-29 through search summaries of abstracts. The second group is cited from memory and was not re-read. All of them need checking against the text before publication.
 
@@ -301,7 +380,7 @@ Confirmed through search summaries:
 - Brihaye, Herdeiro, Radu, *Inside black holes with synchronized hair*, [arXiv:1605.08901](https://arxiv.org/abs/1605.08901)
 - Cardoso et al., *Quasinormal modes and strong cosmic censorship*, [arXiv:1711.10502](https://arxiv.org/abs/1711.10502)
 
-Cited by the other packages and not checked here: Gohar, [arXiv:2610.19106](https://arxiv.org/abs/2610.19106); Fernandes, [arXiv:2504.07692](https://arxiv.org/abs/2504.07692); Takahashi and Soda, [arXiv:1008.1385](https://arxiv.org/abs/1008.1385); Peng, Tao, Zhu, Cai, [arXiv:2611.06460](https://arxiv.org/abs/2611.06460).
+Cited by the other packages and not checked here: Herdeiro, Perapechka, Radu, Shnir, [arXiv:2111.14475](https://arxiv.org/abs/2111.14475); Gohar, [arXiv:2610.19106](https://arxiv.org/abs/2610.19106); Fernandes, [arXiv:2504.07692](https://arxiv.org/abs/2504.07692); Takahashi and Soda, [arXiv:1008.1385](https://arxiv.org/abs/1008.1385); Peng, Tao, Zhu, Cai, [arXiv:2611.06460](https://arxiv.org/abs/2611.06460).
 
 From memory:
 
@@ -310,6 +389,8 @@ From memory:
 - Poisson and Israel (1990) and Ori (1991) on mass inflation; Christodoulou's formulation of strong cosmic censorship
 - Jacobson (1995, 2015); Lashkari, McDermott, Van Raamsdonk (2013); Faulkner et al. (2013); Lashkari and Van Raamsdonk (2015)
 - Šafránek, Deutsch, Aguirre (2019) on observational entropy; Baumgratz, Cramer, Plenio (2014) on coherence
-- Kemeny and Snell on lumpable Markov chains
+- Kemeny and Snell on lumpable Markov chains; Geiger and Temmel (2014) on lumpings and relative entropy rates
+- Takabayasi (1957) and Bohm, Schiller, Tiomno (1955) on spinor fluids; Mermin and Ho (1976) on circulation and texture
+- Brady, Chambers, Krivan, Laguna (1997) on the decay of fields in Schwarzschild–de Sitter space
 - Grmela and Öttinger (1997) on GENERIC; Visser (2011) on conservative entropic forces; Carney et al. (2025) on entropic forces in quantum mechanics
 - Wallstrom (1994); Sorkin (1994); Hui et al. (2021) on vortices in light dark matter
=== studies/entropic-madelung-equilibrium/connections/check_connections.py ===
@@ -1,4 +1,4 @@
-"""Symbolic checks for CONNECTIONS.md (sympy 1.14.0, about 15 s).
+"""Symbolic and exact-arithmetic checks for CONNECTIONS.md (sympy 1.14.0 and numpy, about 15 s).
 
 Each check is an identity or an exact inequality used in the bridges of CONNECTIONS.md.
 The proofs and the readings of the literature are not machine-checked.
@@ -316,5 +316,213 @@ def kl(a, b):
       "side is infinite because Phi mu has mass where Pi mu has none",
       sp.simplify(gain - sp.log(2)) == 0 and any(m > 0 and q == 0 for m, q in zip(moved, averaged)))
 
+# ---------------------------------------------------------------------------------------
+# B11. Many steps: the coarse error is a sum of one-step mismatches, and memory enters only the path law.
+#      X_t is the block at time t. P is the law of the block path under mu, Q is the Markov model
+#      built from the coarse law, K(a, b) = |B_a n Phi^-1 B_b| / |B_a|.
+# ---------------------------------------------------------------------------------------
+import itertools
+
+rng = random.Random(11)
+exact, bounds, tighter, cases, share = True, True, 0, 0, []
+for _ in range(300):
+    size, blocks, steps = rng.choice([6, 8, 9, 12]), rng.choice([2, 3]), rng.choice([2, 3, 4])
+    label = [i % blocks for i in range(size)]
+    rng.shuffle(label)
+    perm = list(range(size))
+    rng.shuffle(perm)
+    weights = [Fraction(rng.randint(0, 9)) for _ in range(size)]
+    if not sum(weights):
+        continue
+    law = [x / sum(weights) for x in weights]
+    count = [label.count(a) for a in range(blocks)]
+    kernel = [[Fraction(sum(label[i] == a and label[perm[i]] == b for i in range(size)), count[a])
+               for b in range(blocks)] for a in range(blocks)]
+
+    def project(m):
+        out = [Fraction(0)] * blocks
+        for i in range(size):
+            out[label[i]] += m[i]
+        return out
+
+    def evolve(m):
+        out = [Fraction(0)] * size
+        for i in range(size):
+            out[perm[i]] += m[i]
+        return out
+
+    def model(q):
+        return [sum(q[a] * kernel[a][b] for a in range(blocks)) for b in range(blocks)]
+
+    def average(m, cells):
+        total, number = {}, {}
+        for i in range(size):
+            total[cells[i]] = total.get(cells[i], 0) + m[i]
+            number[cells[i]] = number.get(cells[i], 0) + 1
+        return [total[cells[i]] / number[cells[i]] for i in range(size)]
+
+    def kl(a, b):
+        return sum(float(x) * math.log(float(x) / float(y)) for x, y in zip(a, b) if x > 0)
+
+    orbit = [list(range(size))]
+    laws, coarse = [law], project(law)
+    for _ in range(steps):
+        orbit.append([perm[i] for i in orbit[-1]])
+        laws.append(evolve(laws[-1]))
+        coarse = model(coarse)
+    path = [tuple(label[points[i]] for points in orbit) for i in range(size)]
+    error = [x - y for x, y in zip(project(laws[-1]), coarse)]
+
+    # (a) telescope of PR #103: error = sum_s K^(T-1-s) R(Phi^s mu), with R nu = pi Phi nu - K pi nu
+    telescope = [Fraction(0)] * blocks
+    for s_ in range(steps):
+        defect = [x - y for x, y in zip(project(evolve(laws[s_])), model(project(laws[s_])))]
+        for _ in range(steps - 1 - s_):
+            defect = model(defect)
+        telescope = [x + y for x, y in zip(telescope, defect)]
+    exact &= telescope == error
+    # (b) the error sees mu only through the cells of P v Phi^-1 P v ... v Phi^-T P
+    refined = average(law, path)
+    for _ in range(steps):
+        refined = evolve(refined)
+    exact &= project(refined) == project(laws[-1])
+
+    # one-step mismatch m_t = D(Pi_join nu || Pi nu) at nu = Phi^t mu; it is the relative entropy of the true
+    # transition probabilities of the block process to the kernel K
+    mismatch = []
+    for nu in laws[:-1]:
+        joined = average(nu, [(label[i], label[perm[i]]) for i in range(size)])
+        m_t = kl(joined, average(nu, label))
+        weight, conditional = project(nu), 0.0
+        for a in range(blocks):
+            if weight[a]:
+                true = [sum(nu[i] for i in range(size) if label[i] == a and label[perm[i]] == b) / weight[a]
+                        for b in range(blocks)]
+                conditional += float(weight[a]) * kl(true, kernel[a])
+        bounds &= abs(m_t - conditional) < 1e-12
+        mismatch.append(m_t)
+
+    path_law = {}
+    for i in range(size):
+        path_law[path[i]] = path_law.get(path[i], 0) + law[i]
+
+    def markov(word):
+        q = project(law)[word[0]]
+        for a, b in zip(word, word[1:]):
+            q *= kernel[a][b]
+        return q
+
+    def entropy(index):
+        marginal = {}
+        for word, weight in path_law.items():
+            key = tuple(word[j] for j in index)
+            marginal[key] = marginal.get(key, 0) + weight
+        return -sum(float(x) * math.log(float(x)) for x in marginal.values() if x > 0)
+
+    divergence = sum(float(x) * math.log(float(x) / float(markov(word))) for word, x in path_law.items() if x > 0)
+    # memory at step t: the conditional mutual information I(X_{t+1}; X_0..X_{t-1} | X_t)
+    memory = [entropy(range(t + 1)) + entropy([t, t + 1]) - entropy([t]) - entropy(range(t + 2)) for t in range(steps)]
+    bounds &= all(x > -1e-12 for x in memory) and abs(divergence - sum(mismatch) - sum(memory)) < 1e-10
+    distance = float(sum(abs(x) for x in error))
+    variation = float(sum(abs(path_law.get(word, 0) - markov(word))
+                          for word in itertools.product(range(blocks), repeat=steps + 1)))
+    by_steps, by_paths = sum(math.sqrt(2 * x) for x in mismatch), math.sqrt(2 * max(divergence, 0.0))
+    bounds &= distance <= by_steps + 1e-12 and distance <= variation + 1e-12 and variation <= by_paths + 1e-12
+    cases += 1
+    tighter += by_paths < by_steps
+    if divergence > 1e-9:
+        share.append(sum(memory) / divergence)
+check("B11a the T-step error equals the telescope sum of one-step defects and depends on mu only through the cells of "
+      f"the T-step refinement  [{cases} random cases, exact]", exact and cases > 250)
+check("B11b ||error||_1 <= sum_t sqrt(2 m_t), with m_t the one-step mismatch of B10 at time t; no memory term enters",
+      bounds)
+check("B11c D(path law || Markov model) = sum_t m_t + sum_t I(X_{t+1}; past | X_t), and ||error||_1 <= sqrt(2 D)"
+      f"  [memory is {sum(share) / len(share):.0%} of D on average; this bound is the tighter one in {tighter} cases]",
+      bounds and 0 < tighter < cases)
+# under the uniform law every mismatch vanishes and the coarse marginal is exact, yet the block process has memory
+label, perm = [0, 0, 1, 1], [1, 2, 3, 0]
+paths = [tuple(label[x] for x in (i, perm[i], perm[perm[i]])) for i in range(4)]
+first_order = all(sum(label[i] == a and label[perm[i]] == b for i in range(4)) == 1 for a in (0, 1) for b in (0, 1))
+check("B11d rotation of four points, blocks {0,1},{2,3}, uniform law: K is the fair coin and the coarse marginal is "
+      "exact, but only 4 of the 8 two-step block paths occur, so the block process is not that Markov chain",
+      first_order and len(set(paths)) == 4)
+
+# ---------------------------------------------------------------------------------------
+# B12. Cross-checks of ROTATION.md Theorem 3.4 and PARTICLES.md in PR #102, and a sum rule.
+# ---------------------------------------------------------------------------------------
+QQ, aa_, JJ = sp.symbols("Q a J", real=True)
+psi_f, w_f = sp.Function("psi"), sp.Function("w")
+H_charged = 2 * MM / rr**3 - QQ**2 / rr**4
+field = {sp.Derivative(psi_f(rr), rr): w_f(H_charged) * sp.diff(H_charged, rr)}  # psi' = w H'
+f_static = 1 - rr**2 * psi_f(rr)
+T_charged = rr / w_f(H_charged)
+bracket = sp.simplify((rr**4 / w_f(H_charged) * sp.diff(f_static / rr**2, rr)).subs(field))
+check("B12a equation (++) of ROTATION.md for any wall: h' r^4 (f/r^2)' = 6M - 4Q^2/r - 2T, so its derivative is "
+      "-2T' + 4Q^2/r^2. Without charge the twist coefficient is T'",
+      sp.simplify(bracket - (6 * MM - 4 * QQ**2 / rr - 2 * T_charged)) == 0)
+# sum rule: integrate (++) between two horizons, where r^2 psi = 1 and kappa = |f'|/2
+slope = sp.simplify(sp.diff(f_static, rr).subs(field).subs(psi_f(rr), 1 / rr**2))
+check("B12b sum rule: at a horizon kappa r^2 h' = +-(3M - 2Q^2/r - T), so between two horizons "
+      "T(r_-) - T(r_+) + 2Q^2(1/r_- - 1/r_+) = kappa_+ r_+^2 h'_+ + kappa_- r_-^2 h'_-  (> 0)",
+      sp.simplify(slope / 2 * rr**2 / w_f(H_charged) - (3 * MM - 2 * QQ**2 / rr - T_charged)) == 0)
+h_f, h0, h1 = sp.Function("h"), sp.Symbol("h0"), sp.Symbol("h1", positive=True)  # h and h' at psi = 1/r_+^2
+growth = sp.diff(rr**3 * h_f(1 / rr**2) / 2, rr).replace(lambda e: isinstance(e, sp.Subs), lambda e: h1)
+growth = growth.subs(h_f(1 / rr**2), h0)
+kappa_plus = (slope / 2).subs(QQ, 0).subs(w_f(2 * MM / rr**3), 1 / h1).subs(MM, rr**3 * h0 / 2)
+first_law = growth - kappa_plus * rr * h1
+check("B12c first law without charge: dM = kappa r_+ h'(1/r_+^2) dr_+, so dS/dr_+ = 2 pi r_+ h' and the horizon value "
+      "of h' is the entropy per quarter area, dS/d(A/4)", sp.simplify(first_law) == 0 and growth.has(h1))
+sigma_s = sp.Symbol("sigma_l", positive=True)
+dlnH = sp.simplify(rr * sp.diff(H_charged, rr) / H_charged)
+check("B12d with charge d ln T/d ln r = 1 - sigma (3 - Q^2/(2Mr - Q^2)) (PARTICLES.md section 3), and for the "
+      "logarithm it is positive everywhere exactly when Q^6 > (2187/1024) beta M^4",
+      sp.simplify(1 + sigma_s * dlnH - (1 - sigma_s * (3 - QQ**2 / (2 * MM * rr - QQ**2)))) == 0
+      and sp.simplify((6 * MM / rr**3 - 4 * QQ**2 / rr**4).subs(rr, 8 * QQ**2 / (9 * MM))
+                      - sp.Rational(2187, 1024) * MM**4 / QQ**6) == 0
+      and sp.simplify(sp.diff(6 * MM / rr**3 - 4 * QQ**2 / rr**4, rr).subs(rr, 8 * QQ**2 / (9 * MM))) == 0)
+omega, alpha_m = aa_ * psi_f(rr), aa_ * QQ / rr
+first = (rr**4 / w_f(H_charged) * sp.diff(omega, rr)).subs(field) - (4 * QQ * alpha_m - 6 * aa_ * MM)
+second = sp.diff(f_static * sp.diff(alpha_m, rr), rr) - (2 * alpha_m / rr**2 + QQ * sp.diff(omega, rr))
+check("B12e g = 2 for every wall (PARTICLES.md Theorem 1): omega = a psi and A_phi = a Q/r solve both first-order "
+      "equations with J = a M, whatever w is", sp.simplify(first) == 0 and sp.simplify(second.doit()) == 0)
+
+# ---------------------------------------------------------------------------------------
+# B13. Logarithmic wall with a cosmological constant: kappa_- is set by the wall, not by the mass.
+# ---------------------------------------------------------------------------------------
+import numpy as np
+
+
+def de_sitter(mass, cosmological, b=1.0):
+    def f(x):
+        return 1 + x**2 * np.expm1(-b * (2 * mass / x**3 + cosmological / 3)) / b
+
+    grid = np.geomspace(0.3, 400.0, 40001)
+    values, roots = f(grid), []
+    for i in np.nonzero(values[:-1] * values[1:] < 0)[0]:
+        lo, hi = grid[i], grid[i + 1]
+        for _ in range(60):
+            mid = (lo + hi) / 2
+            lo, hi = (mid, hi) if f(lo) * f(mid) > 0 else (lo, mid)
+        roots.append(lo)
+    return roots, [abs(f(x * (1 + 1e-6)) - f(x * (1 - 1e-6))) / (4e-6 * x) for x in roots]
+
+
+worst, wall_scale, seen = 0.0, [], 0
+for mass in (1.6, 2.0, 3.0, 5.0, 10.0, 30.0):
+    for cosmological in np.geomspace(1e-5, 0.3, 40):
+        roots, kappas = de_sitter(mass, cosmological)
+        if len(roots) == 3:
+            seen += 1
+            worst = max(worst, 4 * kappas[2] / kappas[0])
+            wall_scale.append((mass, kappas[0]))
+near = [4 * de_sitter(mass, 1e-3)[1][2] / de_sitter(mass, 1e-3)[1][0] for mass in (0.98, 1.0, 1.05)]
+check(f"B13a for M >= 1.6 sqrt(beta) and every Lambda with three horizons ({seen} cases), 4 kappa_c/kappa_- <= "
+      f"{worst:.2f} < 1/2: exponential tails set by the cosmological horizon lie in the lower bounded window",
+      seen > 100 and worst < 0.5)
+check("B13b kappa_- sqrt(beta) -> 1 as the mass grows (0.87 at M = 2, 0.9993 at M = 5), and near the smallest "
+      f"mass the ratio passes through the divergent window: {near[0]:.2f}, {near[1]:.2f}, {near[2]:.2f} at "
+      "M = 0.98, 1.00, 1.05 for beta Lambda = 0.001",
+      all(abs(k - 1) < 1e-3 for m_, k in wall_scale if m_ >= 5) and near[0] > 2 > near[1] > 0.5 > near[2])
+
 print(f"\n{sum(RESULTS)}/{len(RESULTS)} checks passed")
 sys.exit(0 if all(RESULTS) else 1)
=== studies/entropic-madelung-equilibrium/connections/regularity_ladder.py ===
@@ -1,4 +1,4 @@
-"""Three tests of the saturation criterion of PR #102 on inputs that PR did not try (numpy, about 2 min on 4 cores).
+"""Four tests of the saturation criterion of PR #102 on inputs that PR did not try (numpy, about 2 min on 4 cores).
 
 Field equation h(psi) = H with H = 2M/r^3, written through the saturation curve psi(H) and the
 coupling w = d psi/dH = 1/h'. The integration scheme is the one of inner_horizon.py in PR #102
@@ -16,10 +16,15 @@
 
 Test 3, soft walls. Coupling w = (1 + beta H)^-sigma with sigma < 1, so the curvature is not bounded,
 with charge so that an inner horizon exists (H = 2M/r^3 - Q^2/r^4, as in the general relativity run
-of PR #102) and L = v^-P. sigma <= 1/3 is the condition T' >= 0 of ROTATION.md in PR #102, which is
-stated there for uncharged black holes; the column below applies it to the wall function only.
+of PR #102) and L = v^-P. The twist modes of PR #102 are healthy where T = r/w increases with r. With
+charge that is d ln T/d ln r = 1 - sigma_local (3 - Q^2/(2 M r - Q^2)) >= 0 (PARTICLES.md, section 3),
+which tends to sigma <= 1/3 as the mass grows. The column below evaluates it at the end of the run.
     Prediction: M ~ v^(1/sigma) and R_VV ~ v^(P + (2 - 3 sigma)/sigma). sigma -> 0 is general relativity.
 
+Test 4, cosmological constant. Logarithmic wall with H = 2M/r^3 + Lambda/3 and exponential tails, which
+is what a black hole in de Sitter space has. Lambda shifts H by a constant, so the predictions of
+Test 2 should hold unchanged, with kappa and r_- of the new static solution.
+
     python3 -I -B regularity_ladder.py
 """
 import sys
@@ -32,15 +37,22 @@
 SOFT_BETA, SOFT_CHARGE2, SOFT_P_START = 0.1, 0.9, 0.005
 
 
+def soft(kind):
+    return isinstance(kind, tuple) and kind[0] == "soft"
+
+
 def geometry(kind, r, m):
     """Return F = r^2 psi - 1, f_r at fixed M, and w = d psi/dH."""
-    if isinstance(kind, tuple):  # ("soft", sigma)
+    if soft(kind):  # ("soft", sigma)
         sigma = kind[1]
         s = 1 + SOFT_BETA * (2 * m / r**3 - SOFT_CHARGE2 / r**4)
         psi, w = (s ** (1 - sigma) - 1) / (SOFT_BETA * (1 - sigma)), s**-sigma
         return r**2 * psi - 1, -2 * r * psi + w * (6 * m / r**2 - 4 * SOFT_CHARGE2 / r**3), w
     y = 2 * m / r**3
-    if kind == "log":
+    if isinstance(kind, tuple):  # ("ds", Lambda): the constant shifts H but not its derivative
+        h = y + kind[1] / 3
+        psi, w = -np.expm1(-BETA * h) / BETA, np.exp(-BETA * h)
+    elif kind == "log":
         psi, w = -np.expm1(-BETA * y) / BETA, np.exp(-BETA * y)
     else:
         s = 1 + (BETA * y) ** kind
@@ -49,7 +61,7 @@ def geometry(kind, r, m):
 
 
 def inner_horizon(kind):
-    grid = np.linspace(0.2 if isinstance(kind, tuple) else 0.05, 2, 200001)
+    grid = np.linspace(0.2 if soft(kind) else 0.05, 2, 200001)
     f = geometry(kind, grid, np.full_like(grid, MASS))[0]
     lo, hi = next((grid[i], grid[i + 1]) for i in range(len(f) - 1) if f[i] < 0 <= f[i + 1])
     for _ in range(80):
@@ -63,7 +75,7 @@ def run(task):
     kind, law, param, dv, v_end = task
     np.seterr(all="ignore")
     r_minus, kappa, w_minus = inner_horizon(kind)
-    p_start = SOFT_P_START if isinstance(kind, tuple) else P_START
+    p_start = SOFT_P_START if soft(kind) else P_START
     if law == "power":
         ingoing = lambda v: v**-param
         first = lambda v: MASS - v ** (1 - param) / (param - 1)
@@ -136,6 +148,8 @@ def main():
     tasks += [("log", "exp", g, 0.04, 200.0) for g in (0.2, 0.35, 0.5, 0.65, 0.8, 1.5, 2.5)]
     sigmas = (0.25, 1 / 3, 0.5, 2 / 3)
     tasks += [(("soft", sigma), "power", power, 0.05, 600.0) for sigma in sigmas]
+    cosmological = 0.1
+    tasks += [(("ds", cosmological), "exp", g, 0.04, 200.0) for g in (0.35, 0.65)]
     with ProcessPoolExecutor() as pool:
         results = list(pool.map(run, tasks))
     ok = True
@@ -169,20 +183,37 @@ def main():
         print(f"{g:>5.2f} {b[2] / mu0:>9.4f} {pred[0]:>7.4f} {w_rate:>9.4f} {pred[1]:>8.4f} {t_rate:>11.4f} {pred[2]:>8.4f}  {verdict}")
 
     print(f"\nTest 3: soft walls w = (1 + beta H)^-sigma with charge, L = v^-{power:g}. Local exponents on the last ray.")
-    print(f"{'sigma':>6} {"T' >= 0":>12} {'M: pred.':>9}   measured up to v = 600{'':>12} {'R_VV: pred.':>12}   measured")
-    for kind, law, param, r_minus, kappa, mu0, rows in results[11:]:
+    print(f"{'sigma':>6} {'dlnT/dlnr':>12} {'M: pred.':>9}   measured up to v = 600{'':>12} {'R_VV: pred.':>12}   measured")
+    for kind, law, param, r_minus, kappa, mu0, rows in results[11:15]:
         sigma, late = kind[1], rows[3:]
         mass = [np.log(b[1] / a[1]) / np.log(b[0] / a[0]) for a, b in zip(late, late[1:])]
         tidal = [(b[4] - a[4]) / np.log(b[0] / a[0]) for a, b in zip(late, late[1:])]
         targets = (1 / sigma, power + (2 - 3 * sigma) / sigma)
-        health = "yes" if sigma <= 1 / 3 + 1e-12 else "no"
-        print(f"{sigma:>6.3f} {health:>12} {targets[0]:>9.2f}   " + ", ".join(f"{x:.3f}" for x in mass)
+        mass_end, radius_end = rows[-1][1], rows[-1][3]
+        strength = SOFT_BETA * (2 * mass_end / radius_end**3 - SOFT_CHARGE2 / radius_end**4)
+        twist = 1 - sigma * strength / (1 + strength) * (3 - SOFT_CHARGE2 / (2 * mass_end * radius_end - SOFT_CHARGE2))
+        ok &= (twist > 0) == (sigma <= 1 / 3 + 1e-12)
+        print(f"{sigma:>6.3f} {twist:>12.4f} {targets[0]:>9.2f}   " + ", ".join(f"{x:.3f}" for x in mass)
               + f" {targets[1]:>12.2f}   " + ", ".join(f"{x:.3f}" for x in tidal))
         # the approach is from above, with a power-law correction
         for found, target in zip((mass, tidal), targets):
             ok &= all(target < y < x for x, y in zip(found, found[1:])) and found[-1] < target + 0.25
         ok &= all(row[6] < 2e-2 for row in rows)
 
+    print(f"\nTest 4: logarithmic wall with Lambda = {cosmological:g}, L = 0.05 exp(-g kappa v). Rates in units of kappa.")
+    print(f"{'g':>5} {'r_-':>8} {'kappa':>8} {'M_v/mu0':>9} {'pred.':>7} {'dlnW/dv':>9} {'pred.':>8} {'dlnR_VV/dv':>11} {'pred.':>8}  R_VV")
+    for kind, law, g, r_minus, kappa, mu0, rows in results[15:]:
+        a, b = rows[-2], rows[-1]
+        c = (r_minus / b[3]) ** 3
+        w_rate = (b[5] - a[5]) / (b[0] - a[0]) / kappa
+        t_rate = (b[4] - a[4]) / (b[0] - a[0]) / kappa
+        pred = (1 - g, -(1 - g) * c, g - (1 - g) * c)
+        ok &= abs(b[2] / mu0 - pred[0]) < 2e-3 and abs(w_rate - pred[1]) < 2e-3 and abs(t_rate - pred[2]) < 2e-3
+        ok &= all(row[6] < 2e-2 for row in rows)
+        verdict = "bounded" if t_rate < 0 else "diverges"
+        print(f"{g:>5.2f} {r_minus:>8.4f} {kappa:>8.4f} {b[2] / mu0:>9.4f} {pred[0]:>7.4f} {w_rate:>9.4f} {pred[1]:>8.4f} "
+              f"{t_rate:>11.4f} {pred[2]:>8.4f}  {verdict}")
+
     print("\nPASS" if ok else "\nFAIL")
     return 0 if ok else 1
 
