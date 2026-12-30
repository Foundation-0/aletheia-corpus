@@ -7,7 +7,7 @@ These notes work through the five open packages on the entropic Madelung questio
 | Package | Read at | Contents |
 |---|---|---|
 | continuum #101 | `5cc964c` | the transcript and the research target |
-| continuum #102 | `23d10fd` | refutation of the original wall, the repaired wall, rotation, particles |
+| continuum #102 | `89289de` | refutation of the original wall, the repaired wall, rotation, particles, Dirac field, torsion |
 | continuum #103 | `59ac112` | obstruction set, finite-resolution identities, compiled Lean package |
 | gravity #41 | `089a17d` | vacuum stability and Kerr obstructions |
 | physics0 #25 | `fc5c684` | finite-resolution identities |
@@ -25,7 +25,7 @@ Each claim carries a label.
 
 | Idea in the packages | Field it belongs to | What the calculations here add |
 |---|---|---|
-| Repaired logarithmic wall (#102) | Regular black holes from pure gravity; strong cosmic censorship | The coupling switches off at exactly the blueshift rate. The smoothness criterion is confirmed on three further walls. With exponential tails there is a threshold near γ = κ₋/2, and with a cosmological constant every black hole well above the wall scale lies below it (sections 2.2 to 2.4, 2.7) |
+| Repaired logarithmic wall (#102) | Regular black holes from pure gravity; strong cosmic censorship | The coupling switches off at exactly the blueshift rate. The smoothness criterion is confirmed on three further walls. With exponential tails there is a threshold near γ = κ₋/2, and with a cosmological constant every black hole well above the wall scale lies below it. A steady flux, the classical stand-in for a quantum flux, removes the blueshift altogether (sections 2.2 to 2.4, 2.7, 2.8) |
 | The wall breaks the waves (#102, `ROTATION.md`) | Stability of regular black holes | One exponent σ orders all the results. Walls that keep the waves healthy still have mass inflation, at the rate v^{1/σ}, confirmed numerically (section 2.5). The theory-independent no-go of #102 has a sum rule: the integrated defect between the horizons equals κr²Z summed over the two horizons (section 2.6) |
 | Repaired wall against Bianconi's operator | Gravity from Entropy | The wall variable ψ is an eigenvalue of the Riemann block. The repaired solution lies inside the full 2-form domain. With rotation the wall shrinks from a sphere to a ring (section 3) |
 | Growing vacuum mode (#102, #103, gravity #41) | Quadratic gravity, Born–Infeld gravity | Third independent confirmation of the weight formula. The scalar block alone is a healthy f(R) model. The Palatini form is healthy but equal to general relativity (section 4) |
@@ -55,7 +55,13 @@ Things found while reading that the authors may want to act on. Items 1 to 4 are
    - I recomputed the axioms of every theorem with a separate script. All 315 entries of `receipts/axioms.tsv` match, and the only axioms anywhere are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`.
    - The sources contain one tactic macro and no `#eval`, `run_cmd`, `initialize` or `unsafe` code.
    - This is a rebuild by another session, not the cross-family audit the README asks for. I did not review how well each Lean statement matches its prose claim, beyond `coarse_gap` and the horizon-profile theorems.
-8. **Fixed in #102 at `23d10fd`:** the ray outside the theorem's region in `inner_horizon.py`, and the citation of Brihaye, Herdeiro and Radu.
+8. **#102 `DIRAC.md`, the theorem of section 3.** orda-aska asked for a check. I went through it by hand and found no error, and `verify_dirac.py` and `verify_torsion.py` pass here.
+   - The flux |R₁|² − |R₂|² is constant because the two cross terms are complex conjugates. That needs ω, λ and m real, as stated.
+   - "It is zero because the field is square-integrable" deserves one more line: square-integrability gives a sequence r_n → ∞ on which |R₁|² + |R₂|² → 0, for |ω| < m and for |ω| ≥ m alike.
+   - At the horizon the regular components are ρ₁ = R₁e^{i∫K/Δ} and ρ₂ = R₂e^{i∫K/Δ}/√Δ. They obey ρ₁′ = (λ + imr)ρ₂ and Δρ₂′ = (2iK − Δ′/2)ρ₂ + (λ − imr)ρ₁, a regular singular point with exponents 0 and −½ + 2iK/Δ′. The smooth branch is fixed by ρ₁(r₊), and the flux forces ρ₁(r₊) = 0. This gives the same conclusion as the Gronwall step, on both sides of r₊, and shows why K(r₊) = 0 makes no difference.
+   - Smoothness may not be needed (HAND). The conserved norm on a slice of constant t has density (|R₁|² + |R₂|²)/Δ up to a regular factor, so square-integrability up to the horizon in that norm already forces both limits to vanish.
+   - I did not check the torsion proof line by line.
+9. **Fixed in #102 at `23d10fd`:** the ray outside the theorem's region in `inner_horizon.py`, and the citation of Brihaye, Herdeiro and Radu.
 
 ## 2. Inner horizons of regular black holes
 
@@ -65,7 +71,7 @@ Field equations of the form h(ψ) = 2M/r³ come from quasi-topological gravity:
 
 1. **The first horn of the transcript's fork is closed in this class.** Di Filippo, Kolář and Kubizňák build regular black holes with κ₋ = 0 in quasi-topological gravity, with a triple inner root. They prove that this is possible only at special values of the mass, in every such theory. #102 Theorem 2(b) gives the reason in one line: a shift of the mass leaves the wall unchanged and makes the root simple.
 2. **The second horn is open.** Frolov and Zelnikov study mass inflation in these black holes with colliding thin null shells. Di Filippo, Kubizňák and Srinivasan argue that such shells do not exist in these theories and conclude that the stability of the inner horizon is unresolved.
-3. Bonanno, Khosravi and Saueressig note that a tamed inner horizon violates strong cosmic censorship. Section 2.8 returns to this.
+3. Bonanno, Khosravi and Saueressig note that a tamed inner horizon violates strong cosmic censorship. Section 2.9 returns to this.
 
 ### 2.2 The coupling switches off at the blueshift rate (HAND, CHECKED, COMPUTED)
 
@@ -174,7 +180,26 @@ In general relativity a charged black hole in de Sitter space keeps a singular C
 
 Limits: the decay rates are those of general relativity outside the black hole, used as a stand-in. The quasinormal modes of this theory were not computed. In the bounded window the mass still grows linearly and W → 0, so the twist modes still break, as `ROTATION.md` shows.
 
-### 2.8 What this means for determinism (OPEN)
+### 2.8 A steady flux removes the blueshift (COMPUTED, HAND)
+
+orda-aska's next candidate is the quantum energy of the vacuum. At a Cauchy horizon the quantum stress tensor behaves like C/V² in the regular coordinate, with C non-zero in general (Hollands, Wald and Zahn) and of either sign (Zilberman, Casals, Ori and Ottewill; KNOWN, from memory). In the advanced time v this is a flux that does not decay. Its classical stand-in is null dust with constant L, the limit γ → 0 of section 2.4. For C > 0 the predictions of that section become very simple, and they hold (COMPUTED):
+
+| L | M_v/μ₀ | Change of the blueshift factor over the last interval | d ln W/dv ÷ κ | Predicted, −c | d ln R_VV/dv ÷ κ |
+|---|---|---|---|---|---|
+| 10⁻⁵ | 1.0018 | 2 × 10⁻⁴ | −1.0139 | −1.0114 | −1.0138 |
+| 10⁻⁴ | 1.0178 | 2 × 10⁻³ | −1.0431 | −1.0191 | −1.0429 |
+
+The small offsets grow with L because the mass on the first ray is no longer constant.
+
+- **The mass at the inner horizon grows at the rate μ₀ = κ₋r₋³/2β whatever the flux is.** Ten times less flux gives the same growth.
+- **The blueshift factor stops growing.** It settles at dv/dV = 2μ₀/L. The weaker the flux, the larger the value, but it is finite. With decaying flux it grows like 1/L (section 2.4), and that growth is all the blueshift there is.
+- **So the regular coordinate V runs to infinity with v.** A steady positive flux pushes the Cauchy horizon to infinite affine distance along outgoing rays, while W and R_VV decay at the rate cκ.
+
+For C < 0 the mass falls along the ray, W grows and the wall weakens. That case was not run. It is the one in which Barceló and co-authors find the inner horizon moving outwards, so it is where the next test in #102 should look first.
+
+Limits: null dust with a prescribed constant flux is not a quantum field. The real flux depends on the state and on the geometry it is changing.
+
+### 2.9 What this means for determinism (OPEN)
 
 For any bounded-curvature wall the metric is at least C¹ at the Cauchy horizon. The formulation of strong cosmic censorship due to Christodoulou, which asks that the metric not extend with square-integrable Christoffel symbols, then fails on geometric grounds. In general relativity it is mass inflation that makes that formulation plausible.
 
@@ -317,28 +342,29 @@ The gradient-flow result bears on the transcript's starting point. An equilibriu
 - **#103 Theorem 3.5 and physics0 #25 Theorem 6.1 are Wallstrom's objection.** The Madelung equations hold for any winding, and integer circulation is a separate condition. Wallstrom raised this in 1994 against deriving the Schrödinger equation from hydrodynamic or stochastic mechanics, and it is still the standard test for such programmes.
 - **#102 Theorem 3 and #103 Theorem 2.1 match the interior of hairy black holes.** Brihaye, Herdeiro and Radu argue that Kerr black holes with synchronised hair have no regular inner horizon, for the reason given in both packages: synchronisation cannot hold at both horizons.
 - The Newtonian limit of the transcript's system is the Schrödinger–Poisson system of fuzzy dark matter, where quantised vortex lines with empty cores are studied (Hui and co-authors). That is where the vortex ideas have observational content.
-- **Two pointers for the Dirac step in #102's `PARTICLES.md`** (KNOWN, from memory).
-  - The hydrodynamic form of the Pauli and Dirac equations is due to Takabayasi, and to Bohm, Schiller and Tiomno. In the Gordon decomposition the current splits into a convection part and a magnetisation part, and g = 2 is the weight of the second. So the fluid form already contains the factor that the scalar wave lacks.
-  - For a spinor fluid the velocity is not a gradient. Its curl is fixed by the spin texture, as in the Mermin–Ho relation for superfluid ³He-A. Wallstrom's objection then changes form: the extra condition is no longer integer winding around empty cores, but a local relation between vorticity and spin. The winding theorem of physics0 #25 section 6 would need restating for that case.
+- **Two notes on #102's `DIRAC.md`** (KNOWN, from memory).
+  - Its section 1 is the Gordon decomposition: the current splits into a convection part and a magnetisation part, and g = 2 is the weight of the second. The fluid form of the Pauli and Dirac equations is due to Takabayasi, and to Bohm, Schiller and Tiomno.
+  - `DIRAC.md` says that the spin of a Dirac fluid does not need the winding condition of physics0 #25. The condition does not disappear. It changes form. For a spinor fluid the velocity is not a gradient, and its curl is fixed by the spin texture, as in the Mermin–Ho relation for superfluid ³He-A. Takabayasi found that the fluid equations are equivalent to the wave equation only with that relation added. So Wallstrom's objection survives as a local condition linking vorticity and spin, in place of integer winding around empty cores.
 
 ## 8. What to do next, in order of expected value
 
 1. **Whether the non-polynomial four-dimensional theories have twist modes of the form (†).** Theorem 3.4 of `ROTATION.md` answered most of the first item of the previous list. What is left is this, and the case with charge or crossing flux outside Lovelock-type theories.
-2. **Quasinormal modes of the logarithmic wall in de Sitter space.** Section 2.7 uses the rates of general relativity as a stand-in. The spherical sector is well posed, so the ℓ = 0 rate can be computed.
-3. **A scattering matter model in spherical symmetry.** The dust energy diverges at the Cauchy horizon while the geometry stays smooth. A scalar field in the same reduced system would show whether the decay of the coupling survives backscatter.
-4. **Extend #102's spherical theorem** to exponential tails, to soft walls (section 2.5) and to a cosmological constant. The numerics say all three hold. orda-aska has marked the soft-wall proof as free.
-5. **Whether Z on the horizon is dS/d(A/4) in general** (section 2.6). If so, the sum rule is a statement about temperature and entropy alone.
-6. **The quantum version of section 6**, with Π a conditional expectation, and a Lean proof of the telescope bound from `orbit_telescope` in #103.
-7. **The r⁻⁴ coefficient** against arXiv:2602.13694 (section 3).
+2. **A negative steady flux** in the reduced system (section 2.8), ahead of the quantum term orda-aska plans to add.
+3. **Quasinormal modes of the logarithmic wall in de Sitter space.** Section 2.7 uses the rates of general relativity as a stand-in. The spherical sector is well posed, so the ℓ = 0 rate can be computed.
+4. **A scattering matter model in spherical symmetry.** The dust energy diverges at the Cauchy horizon while the geometry stays smooth. A scalar field in the same reduced system would show whether the decay of the coupling survives backscatter.
+5. **Extend #102's spherical theorem** to exponential tails, to soft walls (section 2.5) and to a cosmological constant. The numerics say all three hold. orda-aska has marked the soft-wall proof as free.
+6. **Whether Z on the horizon is dS/d(A/4) in general** (section 2.6). If so, the sum rule is a statement about temperature and entropy alone.
+7. **The quantum version of section 6**, with Π a conditional expectation, and a Lean proof of the telescope bound from `orbit_telescope` in #103.
+8. **The r⁻⁴ coefficient** against arXiv:2602.13694 (section 3).
 
-orda-aska is working on the Dirac field in place of the scalar wave.
+orda-aska has finished the Dirac field and torsion, and is on the quantum energy of the vacuum.
 
 ## 9. Reproduction, sources and limits
 
 ```bash
 python3 -m pip install "sympy==1.14.0" numpy
 python3 -I -B check_connections.py      # about 15 s, 36 checks
-python3 -I -B regularity_ladder.py      # about 2 min on 4 cores, four tests
+python3 -I -B regularity_ladder.py      # about 2 min on 4 cores, five tests
 ```
 
 The Lean file needs the package of continuum #103. From a checkout of that branch at `59ac112`, with Lean 4.36.0:
@@ -355,8 +381,8 @@ It builds with no warnings, passes `leanchecker --fresh`, and its five theorems
 
 **Limits.**
 
-- Sections 2.3 to 2.5 and the table in 2.7 are numerical, at one set of parameters and one resolution, on the last outgoing ray. The Hölder statement in 2.3 and the reading in 2.8 are derived from #102's estimates and inherit their status.
-- Sections 2.4, 2.5 and 2.7 are outside the hypotheses of #102's theorem. In 2.5 the charge is added by analogy with #102's general relativity run, assuming a minimally coupled Maxwell field.
+- Sections 2.3 to 2.5 and the tables in 2.7 and 2.8 are numerical, at one set of parameters and one resolution, on the last outgoing ray. The Hölder statement in 2.3 and the reading in 2.9 are derived from #102's estimates and inherit their status.
+- Sections 2.4, 2.5, 2.7 and 2.8 are outside the hypotheses of #102's theorem. In 2.5 the charge is added by analogy with #102's general relativity run, assuming a minimally coupled Maxwell field.
 - The spin-2 mass on the second vacuum (4.3) and the Palatini reduction for m ≠ 0 are not machine-checked. For m ≠ 0 the Palatini metric equation still forces X to be a multiple of the identity, now depending on the density, which suggests general relativity with a modified scalar potential.
 - The rotating statement in section 3 is about the Kerr background, which is not a solution of the three-block theory.
 - The sum rule of section 2.6 is derived by hand from (‡) of #102 and inherits the assumptions of its Theorem 3.4. Only the Lovelock-type form is machine-checked.
@@ -380,7 +406,7 @@ Confirmed through search summaries:
 - Brihaye, Herdeiro, Radu, *Inside black holes with synchronized hair*, [arXiv:1605.08901](https://arxiv.org/abs/1605.08901)
 - Cardoso et al., *Quasinormal modes and strong cosmic censorship*, [arXiv:1711.10502](https://arxiv.org/abs/1711.10502)
 
-Cited by the other packages and not checked here: Herdeiro, Perapechka, Radu, Shnir, [arXiv:2111.14475](https://arxiv.org/abs/2111.14475); Gohar, [arXiv:2610.19106](https://arxiv.org/abs/2610.19106); Fernandes, [arXiv:2504.07692](https://arxiv.org/abs/2504.07692); Takahashi and Soda, [arXiv:1008.1385](https://arxiv.org/abs/1008.1385); Peng, Tao, Zhu, Cai, [arXiv:2611.06460](https://arxiv.org/abs/2611.06460).
+Cited by the other packages and not checked here: Barceló et al., [arXiv:2011.07331](https://arxiv.org/abs/2011.07331); Finster, Kamran, Smoller, Yau, [arXiv:gr-qc/9905047](https://arxiv.org/abs/gr-qc/9905047); Herdeiro, Perapechka, Radu, Shnir, [arXiv:2111.14475](https://arxiv.org/abs/2111.14475); Gohar, [arXiv:2610.19106](https://arxiv.org/abs/2610.19106); Fernandes, [arXiv:2504.07692](https://arxiv.org/abs/2504.07692); Takahashi and Soda, [arXiv:1008.1385](https://arxiv.org/abs/1008.1385); Peng, Tao, Zhu, Cai, [arXiv:2611.06460](https://arxiv.org/abs/2611.06460).
 
 From memory:
 
@@ -392,5 +418,6 @@ From memory:
 - Kemeny and Snell on lumpable Markov chains; Geiger and Temmel (2014) on lumpings and relative entropy rates
 - Takabayasi (1957) and Bohm, Schiller, Tiomno (1955) on spinor fluids; Mermin and Ho (1976) on circulation and texture
 - Brady, Chambers, Krivan, Laguna (1997) on the decay of fields in Schwarzschild–de Sitter space
+- Hollands, Wald, Zahn (2020) on the quantum stress tensor at the Cauchy horizon; Zilberman, Casals, Ori, Ottewill (2022) on its sign in Reissner–Nordström
 - Grmela and Öttinger (1997) on GENERIC; Visser (2011) on conservative entropic forces; Carney et al. (2025) on entropic forces in quantum mechanics
 - Wallstrom (1994); Sorkin (1994); Hui et al. (2021) on vortices in light dark matter
@@ -1,4 +1,4 @@
-"""Four tests of the saturation criterion of PR #102 on inputs that PR did not try (numpy, about 2 min on 4 cores).
+"""Five tests of the saturation criterion of PR #102 on inputs that PR did not try (numpy, about 2 min on 4 cores).
 
 Field equation h(psi) = H with H = 2M/r^3, written through the saturation curve psi(H) and the
 coupling w = d psi/dH = 1/h'. The integration scheme is the one of inner_horizon.py in PR #102
@@ -25,6 +25,12 @@
 is what a black hole in de Sitter space has. Lambda shifts H by a constant, so the predictions of
 Test 2 should hold unchanged, with kappa and r_- of the new static solution.
 
+Test 5, steady flux. Logarithmic wall with L constant in v, the limit g -> 0 of Test 2. A quantum flux
+that behaves like C/V^2 at the Cauchy horizon is constant in v, so this is a classical stand-in for it,
+for C > 0 only.
+    Prediction: M_v -> mu0 whatever L is, the blueshift factor a = dv/(2 dV) saturates at mu0/L,
+    and W and R_VV both decay at the rate c kappa.
+
     python3 -I -B regularity_ladder.py
 """
 import sys
@@ -79,6 +85,9 @@ def run(task):
     if law == "power":
         ingoing = lambda v: v**-param
         first = lambda v: MASS - v ** (1 - param) / (param - 1)
+    elif law == "steady":
+        ingoing = lambda v: param + 0.0 * v
+        first = lambda v: MASS + param * (v - V_START)
     else:
         rate = param * kappa
         ingoing = lambda v: 0.05 * np.exp(-rate * v)
@@ -150,6 +159,7 @@ def main():
     tasks += [(("soft", sigma), "power", power, 0.05, 600.0) for sigma in sigmas]
     cosmological = 0.1
     tasks += [(("ds", cosmological), "exp", g, 0.04, 200.0) for g in (0.35, 0.65)]
+    tasks += [("log", "steady", flux, 0.04, 200.0) for flux in (1e-5, 1e-4)]
     with ProcessPoolExecutor() as pool:
         results = list(pool.map(run, tasks))
     ok = True
@@ -202,7 +212,7 @@ def main():
 
     print(f"\nTest 4: logarithmic wall with Lambda = {cosmological:g}, L = 0.05 exp(-g kappa v). Rates in units of kappa.")
     print(f"{'g':>5} {'r_-':>8} {'kappa':>8} {'M_v/mu0':>9} {'pred.':>7} {'dlnW/dv':>9} {'pred.':>8} {'dlnR_VV/dv':>11} {'pred.':>8}  R_VV")
-    for kind, law, g, r_minus, kappa, mu0, rows in results[15:]:
+    for kind, law, g, r_minus, kappa, mu0, rows in results[15:17]:
         a, b = rows[-2], rows[-1]
         c = (r_minus / b[3]) ** 3
         w_rate = (b[5] - a[5]) / (b[0] - a[0]) / kappa
@@ -214,6 +224,19 @@ def main():
         print(f"{g:>5.2f} {r_minus:>8.4f} {kappa:>8.4f} {b[2] / mu0:>9.4f} {pred[0]:>7.4f} {w_rate:>9.4f} {pred[1]:>8.4f} "
               f"{t_rate:>11.4f} {pred[2]:>8.4f}  {verdict}")
 
+    print("\nTest 5: logarithmic wall, steady flux L. Rates in units of kappa.")
+    print(f"{'L':>7} {'M_v/mu0':>9} {'pred.':>6} {'change of a':>12} {'dlnW/dv':>9} {'pred.':>8} {'dlnR_VV/dv':>11}")
+    for kind, law, flux, r_minus, kappa, mu0, rows in results[17:]:
+        a, b = rows[-2], rows[-1]
+        c = (r_minus / b[3]) ** 3
+        w_rate = (b[5] - a[5]) / (b[0] - a[0]) / kappa
+        t_rate = (b[4] - a[4]) / (b[0] - a[0]) / kappa
+        drift = b[2] / a[2] - 1  # a = M_v / L, so this is the change of the blueshift factor over the last interval
+        tolerance = 300 * flux  # the mass on the first ray grows by 188 L, which moves kappa and r_- a little
+        ok &= abs(b[2] / mu0 - 1) < tolerance and abs(drift) < tolerance / 5
+        ok &= abs(w_rate + c) < tolerance and abs(t_rate - w_rate) < 1e-3 and all(row[6] < 2e-2 for row in rows)
+        print(f"{flux:>7.0e} {b[2] / mu0:>9.4f} {1:>6.0f} {drift:>12.1e} {w_rate:>9.4f} {-c:>8.4f} {t_rate:>11.4f}")
+
     print("\nPASS" if ok else "\nFAIL")
     return 0 if ok else 1
 
