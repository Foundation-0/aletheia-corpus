# Independent audit of planar lattice stiffness and failure

The ideal pin model gives a sharp stiffness bound. The fracture runs measure a different response. At area fraction 0.10, light braces raise the load at the first backbone break relative to kagome, while lowering the load at the first break of any kind. The distinction matters when a brace itself is a critical component.

| Claim | Verdict | Evidence and limit |
|---|---|---|
| Affine response, redistribution, isotropic bound | VERIFIED | Paired directions, linear axial energy, fixed centreline material |
| Mechanism counts | VERIFIED | Exact ranks at zero wave vector with both translations included |
| Residual stiffness | VERIFIED | Undamaged kagome backbone and passive extra bars |
| Beam stiffness and buckling | PARTIAL | 16 matched cells and 32 static eigenvalue checks at sampled phases |
| Fracture and work | PARTIAL | Finite patches and 25 specimens, sensitive to size, restraints and mesh |
| Dynamic dispersion | OBSTRUCTION | No inertia operator or frequency problem |
| Novelty | N0 | Established mechanics and direct consequences. No priority claim |

[The proof map](THEOREM_AND_LEAN_BLUEPRINT.md) gives the definitions and derivations. The [receipt](audit_receipt.json) records unrounded values and the SHA-256 of [the data](results.json). The numerical tables below round only for display.

## 1. Exact truss checks

The standalone audit imports only the Python standard library. It reconstructs neighbours from the integer equation `u² + uv + v² = 1`. Removing sites with two odd indices gives kagome. Restoring the incident bars at width ratio w gives braced kagome. The third-line pattern selects parallel lines by their integer intercept modulo three.

The audit checks the exported coordinates, periodic images, widths and multiplicities before reducing any matrix. It writes a physical vector as `(x, √3 y)`. Both components in the scaled basis are rational. The axial row uses `(x, 3y)` against similarly scaled displacements. This invertible change of coordinates preserves rank.

The force test uses all three independent coefficients of a symmetric strain. For each straight-line cell, the audit sums all 16 fourth moments using fractions. An odd number of vertical components leaves a common factor √3 multiplying zero. The six mixed even entries equal `r/8`. Both pure entries equal `3r/8`.

| Cell | j | b | rank B | s | m | b − 2j | E/r | ν |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Triangular, 1 × 1 | 1 | 3 | 0 | 3 | 2 | 1 | 1/3 | 1/3 |
| Kagome, 2 × 2 | 3 | 6 | 3 | 3 | 3 | 0 | 1/3 | 1/3 |
| Braced, w = 1/10 | 4 | 12 | 6 | 6 | 2 | 4 | 1/3 | 1/3 |
| Braced, w = 1/5 | 4 | 12 | 6 | 6 | 2 | 4 | 1/3 | 1/3 |
| Every third line thick, 3 × 3 | 9 | 27 | 16 | 11 | 2 | 9 | 1/3 | 1/3 |
| Hexagonal, 3 × 3 | 6 | 9 | 8 | 1 | 4 | −3 | 0 | undefined |

The honeycomb row is a control. Its three outgoing rays at 120° balance under dilation but generally fail under shear. Equal bar forces give the single self-stress and couple to dilation. A trace-free strain can therefore relax without stretching bars. The finite beams resist bending and give a positive modulus.

Gaussian elimination on B, its transpose and a positively weighted copy gives the same rank. A triangular cell with one joint has only periodic loops. Translation cancels in every row, even though cell strain stretches those bars. The third kagome mode is internal. A positive brace weight removes it. These counts do not include changes of the cell vectors.

### Falsifiers and the upper bound

A single interior joint with two bars suffices. Take outward directions `(1,0)` and `(−1,0)`, widths 1 and 2, and unit horizontal strain. The residual force is `(−1,0)`. With equal widths and a 120° bend, dilation gives `(1/2,√3/2)`. One bar alone tests a free end. Doubling one periodic width also fails the force test.

A second test uses 13 oblique directions with unequal rational weights summing to one. The three affine trial energies sum to one exactly. Isotropy would give a common relaxed modulus below or equal to each trial, hence `E ≤ 1/3`. Without isotropy the inference fails. The trial energies themselves differ by more than a factor of ten.

### Removing braces

The audit deletes bars by geometry, so it can still distinguish the backbone at `w = 1`. At fixed r, the residual modulus divided by r is

| w | 0 | 1/10 | 1/5 | 1 | 3 |
|---|---:|---:|---:|---:|---:|
| E after loss / r | 1/3 | 10/33 | 5/18 | 1/6 | 1/12 |

The rank test also covers `w = 10⁻⁹` and `10⁹`. The material split gives the formula for all nonnegative w. Cutting all horizontal lines defeats the conclusion. On the two remaining inclined directions, axial strain vanishes for `ε = diag(1,−1/3)`. The relaxed horizontal modulus then vanishes.

The fraction `w/(1+w)` refers to centreline material. Rectangles share area, so this fraction does not give the physical area removed. At area fraction 0.10 and w = 0.1 the beam calculation retains about 0.90917 of the intact modulus. The pin fraction is 10/11. Neither predicts the strength of damaged joints.

## 2. Overlap and bending

Write `z = T/√3`, where T is the thick width divided by the elementary spacing. The exact area polynomial in the reported slender regime is `ρ = A z − B z²`. Its linear term is the centreline density r. Overlap is local here. The largest T is 0.088884 rounded up, well below the separation of nonincident bars.

| Geometry | A | B |
|---|---:|---:|
| Triangular | 6 | 9 |
| Kagome | 3 | 3 |
| Braced 0.1 | 33/10 | 333/100 |
| Braced 0.2 | 18/5 | 93/25 |
| Every third 0.1 | 12/5 | 233/150 |
| Hexagonal | 2 | 1 |

At a complete line crossing, two strips of widths a and b share area `2ab/√3`. The third strip restores the triple intersection in inclusion-exclusion. In two normal coordinates it clips the rectangle by `|u+v| ≤ c/2`. The audit subtracts two triangular-cap areas using positive parts. At a honeycomb joint each half-strip pair shares `T²/(4√3)`.

The engine clips polygons. The numerical verifier integrates scan lines with rounded breakpoints. The audit uses the polynomial and rational energy elimination at the decimal representation of `T/√3`. Its comparison with the stored floating-point width has a tolerance. No exact rational solution of the density quadratic is presumed.

For a unit bar, twice the bending energy is `t³[(mean end rotation − chord rotation)² + (rotation difference)²/12]`. Twice the axial energy is `t × axial strain²`. Minimisation over joint motion, lateral strain and shear gives the frame modulus. This independently reproduces E and ν for all 16 cases.

The table uses `H(d) = d/(3−2d)` from [Tekoğlu and Ickin, supplement, equation A1](https://assets-eu.researchsquare.com/files/rs-5354231/v1/1718157bde20bd8edf3a96ad.pdf#page=2). The bending column is `(3E/r − 1)/T²` for the straight-line cells and `3E/(rT²)` for honeycomb. Halving T changes each coefficient by less than 4%.

| Family | ρ | r | E/H(ρ) | E/H(r) | Bending coefficient |
|---|---:|---:|---:|---:|---:|
| Braced 0.1 | 0.03 | 0.0302804 | 0.9892350 | 0.9798884 | 0.304432 |
| Braced 0.1 | 0.05 | 0.0507888 | 0.9821287 | 0.9663498 | 0.304411 |
| Braced 0.1 | 0.10 | 0.1032605 | 0.9646262 | 0.9319920 | 0.304308 |
| Braced 0.2 | 0.03 | 0.0302629 | 0.9886478 | 0.9798846 | 0.288090 |
| Braced 0.2 | 0.05 | 0.0507390 | 0.9811216 | 0.9663399 | 0.288074 |
| Braced 0.2 | 0.10 | 0.1030480 | 0.9624623 | 0.9319606 | 0.287997 |
| Every third 0.1 | 0.10 | 0.1028528 | 0.9605499 | 0.9320041 | 0.111591 |
| Hexagonal | 0.03 | 0.0302284 | 0.0040520 | 0.0040208 | 5.987690 |
| Hexagonal | 0.05 | 0.0506411 | 0.0112339 | 0.0110868 | 5.965578 |
| Hexagonal | 0.10 | 0.1026334 | 0.0443550 | 0.0431356 | 5.861088 |
| Kagome | 0.03 | 0.0303062 | 0.9901021 | 0.9798959 | 0.333316 |
| Kagome | 0.05 | 0.0508623 | 0.9836209 | 0.9663694 | 0.333285 |
| Kagome | 0.10 | 0.1035760 | 0.9678609 | 0.9320584 | 0.333135 |
| Triangular | 0.03 | 0.0302284 | 0.9875125 | 0.9798974 | 0.666650 |
| Triangular | 0.05 | 0.0506411 | 0.9792013 | 0.9663769 | 0.666619 |
| Triangular | 0.10 | 0.1026334 | 0.9584722 | 0.9321227 | 0.666472 |

Neither convention gives a violation. Since H is increasing, using the larger centreline density in the denominator makes this test easier to pass. The beam values can exceed `ρ/3` because r exceeds ρ and joints resist bending. The pin bound presupposes axial bars. The continuum bound concerns a solid and void composite. Continuum accuracy remains open.

## 3. Crack patches and tip selection

The boundary calculation applies a plane-stress mode I displacement and rotation to a square rim. It solves a linear Euler-Bernoulli problem at unit stress intensity K. Inverse peak tensile fibre stress gives the next threshold. Only bars with both ends inside the rim can break. The model removes an entire member at each event.

`K_first` is the first threshold. `K_heavy` is the largest threshold through the first weight-one break. `K_two` extends that maximum until a weight-one midpoint lies more than two backbone spacings ahead. The aggregate takes each minimum separately over the sampled horizontal tip offsets. Those minima need not occur at the same tip.

At ρ = 0.10 the values below use unit strength and unit backbone spacing. The terminal column counts off-plane breaks across all reported densities on the larger patches.

| Family | First | Backbone | Distance criterion | Off plane |
|---|---:|---:|---:|---:|
| Triangular | 0.056232 | 0.056232 | 0.056233 | 0/3 |
| Kagome | 0.053232 | 0.053232 | 0.085193 | 5/6 |
| Braced 0.1 | 0.038352 | 0.072042 | 0.079394 | 6/6 |
| Braced 0.2 | 0.043290 | 0.066505 | 0.077126 | 3/6 |
| Every third 0.1 | 0.019986 | 0.045081 | 0.045144 | 1/3 |
| Hexagonal | 0.008325 | 0.008325 | 0.008886 | 9/9 |

Each of the 12 pristine braced kagome runs on the larger patches lost at least one brace first. The every-third pattern has a counterexample at its third tip. The terminal break misses the plane in 24 of 33 runs. Even a crossing alone does not establish a connected crack. Moving the imposed field to the furthest broken crossing can skip intact material.

The original routine used the first index when no backbone bar broke. It also inferred completion from the iteration count. It now rejects a missing backbone event, checks the actual terminal midpoint and records the crossing flag. The driver now converts T to physical width using one third of the backbone spacing for the third-line pattern.

The engine now uses the analytic half-curl for rim rotation. Its repeated low-rank updates leave a stiffness fraction of 10⁻⁹ on broken members. At half-width 6, the audit rebuilds the matrix after complete deletion. It integrates the cubic slope and curvature by quadrature and solves by sparse elimination. Both load measures agree within relative tolerance 10⁻⁸ on all ten patches.

### Scaling and sensitivity

The slopes fit log backbone K against log ρ at 0.03, 0.05 and 0.10. Endpoint slopes use only 0.03 and 0.10. Size change is half-size divided by full-size K minus one at 0.03. Rim change uses the ρ = 0.10 probe at half-width 6 and tip zero, expanding the constrained width from 1.01 to 2.01 spacings.

| Family | Fitted slope | Endpoint slope | Size change | Rim change |
|---|---:|---:|---:|---:|
| Triangular | 0.9596 | 0.9601 | +0.41% | +0.70% |
| Kagome | 0.5184 | 0.5168 | +11.45% | +5.33% |
| Braced 0.1 | 0.8460 | 0.8440 | +1.71% | +0.26% |
| Braced 0.2 | 0.9108 | 0.9118 | +1.11% | +0.82% |
| Hexagonal | 2.0018 | 2.0018 | +0.38% | −3.74% |

The reported 0.84 for braced 0.1 matches the endpoint slope. The three-point fit rounds to 0.85. Adjacent slopes are 0.7956 and 0.8796. Kagome uses half-widths 32 and 64, the third-line pattern 6 and 12, and the other families 16 and 32. These points cannot determine an asymptotic exponent.

At ρ = 0.10 the separate periodic-crack calculation extrapolates two lengths assuming an error proportional to inverse length. For the weakest braced 0.1 tip it gives 0.701 against 0.720 after division by ρ. For the other tip it gives 0.727 against 0.831. The latter check only establishes that 0.727 exceeds the claimed minimum.

The weakest-tip tolerances remain 4% for triangular and braced cells and 8% for kagome. The verifier compares release rate to `K²/E` in three families. For kagome the raw ratios are 1.548 and 1.270, and the extrapolation is 0.991. Agreement after extrapolation is conditional on that error model.

The fracture calculation assumes linear elasticity up to a fibre stress threshold. Unit strength sets the scale. Extrapolating that solution to large physical strains would ignore rotations and yielding. The nonlinear specimen solver applies a different load and failure criterion. Its peaks cannot validate K directly.

## 4. Finite specimens and solver repairs

The grips prescribe vertical motion along the top and bottom, including beam subdivisions. They fix rotations at original grip joints and one horizontal displacement per grip. Other horizontal displacements remain free. The interface now checks all final prescribed values. The finite rectangle uses nominal periodic density for normalisation, including when a notch removes material.

The table reports relative changes. Peak and work compare five elements per bar to three under compression. Notch compares 16 × 16 to 8 × 8 tension specimens. Rotation frees the end rotations at strain 0.00001. Step compares tensile secants at strains 0.0005 and 0.00001 with fixed rotations. The last two tests use intact 8 × 8 specimens.

| Family | Compression peak | Compression work | Notch peak | Rotation | Step |
|---|---:|---:|---:|---:|---:|
| Triangular | −4.44% | +75.40% | +10.43% | −0.001% | +0.04% |
| Kagome | −0.19% | +14.15% | +50.47% | −0.026% | +0.21% |
| Braced 0.1 | +21.51% | +26.41% | +38.06% | −0.006% | −3.20% |
| Braced 0.2 | +13.08% | +14.10% | +26.98% | −0.004% | −0.44% |
| Hexagonal | −8.15% | −9.46% | +18.58% | −5.708% | +0.23% |

For triangular compression, failure stops the two curves at 0.02362706299 and 0.05914453125. Their work integrals cover different intervals. For braced 0.1 the first accepted compression increments are 0.0005 and 0.00015. The specimen field E is a secant at that increment. A change of mesh can also change the accepted load path.

The C++ solver uses corotational beams and a plastic strain at each fibre. It deletes one element per event, so it retains the other pieces of a broken bar. Its displacement control permits a threshold overshoot before a cascade at fixed grips. The contact penalty samples nodes against segments and excludes nearby initial pairs. It cannot rule out crossing between samples.

### Defects and repairs

| Original behaviour | Repair or restriction |
|---|---|
| Strict C++ build failed on an OpenMP pragma, indentation and unused variables | Removed the pragma and dead code, reformatted branches and made warnings fatal in the driver |
| The driver suppressed warnings and enabled fast floating-point transformations | Removed fast math and native tuning, disabled contraction and regenerated all specimen records |
| Input counts, connectivity and segment lengths could reach allocation or indexing unchecked | Checked streamed input, sizes, endpoints, chain order, flags, checkpoints and lengths before use |
| Perturbation arithmetic could overflow a signed int | Widened the product and bounded node, member, grid and fibre indices |
| Collapsed elements, coincident contact ends or a zero perturbation could produce invalid divisions | Added geometry, finite-value and scale checks and bounded the shift search |
| The contact list could lag the converged geometry | Rebuild at the trial state, discard detached nodes, refresh radii and recheck equilibrium and the shifted tangent |
| A stalled saddle or exhausted event budget could appear successful | Retry with a smaller increment or fail explicitly. Reject invalid histories and report the largest residual |
| Driver timing changed stdout and the verifier required a positional file | Removed timing, supplied a default input, propagated interpreter flags and prevented writes after rejection |
| The old proof file contained uncompiled signatures | Replaced it with derivations, compiled declarations and a kernel replay |

The changes affect post-buckling paths. For example, the original kagome three-element compression peak was 0.2573055690864822. The revised value is 0.3066056144723468. Several solver changes occurred together. This comparison cannot isolate a single cause.

All 25 histories passed the residual and grip checks. The largest recorded normalised residual was 9.92 × 10⁻⁹. The largest absolute work discrepancy was 3.20%. A positive tangent after a 10⁻⁹ diagonal shift is a numerical screen. It cannot prove a strict local minimum of the unshifted energy.

The random tests use eight seeds per setting. Missing members in the stiffness test retain a width fraction of 10⁻⁹. The fracture test deletes selected interior members and retains an intact rim. These are different defect models. The standalone audit checks the ordering of the summary statistics. It does not reconstruct each random realisation.

## 5. Static Bloch test and the missing wave problem

A Bloch phase relates a displacement to that of its periodic image. The engine applies this phase to elastic and geometric stiffness. For each principal loading axis it finds the first loss of positive stiffness under a linear compressive prestress. The sign of each bar force matters. Tensile bars stiffen the geometric contribution.

The old search replaced zero phase with one nearby sample. It now also solves at zero phase after removing both translations. It checks Hermitian symmetry and records the axis and phase for the minimum. The finer run changes both the beam subdivision and the reciprocal grid, so the table measures their combined effect.

| ρ = 0.10 | 2 elements, grid parameter 6 | 3 elements, grid parameter 12 |
|---|---:|---:|
| Triangular | 0.001929845 | 0.001919096 |
| Kagome | 0.004043664 | 0.004032726 |
| Braced 0.1 | 0.000079690 | 0.000079338 |
| Braced 0.2 | 0.000266276 | 0.000265125 |
| Every third 0.1 | 0.000148829 | 0.000148174 |
| Hexagonal | 0.093607045 | 0.093563404 |

The audit recovers bar forces from the unit-extension solution and integrates the geometric term from cubic slopes. It assembles complex stiffness at each exported phase and factors the Hermitian matrix by elimination. All 32 tests have positive pivots at zero load and just below the reported strain. Each loses positivity just above it. The relative bracket is ±0.00002.

Refinement lowers the reported threshold by at most 0.557%. This local check cannot exclude a smaller value between samples or another loading axis. The honeycomb prediction near 9% strain especially needs a nonlinear pre-buckling analysis. A dynamic claim would require a mass matrix and a frequency eigenproblem. Neither solver computes a dispersion curve.

## 6. Rejection and replay

The standalone verifier rejects 22 of 22 specified controls for their intended reasons. They cover lost modes, broken pairs, a periodic force defect, signed weights, altered coordinates, periodic images, missing and repeated bars, mass, stiffness, buckling, incomplete fracture, tip selection and convergence. The numerical verifier rejects its own 11 of 11 controls. The sets overlap.

The C++ probes test axial tension and compression, rigid rotation, plastic work, elastic release on deletion, a free midpoint and a contacting pair. The strict and sanitised builds pass all seven. Both reject 14 malformed inputs, including oversized counts, bad indices and zero lengths. The sanitised build also ran three 8 × 8 compression specimens. This coverage cannot exclude every possible fault.

The original three engine runs succeeded with scientific Python. Their timing text varied. All three original standalone calls without a filename raised an index error. The repaired runs compare byte for byte in each driver across isolated, optimised and warnings-as-errors modes. The parity script checks regenerated JSON as well as standard output.

Lean 4.34.1 built 14 theorems using installed Mathlib dependencies. [Fresh replay](lean/replay.txt) exited zero and reported only `propext`, `Classical.choice` and `Quot.sound`. The proofs cover the finite algebra, rank-nullity for actual kernels, and conditional variational inequalities. They make no claim about eigensolver roundoff or fracture convergence.

## 7. Prior work and novelty

N0 covers standard results and deductions from them. N1 would require a distinct quantitative result with evidence beyond the examples. The literature check supports N0 for the claims here. It does not establish priority for the width pattern.

[Deshpande, Ashby and Fleck](https://www.sciencedirect.com/science/article/pii/S1359645400003797) analyse stretching and bending through pin-jointed rigidity. [Hutchinson and colleagues](https://groups.seas.harvard.edu/hutchinson/papers/kagome.pdf) describe optimal planar kagome stiffness and discuss Guest's work on periodic mechanisms.

[Gurtner and Durand](https://arxiv.org/abs/0805.4712) give affine network criteria and optimal isotropic moduli. [Hutchinson and Fleck](https://www.sciencedirect.com/science/article/pii/S002250960500205X) analyse periodic trusses. [Lubensky and colleagues](https://arxiv.org/abs/1503.01324) review the Calladine index, self-stress and wave-vector dependence.

[Fleck and Qiu](https://www.sciencedirect.com/science/article/pii/S0022509606001359) already compare fracture across triangular, kagome and hexagonal lattices. [The imperfection study](https://www.sciencedirect.com/science/article/abs/pii/S002250960700097X) addresses density scaling and defects.

The residual formula follows from counting the remaining material. The exact overlap coefficients concern specific geometries. The off-plane events falsify an interpretation of a stopping rule. None of these establishes a new universal inequality or finite-overlap obstruction. The audit assigns neither N1 nor N2.
