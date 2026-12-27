# What a periodic drive can change

A static volcano is a maximum over a specified family of rates. A time average of steady rates stays below that maximum. A changing surface can carry occupancy from one phase to the next, so its rate need not equal that average.

[DynamicCatalysis.lean](DynamicCatalysis.lean) contains 25 theorems over the reals. [The replay](lean_replay.txt) lists the dependencies of each proof. The statements below separate the formal algebra from the kinetic interpretation and the numerical tests.

## Static bounds

For an empty and an occupied site, let uptake and release have forward rates a,b and reverse rates c,d. Stationarity of the occupied fraction p gives

```
a(1-p) - cp = bp - d(1-p) = J
J = (ab-cd)/(a+b+c+d).
```

`static_flux` proves the elimination and `equilibrium` gives zero current at ab = cd. For fixed c,d and ab = k² ≥ cd, `volcano` gives J ≤ (k²-cd)/(2k+c+d). Equality holds at a = b = k. A change of the reverse rates changes this optimisation problem.

Now take a three-state ring. Write a,b,c for clockwise rates and x,y,z for the reverse rates on the corresponding edges. With steady current J and total occupancy one, `triangle_flux` gives

```
J [ab+bc+ca + xy+yz+zx + xc+ay+bz] = abc-xyz.
```

If abc = k³ and xyz = h³ with positive rates and J ≥ 0, the three groups in brackets are at least 3k², 3h² and 3kh. The arithmetic and geometric mean inequality `cubic_mean` proves each estimate. Thus `triangle_volcano` gives J ≤ (k-h)/3. Uniform rates attain it. A scaling line can exclude this point.

## What changes under a pulse

`quasistatic` bounds any finite convex combination of static rates. For two consecutive relaxations towards p and q with survival factors r and s, the fixed point and contraction factor are

```
x = [s(1-r)p + (1-s)q]/(1-rs),    multiplier = rs.
```

`periodic_state` and `period_contraction` prove these facts for the scalar affine map. The physical case has 0 ≤ r,s < 1. This gives no contraction theorem for an interacting surface.

For a solvable kinetic example, take the irreversible limit c = d = 0, ab = k². Swap a,b after each dwell t. Put D = a+b and r = exp(-Dt). The occupied fraction solves p' = a-Dp in the first half and p' = b-Dp in the second. The initial fractions are (ra+b)/[D(1+r)] and (a+rb)/[D(1+r)].

Integration of those scalar equations gives the dwell integrals used by `dwell_integrals`. Lean simplifies their release flux to the expression below. `finite_advantage` proves the strict comparison by clearing positive denominators.

```
J = ab/D + (a-b)²(1-r)/[2t D²(1+r)]
J > k/2  iff  (a-b)²(1-r) > t D(1+r)(kD-2ab).
```

At long dwell J approaches ab/D. At short dwell, (1-r)/t approaches D and J approaches (a+b)/4. `fast_gain` proves that the averaged generator beats k/2 if a differs from b. `jensen_gap` proves the exact variance identity behind the convexity comparison. The irreversible example illustrates a rate mechanism. It has no finite reversible energy account.

## Frequency selection in the reversible ring

For square steps of duration pᵢT with a fixed finite generator Wᵢ, the period map starts as I + T ΣpᵢWᵢ + O(T²). If the averaged generator has a unique stationary law, the fast limit uses that law. At long dwells, mixing within every phase gives the weighted average of steady currents. These limiting arguments assume a prescribed surface waveform.

For a small sinusoidal change in binding about equilibrium, let K be the one-way equilibrium edge fluxes, P₀ the diagonal occupancy matrix, L the weighted graph Laplacian and M = P₀⁻¹L. Let g = (0,1,α), sᵢ = gᵢ₊₁-gᵢ, qᵢ = βᵢsᵢ + (1-βᵢ₋₁)sᵢ₋₁ and R = Σ1/Kᵢ, with circular indices.

To first order the relative occupancy perturbation is minus the real harmonic response of (M+iωI)⁻¹Mg. At second order, divide each mean edge current by Kᵢ and sum. The unknown second-order occupancy differences cancel around the ring. Per unit input variance, the result is

```
J₂ R = Σ(βᵢ-1/2)sᵢ² + Re[qᵀ(M+iωI)⁻¹Mg].
```

The two positive relaxation rates λ₁,λ₂ give a constant plus F(x), with x = ω², a = λ₁², b = λ₂², C = A₁+A₂ and P = A₁a+A₂b. The residues Aᵢ multiply the two relaxation factors. For distinct rates the numerical code reconstructs them from qᵀMg and qᵀM²g.

```
F(x) = A₁ a/(a+x) + A₂ b/(b+x)
     = (Cab+Px)/[(a+x)(b+x)].
```

`two_mode_test` proves that some x > 0 beats both endpoints iff P > 0 and P > C(a+b), equivalently A₁/a + A₂/b < 0 together with P > 0. Continuity then gives an interior maximum. For opposite residues with A₂ positive and λ₂ > λ₁, `symmetric_peak` and `peak_attained` place it at x = λ₁λ₂.

At equal occupancy, K = (1,2,4) and all β = 1/2, the exact polynomials for RP and R(A₁/a+A₂/b) are 63(2α²-6α+1) and -(2α²-6α+1)/2268. The positive peak lies outside the closed interval with endpoints (3 ± √7)/2. Those edges depend on K and occupancy. They do not govern a large voltage pulse on the competing hydrogen network.

## Thermodynamic account

`local_balance` proves the forward to reverse rate ratio exp(-g) for a dimensionless step cost g and common positive prefactor. `hop_loop` cancels the energy of a path that returns through the second site. `entropy` proves (f-b)(log f-log b) ≥ 0 for positive one-way fluxes. The bound extends to a vanishing flux by a limit where defined.

Each site's mixing free energy changes during a phase. A symmetric lateral energy matrix W adds θᵀWθ/2. Both terms return to their initial values on a periodic orbit. A change in the binding levels at fixed occupancy costs θ·ΔG. The ring audit sums this work at both switches and adds the electron work.

For an equal-prefactor M-step ring with common β, let A = log(f/b), m = k θᵢ^(1-β) θᵢ₊₁^β and φ(A) = exp(βA)-exp(-(1-β)A). The current is mφ(A). The heat in thermal units is the perspective mψ(J/m), where ψ(x) = xφ⁻¹(x).

Writing X,Y for the two exponentials, the numerator of ψ'' is 2φ'²-φφ'' = β²X² + [1+2β(1-β)]XY + (1-β)²Y². The denominator is φ'³. Convexity permits averaging over edges and time. The mean m is at most k/M by the weighted arithmetic and geometric mean inequality, and the perspective decreases with m at fixed positive current.

Thus heat per forward turnover is at least Mφ⁻¹(MJ/k). At β = 1/2 this is 2M asinh(MJ/(2k)). This calculus argument and the harmonic expansion above are on paper. The Lean file checks their specified algebraic comparisons. The mixed-prefactor nitrogen estimate remains numerical.

## Electrical costs

For cell voltages a ≥ b ≥ 0, `jump_work` gives C(a-b)² per full pair of settled steps. `strict_switching` proves strictly positive added power at positive frequency and capacitance for a nonzero swing. `one_way_penalty` bounds the larger charge-only bill Ca(a-b). Reversible adiabatic charging and a null drive do not satisfy the strict loss premise.

`power_floor` adds a separate resistive lower bound R times squared mean current for two weighted levels, assuming nonnegative residual losses. Use it only for distinct losses. With a resolved circuit, `source_power` instead gives

```
(Va-Us)i = (Va-U)iF + R i² - C(Va-U)dU/dt.
```

The last term integrates to zero on a closed orbit. Adding settled jump losses to the measured terminal work would charge twice for the same event.

`efficiency_cutoff` proves, for useful power L, other input B, positive f, nonzero swing Δ and positive total input,

```
L/(B+C f Δ²) ≥ η  iff  C ≤ (L/η-B)/(f Δ²),    η > 0.
```

For a supply that discards the return replace Δ² by a(a-b). The cutoff assumes fixed kinetics, levels and other work. If C changes the orbit the equation becomes implicit. No Lean theorem certifies the integrator, floating-point searches, transport model, or measured catalyst behaviour.
