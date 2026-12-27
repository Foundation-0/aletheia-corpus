# Does the pulse buy more nitrogen reduction per joule?

**PARTIAL.** A pulse can beat the best static rate at a fixed power budget in this model. The reported factor of 112.11880471 compares rates at a common efficiency threshold. Those two designs consume almost the same energy per turnover. The factor at equal input power is about 5.85.

**VERIFIED** refers to the algebra or the specified numerical checks. **OBSTRUCTION** marks a claim that fails a test or needs evidence absent from this calculation. No measured rate, catalyst or cell is certified.

## What is being counted

One turnover consumes one N₂ to form two NH₃. Rates are per total site per second, including both site types in a pair. Power is in eV per site per second. Multiply by the site density times elementary charge to get W/cm². Useful work per turnover is L = 6(1.229 - 0.056) = 7.038 eV. The anode is reversible. Efficiency is LJ/P and turnovers per joule are J/(eP).

Potentials are relative to a reversible hydrogen electrode. The model assigns 1.5 × 10¹⁵ sites/cm² and thermal energy 0.0256926 eV. The descriptor G fixes the three adsorbate energies at G, 1.3G + 0.6 and 0.6G + 0.1 eV. These are illustrative inputs. The reaction sequence and constants are in [the numerical record](results.json). Independent checks appear in [the audit record](audit_results.json).

## Three different static comparisons

| Fixed quantity | Static result | Two-level pulse | Implication |
|---|---:|---:|---|
| Efficiency ≥ 0.5, original account | 0.00054135121612 | 0.060695651278 | 112.11880471 times the rate |
| Power ≤ 0.85435197501 | 0.0103664678251 | 0.060695651278 | 5.85499828 times a feasible static rate |
| Rate ≥ 0.060695651278 | η = 0.02690870075 | η = 0.50000000724 | About 18.58 times the output per joule |
| Efficiency ≥ 0.5, turnovers/J at the two selected rates | 4.43414967 × 10¹⁷ | 4.43414973 × 10¹⁷ | Essentially tied |

The selected DC point uses G = -0.42172846364 eV and U = -0.043083624743 V. Its power is 0.0076200597181. Rounding U puts efficiency about 3.4 × 10⁻¹² below 0.5. Increasing U by 10⁻¹⁰ V gives a feasible rate of 0.00054135121302. A static point at the pulse's mean voltage and descriptor reaches η = 0.95372649 at only 0.00005028048849/s.

**VERIFIED within numerical precision.** The independent static search enlarged the voltage interval from [-1.5, 0.3] to [-1.6, 0.5] V, holding G in [-1.5, 1.5] eV. U ≥ 0.056 V cannot give positive static nitrogen current. The search excluded J ≥ 0.00054136 at η ≥ 0.5 in 26,771 boxes. At equal power it excluded J ≥ 0.010367504472. At equal rate it excluded η ≥ 0.02691.

The search eliminates coverage algebraically. Write A for nitrogen flux per vacant site, H for the ratio of bound hydrogen to vacancy, and fᵢ,bᵢ for forward and reverse constants. Indices 0,1,2 denote adsorption, first reduction and product release. With unit dissolved activity,

```
A = f₀ [1-exp(6(U-E₀)/RT)] / [1+(b₀/f₁)(1+b₁/f₂)]
1/J = (1+H)/A + 1/f₁ + (1+b₁/f₁)(1+b₂/A)/f₂.
```

Each box uses upper bounds on A and forward rates and lower bounds on H and reverse rates. Where U ≤ 0 a lower bound on hydrogen production per nitrogen turnover bounds efficiency from above. Elsewhere the search uses only the rate test. Any point beating a rate threshold j at power ≤ B needs η ≥ Lj/B. These are floating-point exclusions with comparison margins, without directed rounding.

**OBSTRUCTION to an absolute volcano claim.** Without an efficiency constraint the same enlarged box admits J = 991.586209 at G = 0.253, U = -1.6, with η about 5 × 10⁻¹². The box test excludes 991.59. That extreme point exceeds both the assumed nitrogen supply and credible rate scales. It refutes the unconstrained mathematical claim. It has no practical interpretation.

## Thermodynamics and charge

The five net rates are adsorption, first nitrogen reduction, remaining nitrogen reductions, hydrogen adsorption and hydrogen release. Let θ denote fractions of vacancies, N₂, N₂H and H. With v₅ for optional recombination of two adsorbed hydrogen atoms, the three occupied fractions obey

```
θ′N₂ = v₀-v₁,   θ′N₂H = v₁-v₂,   θ′H = v₃-v₄-2v₅.
iF/(e Γ) = v₁+5v₂+v₃+v₄.
```

Vacancy closes each site's balance. Spillover subtracts the hop flux from N₂H on the donor and adds it on the acceptor, exchanging the opposite vacancy. Its energy is the difference of the two N₂H levels. A closed orbit gives mean electron flux 6J + 2 mean(v₄+v₅). Charging current integrates to zero.

**VERIFIED in the rate law.** Step costs include zU for electron counts (0,1,5,1,1). The nitrogen and hydrogen paths sum to 6(U-0.056) and 2U eV. The reverse and forward barriers share a transition state with fractions β = (0,0.5,0.1,0.5,0.5). Local detailed balance fixes the ratio. The individual barrier tests also catch a changed slope that preserves the ratio.

The formation-energy slope α and the Brønsted-Evans-Polanyi barrier response β play different roles. The latter also fixes the potential response in this Butler-Volmer model. At the reported linear waveform levels the largest rate constant was 1.17403437 × 10⁸/s. A unit-transmission Eyring attempt rate of 6.21244304 × 10¹²/s would imply a minimum apparent barrier of 0.279444 eV.

The five-electron edge combines several reactions. Its elementary mechanism remains unspecified. Path closure permits currents under load. The Frumkin variant adds a symmetric coverage-dependent interaction energy. Its gradient enters both barriers. The audit checks both directions, nonnegative local entropy production at accepted collocation stages and integrated heat on closed orbits.

The selected pulse uses G = -0.43907356702 eV, -0.18956946298 V for 15.925796876% of each period and +0.03583358941 V otherwise, at 2.360625523 Hz. It produces 0.025711681369 turnovers per cycle. N₂ occupies about 99.68% of sites at the start of the cathodic phase and 97.11% at its end. Recovery replenishes that inventory.

The original Faradaic efficiency (FE) is 6J/(6J + 2H₂ out) using positive phase output. It rises from 0.54223513416 to 0.81021503867. The pulse both releases 0.042652090918 and consumes 0.027281972061 H₂ per site per second in different phases. The input is charged at 2 × 1.229 eV per molecule. Dividing by integrated positive Faradaic charge instead gives 0.71307385.

Using signed net charge would give 92.22% because reverse reactions return charge. The single-site account assumes reversible access to hydrogen and products at specified activities. A reactor that cannot supply the reverse flux needs new kinetics. Gas separation, catalyst preparation, anode losses, driver overhead and product handling are outside the budget.

## Switching, resistance and diffusion

**PARTIAL.** The solver discards negative phase energy in its one-way account. Its regenerative account accepts signed charge and bills half CΔU² per settled jump. A full two-level period has two jumps. The one-way charge bill instead uses C|ΔU|(1.229-Umin) per cycle. The original one-way input includes 0.062815358238 in charging and the kinetic heat is 0.12135812751. Heat is already contained in the electrical work.

For the fixed unfiltered pulse, 20.00000394 µF/cm² is the cutoff for η ≥ 0.5. The reported 4802.4806446 µF/cm² compares against η = 0.02690870075 at equal output. Extrapolating to that capacitance changes the circuit. Neither number is a universal cutoff. A capacitance per site times a squared voltage is energy. The cost per turnover also needs frequency divided by rate.

The phase current implies a 0.770681 mV resistive drop at 1 Ω cm². The ideal step's sampled Faradaic peak is 4.69225 mA/cm². In the resolved circuit the initial source current reaches 225.394 mA/cm². A phase average misses the charging transient.

For commanded voltage Us and interface voltage U, the independent solver integrates C U′ = iF - (U-Us)/R. The source pays the positive part of (1.229-Us)(U-Us)/R at each quadrature point. The signed integral equals the interfacial work plus R times integrated squared terminal current. This includes the charging loss. Hydrogen consumption is billed separately.

The film test uses one mixed layer of depth 0.005 cm, diffusivity 2 × 10⁻⁵ cm²/s and bulk concentration 0.65 mmol/L. Surface activity c multiplies forward nitrogen adsorption. The layer gains (1-c) times the diffusive supply and loses net adsorption. Its entropy balance includes the activity term and nonnegative diffusive heat. This is a sensitivity model without spatial resolution, gas bubbles or pH dynamics.

| Same command unless specified | Rate | η | Turnovers/J |
|---|---:|---:|---:|
| Ideal steps, time-resolved positive input | 0.06069565127 | 0.4999999614 | 4.43414933 × 10¹⁷ |
| Resistor and capacitor | 0.05957811170 | 0.5005656962 | 4.43916643 × 10¹⁷ |
| Circuit and film | 0.05954155334 | 0.4961538711 | 4.40004105 × 10¹⁷ |
| Circuit and film, 97% swing | 0.05197437013 | 0.5016734813 | 4.44899060 × 10¹⁷ |

At 97% swing the levels are -0.1838842884 and +0.0347566724 V with unchanged mean and duty. Terminal plus hydrogen input is 0.7291507935, including resistor heat of 0.0096520145 in the signed balance. The static rate at this budget lies below 0.00942862381 in the ideal model. The pulse gives 5.513 times the feasible static rate of 0.00942768103.

For the base static network, depletion decreases A at fixed U and G, so it lowers J and increases the hydrogen cost per turnover when U ≤ 0. Resistance adds work. The exclusion did not need an efficiency test for U > 0. Thus the ideal DC comparison favours the static catalyst within the same interface voltage box. The reduced swing is a feasible example chosen after the original pulse missed its target.

At full swing, changing C from 10 to 60 µF/cm² lowers circuit and film efficiency from 0.51520733 to 0.43212349. At 20 µF/cm² the unloaded corner is 7957.747 Hz. At 10 kHz J falls to 0.00043421048. At 1 MHz the interface swing is 1.509 mV, J is 0.00005028232 and η is 0.00000198657. Filtering and dissipation remove the apparent advantage.

The reduced swing gives 74.9449 µA/cm² of nitrogen current for an input of 175.2343 µW/cm². Extra input of only 0.00244044 eV per site per second, or 0.5865025 µW/cm², would use up the 50% margin at fixed rate. The numerical ratio against the ideal static optimum at this power lies between 5.5124 and 5.5130.

## Search results and failures

| Minimum η | Static rate | Regenerative pulse | One-way pulse |
|---|---:|---:|---:|
| 0.20 | 0.00288202 | 4.623297 | 3.566390 |
| 0.35 | 0.00112686 | 1.529770 | 0.672678 |
| 0.50 | 0.00054135 | 0.463208 | 0.060696 |
| 0.65 | 0.00027652 | 0.099329 | 0.004936 |
| 0.80 | 0.00023511 | 0.002073 | 0.001061 |

The single-layer film supplies at most 1.04383773 nitrogen molecules per site per second. Both 20% results and the regenerative 35% result exceed it. The main one-way design uses 5.81466% on average. The original calculations prescribe the voltage at the surface. They do not bound capacitor current or impose diffusion during the search.

| Waveform at nominal η ≥ 0.5 | Regenerative rate | One-way rate |
|---|---:|---:|
| Two free levels | 0.46320762 | 0.06069565 |
| Three free levels | 0.50262054 | 0.06288986 |
| Equal halves | 0.38773447 | 0.00220833 |
| Sine, 24 levels | 0.27087857 | 0.03174556 |
| Sawtooth, 24 levels | 0.12116533 | 0.00409665 |

**OBSTRUCTION to an optimal-waveform claim.** At 96 levels one-way sine gives η = 0.49943680 and sawtooth 0.49982651. Regenerative sawtooth gives 0.49935668 and sine 0.50118439. The 24-level kinetics mix staircase potentials with continuous ramp costs. Only the sine loss formula includes filtering. Three-level searches can exploit very short dwells. Search boxes and budgets also differ.

On the fixed two-level frequency grid the highest ideal rate was 0.06093386027 at 10 Hz, with η = 0.41630927. The slow and fast limits were 0.00279462329 and 0.00134069467. The frequency giving the best sampled rate need not maximise efficiency. A finite search does not certify the exact peak or a global Pareto frontier.

The Frumkin variant uses 0.2 eV H-H repulsion and 0.1 eV H-N repulsion. Its ideal pulse gives 0.17623135/s against an improved static sample of 0.0051445351/s. With circuit and film, η slips to 0.48775605. At 90% swing J = 0.11392552 and η = 0.50995165. For hydrogen recombination at 10⁴/s the independent static sample improves to 0.0005283719/s against a pulse at 0.0219087441/s.

For the nonlinear static checks, the audit eliminates the nitrogen branch and bisects the hydrogen balance. It samples G from -1.10 to -0.10 eV, bisects for an efficiency crossing between -0.5 and 0 V, then refines around the best sample. This procedure can miss disconnected branches. Only the base linear network has the box exclusions above.

Raising the Heyrovsky prefactor from 10 to 1000/s reduces the original gain to 1.86951. At a nitrogen offset of 0.9 eV or with hydrogen binding 0.3 eV weaker, the search returned equal voltage levels and no gain. The 4043.62 ratio for slower late nitrogen steps reflects a small denominator. The relaxed 999.66408124/s estimate uses a finite search without transport. It gives no certified bound.

## Two sites and external work

The static pair on one scaling line gave 0.99977984 times the best single-site rate. Shifting the second line by -0.3 eV gave 3.89664133/s against 3.93606465/s on the better line alone. Both exceed the film limit. The pulsed pair has identical descriptors and equal populations. Its ratio 1.0000000007 is consistent with symmetry. These examples give no evidence of extra nitrogen throughput from hopping.

The separate three-step ring has no hydrogen branch. At slope 1.4, offset 15 thermal units and a target of 10 in rate units, checked dissipation per turn drops from about 36.002 to 35.964 for a same-line pair. With a second line shifted by -25, the paired value is 27.5995 against 34.7399 on the better line. Changing the scaling relation is a separate intervention.

For the ring at slope 0.5 and offset -15, the binding pulse dissipates 52.41842 thermal units per turn. Of that, 35.54325 comes from changing occupied levels and 16.87517 from electrical drive. Omitting the actuator would understate the work. No electrical double layer or actuator efficiency is specified for this abstract ring.

## Independent numerical checks

The first verifier uses 50-digit Taylor propagation, static tree sums, implicit extrapolation and complex response solves. It passed 1,037 checks and rejected 18 of 18 forgeries. Its nonlinear tolerance alone cannot establish closure below 10⁻¹⁰. The second verifier uses 72-digit rational matrix propagation, direct substitution for static states and three-stage Radau collocation for nonlinear trajectories.

The second verifier tests each reported linear waveform and variant, checks the nitrogen hop loops, accounts for 16 driven ring designs and rejects 14 of 14 additional controls by the intended test. These include a changed barrier slope preserving the forward to reverse ratio. Counts refer to constructed trials. They give no statistical guarantee against arbitrary errors.

For each nonlinear pulse, shooting solves for the periodic state on the site simplex. Differentiating the implicit stages gives the one-period Jacobian. Matrix powers bound the Floquet multipliers that govern local perturbations. Centred differences test the tangent calculation. The largest relative directional error in the five probes was below 4.4 × 10⁻¹¹. Other attractors remain possible.

Across 32 sweep points the largest state mismatch was 1.904 × 10⁻¹³ or less. Halving every step changed rate by at most 6.632 × 10⁻⁶ relatively and η by 7.19 × 10⁻⁷ absolutely. The largest mass or charge error was below 1.14 × 10⁻⁸ in site rate units. The largest signed circuit work residual was below 4.28 × 10⁻⁷ in power units. The largest numerical multiplier bound was 0.999999206 or less.

At full swing the base rate is 0.06069565/s. A first-order expansion at mean potential predicts 0.00005028049/s. At 0.01% swing the full nonlinear calculation agrees to that precision. The full effect depends on nonlinearity. With linear kinetics the total variation contraction over one period is at most 0.107509. With film and circuit the numerical multiplier bound rises to 0.716258.

The resonance test classified 1,635 of 4,000 draws as resonant with no grid disagreements. The floor test retained 2,847 forward cases with minimum ratio 1.20956. In 2,000 zero-drive trials the largest normalised static leak was 4.625 × 10⁻¹⁷ and 1,935 pulses exceeded the absolute current cutoff 10⁻⁶. Minimum sampled work rate was 4.4005 × 10⁻⁷ in thermal units per model time.

The sweep treats film transport and Frumkin interactions together at the design frequency. An exploratory jump from 10 kHz to 1 MHz in that combined model failed to converge from the previous orbit. Initialising instead at the mean-voltage surface state with bulk concentration gave J ≈ 0.000422055/s at full swing. This additional check is separate from the 32 points.

## Implementation findings

The original C source compiled without warnings. All three Python modes initially passed 996 checks, yet the JSON differed. The old nonlinear routine filled only the first start vector and copied an uninitialised heap region into subsequent phases. Each phase now saves its own start. Failed solves return before copying output. Active array lengths replace whole-buffer copies of partial vectors.

Clipping extreme exponents could silently change a rate ratio. The kernel now evaluates unclipped exponents through magnitude 700 and rejects out-of-range proposals. It rejects invalid state indices, sizes, parameter combinations, site fractions and nonfinite time or rate data. This also prevents an infinite halving loop. Population limits and size-first allocation arithmetic prevent integer overflow.

Python validates dimensions before crossing the C interface and checks search status. Raw C callers still have to provide the stated buffer lengths. Nonfinite error estimates invalidate a step and invalid normalisation fails. Linear closure is measured. Nonlinear reporting uses tighter tolerances than the search. Static nonlinear ‘closure’ is a relative flux residual. The Frumkin static value is 8.19 × 10⁻⁹.

Labels now distinguish phase means, energy sign and work rate. The solver records the same-rate comparator and retains a matching design on fallback to a static ring. The verifier now checks all frequency rows, later phase starts, zero-gain ring candidates and the same-rate design. C reuses divisors and specialises small matrix products. Boundary probes cover invalid sizes, indices and both orbit starts.

The C integrator projects accepted states onto the simplex. The independent replay checks positivity without clipping. Inputs and outputs use finite precision, and the C search uses looser tolerances than final evaluation. Agreement for selected designs cannot validate every rejected trial. The fresh Lean replay checks the algebra in [the proof guide](THEOREM_AND_LEAN_BLUEPRINT.md).

## Prior work and novelty

**N0** marks existing ideas. The Sabatier trade-off has a quantitative hydrogen example in [Nørskov and colleagues](https://doi.org/10.1149/1.1856988). [Ardagh, Abdelrahman and Dauenhauer](https://doi.org/10.1021/acscatal.9b01606) already simulated waveform and frequency effects above a static peak. [Parallel pathway control](https://pmc.ncbi.nlm.nih.gov/articles/PMC8152411/) also predates this audit.

[Baz, Lyons and Holewinski](https://doi.org/10.1016/j.checat.2022.09.002) studied oscillating electrode potential. [Earlier analysis of scaling and kinetic regimes](https://www.cambridge.org/engage/chemrxiv/article-details/622112a5c6bb55074f7b9244) distinguishes frequency regimes. [Pulsed electrolysis](https://pubs.rsc.org/en/content/articlehtml/2023/fd/d3fd00030c) has established transport and charging concerns.

[Hu, Zhou, Qi and colleagues](https://www.nature.com/articles/s41893-024-01302-0) used pulsed potentials for urea synthesis from carbon dioxide and nitrate. [Qi Dong and colleagues](https://www.nature.com/articles/s41586-022-04568-6) used thermal pulses. A [pulsed nitrogen reduction study](https://doi.org/10.1021/acsaem.5c01302) also addressed hydrogen competition. The systems and controls differ.

**N1** denotes the contribution of this calculation, without a priority claim. It links a specified rate model to three distinct static comparisons, a reproducible failure of the original efficiency threshold under transport, a smaller pulse that passes, and machine-checked algebra. Literature precedent and the missing experimental parameters preclude a claim of a new universal limit.
