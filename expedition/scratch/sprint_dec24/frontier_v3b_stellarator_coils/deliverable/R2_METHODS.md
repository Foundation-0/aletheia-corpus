# What the field and force calculations measure

The independent code reads positions and currents from the seven coil exports. It uses the four supplied radii to compare the same lines. The separate search reuses the original optimiser. Its fitted errors never enter the field measurements.

## Vacuum surfaces

Lengths below are in units of the nominal major radius. The field unit is $G/R_0$, with $G=\mu_0\sum |I_j|/(2\pi)$ for these singly linked coils. The measured potential advance agrees to better than $10^{-7}$ relative. The mean on-axis fields along arclength are 0.9430, 0.9436 and 0.9452 T for the main three designs at nominal 1 T. Reactor values use the same convention.

| Set | Axis ι | Edge ι | Well % | RMS % | Real % | Peak κ | Plasma gap | Coil gap | Length |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Eight | .424868 | .419983 | .8092 | .23532 | .33348 | 3.00069 | .350835 | .098040 | 63.315 |
| Eight, wide | .417766 | .419975 | .6447 | .32260 | .45718 | 3.50898 | .399999 | .098895 | 63.202 |
| Sixteen, cap 3 | .427068 | .419978 | .4751 | .30011 | .42525 | 3.01057 | .349722 | .098694 | 92.589 |
| Sixteen, cap 5 | .414102 | .419976 | .4933 | .24656 | .34943 | 4.31946 | .349680 | .098787 | 89.728 |
| Sixteen, two stages | .405227 | .419782 | .5588 | .30831 | .43697 | 5.10799 | .333660 | .090956 | 87.011 |
| Eight, two stages | .397895 | .419383 | .5852 | .60434 | .85657 | 5.11605 | .326622 | .090257 | 64.008 |
| Hybrid | .458611 | .419843 | .4439 | 1.16306 | 1.64817 | 4.58833 | .349475 | .090948 | 64.000 |

The raw [comparison table](r2_discrepancies.csv) pairs every printed cell with its independent value. Each relative difference is $(x_2-x_1)/x_1$. The archive comparison uses unrounded values. Ratios against near-zero coordinates can be large. The two quadrature diagnostics use different sample grids and norms. The two puncture fits use different validation splits.


* For each filament, Fourier interpolation and spectral differentiation provide $x$ and $dx$. The trapezoidal sum integrates $10^{-7}I\,dx\times(P-x)/|P-x|^3$. The largest pointwise relative field change from 96 to 192 nodes on the fitted edges was $1.41\times10^{-8}$. This checks integration of the given interpolant. Missing high harmonics cannot be recovered from the export.

* A fixed point of the half-turn map locates the axis. Centred differences of the full map give its rotation from the trace and orientation of its linearisation on the branch $|\iota|<1/2$. Round 1 printed the innermost finite-radius value as the axis. The clearest difference is the hybrid, 0.4562 there versus 0.4586 on axis.

* DOP853 integrates $d(R,Z)/d\phi=R(B_R,B_Z)/B_\phi$ for 200 turns with relative and absolute tolerances $10^{-10}$ and $10^{-12}$. The clockwise winding about the axis gives the signed transform. A sine taper suppresses endpoints. For short or slowly converging traces, a least-squares fit refines the common section frequency.

* The section fit uses 16 poloidal harmonics on 64 planes per field period. A fixed random fifth of the punctures tests prediction. The worst plane RMS across the 28 lines was 0.000318. Every sampled polygon enclosed the next smaller section without a detected crossing. Near $2/5$, withholding every fifth point instead gives an ill-conditioned extrapolation.

* The toroidal flux $\Phi$ comes from the vector potential around a section. The turn average $V'=\oint dl/B$ is $dV/d\Phi$. Using $\psi=\Phi/(2\pi)$ introduces a constant factor without changing the sign test. For eight coils the four outward slopes are −0.885, −0.851, −0.772 and −0.639. The tabulated well is $100[1-V'_{edge}/V'_{axis}]$.

* A separate 50-turn, 15-radius scan to 1.08 times the launch offset used $10^{-9}$ relative tolerance. All lines survived. Both two-stage fields show small increases in $V'$ near or beyond the edge in this shorter scan. Finite differences do not prove pointwise $V''<0$ or stability at finite pressure.

### The three symmetry norms

In current-free vacuum $B\cdot dx=G\,d\zeta$. Invert that potential to sample uniform Boozer toroidal angles. At fixed $\zeta\bmod\pi$ fit a Fourier series in the poloidal advance across periods. Shift each fit by its within-period advance to obtain a rectangular $(\theta,\zeta)$ grid. The phase convention is $m\theta-2n\zeta$. A near rational can prevent one line from adequately sampling this grid.

Let $P=\sum_{n\ne0}|\widehat B_{mn}|^2$ sum all signed complex modes and $B_{00}=\langle B\rangle$. Parseval gives the same $P$ as the mean square after subtracting the toroidal mean at each poloidal angle. Round 1 estimates $\sqrt{P/\langle B^2\rangle}$. The complex ratio is $\sqrt P/B_{00}$. A real sine and cosine pair per distinct wave vector gives $\sqrt{2P}/B_{00}$.

[Independent mesh checks](r2_mesh.json) give RMS errors below $10^{-5}$ in $x_\zeta+\iota x_\theta=G\mathbf B/B^2$ at mid-radius and edge for the main three sets. An 80-turn refit with 192 source nodes, 128 planes and 20 poloidal harmonics gives 0.235329%, 0.300114% and 0.246563% RMS.

### Displacement experiment

Twelve random draws for each of twelve cases perturb the curves independently using modes 0 through 3 with amplitudes proportional to $1/(1+m)$. The axis is now a fixed point of the full-turn map. The repeat uses 64 coil nodes, 80 turns at relative tolerance $10^{-7}$, and two radii. An eight-mode fit tests held-out points and estimates the residual in potential angle.

| Displacement / R₀ | Eight | Sixteen, cap 3 | Sixteen, cap 5 | Sixteen, two stages |
|---|---:|---:|---:|---:|
| .002 | .2557% | .3058% | .2604% | .3212% |
| .005 | .3347% | .3431% | .3240% | .3942% |
| .010 | .5298% | .4707% | .4811% | .5792% |

These are medians. All cells passed 12/12 with the refined rotation fit, both section errors below .005 and edge RMS below 1%. The original fixed-step analysis gave 11 and 10 passes for the last column at the two larger errors. The pass counts depend on analysis choices. Twelve draws cannot establish a small failure probability.

## Coil load and build

Distances refer to centrelines and the traced edge. We refine close pairs by minimising the separation of interpolated curves and sections from discrete closest-point seeds. These numerical minima have no global certificate. The exported nominally planar shape has an RMS distance of $5.4\times10^{-6} R_0$ from its best plane. It is only approximately planar.

An ideal filament has divergent self-field. The finite filament column below is the force from all other filaments. Round 1 softened the self-distance squared by $0.05^2/\sqrt e$ at 192 nodes. Repeating this prescription agrees with the seven archived peaks within $7\times10^{-13}$ relative. A separate 384 to 768 node check changed the peaks by less than 0.04%.

For a circular pack of radius $a=\sqrt{|I|/(\pi J)}$ and inward principal normal $n$, the local approximation in N/m is

$$F=I\hat t\times B_{other}-10^{-7}I^2\kappa[\ln(8/(\kappa a))-3/4]n.$$

The maximum follows vector addition at each point. Mutual loads scale by $R_0 B_0^2$ and current by $R_0 B_0$ relative to unit scale. We recompute the logarithm and radius at each scale. The model neglects nonlocal self-interaction beyond the local loop estimate, winding orientation and field variation across the pack.

| Set | R1 kernel 1 m | Mutual 1 m | Pack 1 m | Mutual 5 m | Pack 5 m | Free gap 5 m |
|---|---:|---:|---:|---:|---:|---:|
| Eight | 1.225 | 1.093 | 1.251 | 153.5 | 175.3 | 31 mm |
| Eight, wide | 1.392 | 1.192 | 1.453 | 167.4 | 203.8 | 39 mm |
| Sixteen, cap 3 | .538 | .514 | .538 | 72.3 | 75.5 | 166 mm |
| Sixteen, cap 5 | .518 | .495 | .507 | 69.6 | 71.1 | 169 mm |
| Sixteen, two stages | .544 | .502 | .594 | 70.6 | 83.2 | 132 mm |
| Eight, two stages | 1.196 | .888 | 1.326 | 124.7 | 185.5 | −15 mm |
| Hybrid | .974 | .955 | 1.083 | 134.1 | 151.5 | −21 mm |

Loads are MN/m at 1 T and 5.3 T respectively. Negative gaps mean overlapping circular envelopes. The illustrative REBCO build uses an aggressive gross $J=100$ A/mm². Peak ampere-turns are 17.05, 8.78 and 8.76 MA, giving maximum radii 233, 167 and 167 mm. For the eight-coil example the maximum area is 0.1705 m². A 40 kA turn would require roughly 426 turns in that winding.

The [HELIAS REBCO study](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/strain-optimisation-for-rebco-hightemperature-superconducting-stellarator-coils-in-simsopt/43B0066CB70531249ACBAA0309B463F7) uses 11.8 MA in 58 cm square, about 35 A/mm². At that density all seven sets overlap. At 80 A/mm² the main eight overlap by 23 mm. The two baselines retain 126 and 130 mm.

The [STEP magnet discussion](https://pmc.ncbi.nlm.nih.gov/articles/PMC11423674/) illustrates the pressure to raise engineering current density in compact machines. These scenarios do not verify critical current, strain, support stress, shielding or quench margins. No finite-build magnetic equilibrium was traced.

The eight-coil sum of $|I|L$ at unit scale is 39.56 MA m versus 28.95 and 28.04. Dividing by the same current per turn gives the required conductor length before leads and joints. No claim about material savings follows from the shorter sum of centrelines.

## Equal CPU budgets

The original solver continued its saved eight and sixteen-coil states. Linear interpolation of the four cap-3 coil coefficient vectors at three sector midpoints supplied the twelve-coil seed, with equal initial currents. All families used order six, the same two surface resolutions, 64 source nodes, 8 per-coil length cap, a .352 plasma distance penalty, .100 separation penalty and the original well objective.

One process per job used one BLAS thread. The common checkpoint and cumulative budgets were 60 and 240 process CPU seconds. Finishing the current iteration added up to 1.3 seconds. Early damping stops restarted with the remaining time. We doubled the number of schedules by also tripling the RMS residual weight, which multiplies its squared contribution by nine.

The [trial archive](r2_search_results.json) records every state measurement, elapsed CPU time and evaluation count. Each checkpoint was independently traced for 80 turns, adjusting its launch offset to $A=5.91\pm0.001$. Edge transforms lay between .41996 and .42001. The runs match additional budgets. They inherit different starting points and prior optimisation histories.

| Family | Weight | RMS at 60 s | RMS at 240 s | Final path | Final load MN/m | Final plasma gap | Final coil gap |
|---|---:|---:|---:|---:|---:|---:|---:|
| Eight | 1 | .2160% | .2097% | 62.82 | 155.0 | .35026 | .09704 |
| Twelve | 1 | .2261% | .1420% | 80.24 | 93.2 | .35045 | .09809 |
| Sixteen, cap 3 | 1 | .2699% | .2184% | 107.32 | 79.1 | .34978 | .09771 |
| Sixteen, cap 5 | 1 | .2434% | .2389% | 90.39 | 72.4 | .34961 | .09832 |
| Eight | 3 | .1571% | .1527% | 63.45 | 149.7 | .35098 | .09710 |
| Twelve | 3 | .1017% | .0721% | 78.59 | 98.6 | .35002 | .09871 |
| Sixteen, cap 3 | 3 | .1434% | .1293% | 98.28 | 77.2 | .34929 | .09836 |
| Sixteen, cap 5 | 3 | .1630% | .1356% | 91.02 | 74.2 | .34941 | .09792 |
| Eight, axis fit | 1 | .4990% | .4872% | 64.00 | 162.0 | .34966 | .09753 |

The twelve-coil, weight-three point is nondominated on path, peak load and RMS within these trials. A 200-turn repeat gives .07209%, a .4555% well and peak curvature 3.0052. Its best spacing falls short by .00129. These soft-cap results cannot certify a feasible Pareto frontier. At 240 s the two weight-three sixteen-coil rows also fall slightly short of .350 plasma clearance.

The axis trial added a penalty on the full field vector at 64 axis points, targeting the unit tangent times $2\pi/L$ to respect fixed $G$. The final RMS mismatch was .000341 T. The solved axis stayed within .000067 in sampled sections. Matching the axis proved possible. The trial did not prescribe all transverse derivatives, reproduce the exact second-order expansion or prove an obstruction.

## Collisionless orbits and effective ripple

These tests concern the original eight and two original sixteen-coil baselines. They use the measured vacuum surfaces. The outermost launch surface defines the absorbing edge. Its status as the last closed surface is unknown.

### Trapped wells

We implement the [Nemov field-line formula, equations 6 and 7](https://info.fusion.ciemat.es/OCS/EPS2003/PDF/P1_012.PDF) from the authors' 2003 restatement of Nemov et al., Physics of Plasmas 6, 4622 (1999). Use normalised $R_{ref}=B_{ref}=1$, $b=B_{turn}$, $dM=dl/B=G\,d\zeta/B^2$, $P=|\nabla\psi|$ and $D=P k_G$ for signed geodesic curvature $k_G$.

$$I_j=\int_j\sqrt{1-B/b}\,dM,\qquad H_j=b^{-1/2}\int_j\sqrt{1-B/b}(4/B-1/b)D\,dM.$$

$$\epsilon_{eff}^{3/2}=\frac{\pi}{8\sqrt{2}}\frac{\int dM}{(\int P\,dM)^2}\int_{B_{min}}^{B_{max}}db\sum_j H_j^2/I_j.$$

In vacuum $\nabla\psi=x_\theta\times\mathbf B$, so $P=B|x_\theta|$. Using $\boldsymbol\kappa=\nabla_\perp\ln B$ gives $D=-\partial_\theta B$ up to flux orientation. A common sign disappears on squaring. Replacing $\partial_\theta B$ with $-\partial_\zeta B/\iota$ removes a total derivative with equal endpoint values. Both forms are tested.

Each interval with $B<b$ and two turning points contributes separately. Omit end fragments, refine crossings on a cubic spline and use sine-mapped Gauss quadrature inside each well. The pitch integral uses cosine-spaced midpoint nodes. The final estimate uses 256 turns, 384 pitch values, 224 samples per period and 192 quadrature points per well.

| Original field | Mid, 64 turns | Mid, 128 | Mid, 256 | Mid, phase shifted | Edge, 256 |
|---|---:|---:|---:|---:|---:|
| Eight | 3.86e-7 | 3.46e-7 | 3.01e-7 | 3.03e-7 | 8.15e-6 |
| Sixteen, cap 3 | 1.58e-6 | 5.13e-7 | 5.13e-7 | 5.12e-7 | 1.12e-5 |
| Sixteen, cap 5 | 1.72e-6 | 4.76e-7 | 4.74e-7 | 4.74e-7 | 1.21e-5 |

All columns give the three-halves power. The coarse results show sensitivity to cancellation and narrow wells. The direct derivative at 128 turns gave 3.01, 5.05 and 4.66 times $10^{-7}$. Removing all nonaxisymmetric field amplitudes gave less than $10^{-20}$. Treat the numbers as estimates of the low-collisionality geometry factor. No independent NEO calibration was performed.

### Alpha particles

A toroidal flux integral locates $s=\Phi/\Phi_{edge}=0.25$ within $2\times10^{-6}$. The line at half the eight-coil launch offset starts at $s=0.23575$. A common seed of 981177 generates 216 positions per field with density proportional to the Boozer volume Jacobian $G/B^2$ and uniform pitch cosine on [−1,1]. Gyrophase is absent from guiding-centre dynamics.

Let $v_0=\sqrt{2E_0/m}$ for a 3.5 MeV alpha of charge $2e$, $u=v_\parallel/v_0$, $\lambda=(1-u_0^2)/B_{birth}$, $\rho=mv_0/(2e R_0 B_{ref})$ and $\hat b=\mathbf B/B$. Position, time and field units are 5 m, $5\,\mathrm m/v_0$ and 5.3 T. In curl-free vacuum the first-order guiding-centre equations reduce to

$$\dot x=u\hat b+\rho(u^2/B^2+\lambda/(2B))\hat b\times\nabla B,\qquad\dot u=-\tfrac12\lambda\hat b\cdot\nabla B.$$

The C++ kernel uses the fixed eighth-order step of DOP853 with step at most 0.12 in these units. Quintic splines interpolate the cylindrical field components and scalar magnitude independently on 104 planes per period at transverse spacing $1/56$. The moving grid follows an analytic approximation to the axis. Differentiating the scalar spline includes the motion of the grid.

A signed distance spline fitted to the outer sections flags the first endpoint outside. The largest sampled error of this distance on the reconstructed edge was .00207 radii, about 10 mm. At launch sites, maximum field-vector and gradient errors against direct sums and their centred differences were below $1.4\times10^{-7}$ and $1.1\times10^{-5}$ in normalised units.

The code evolves $u$ through turning points without renormalising energy. The worst $|u^2+\lambda B-1|$ was $1.25\times10^{-6}$. Magnetic moment is constant by construction. Reconstructing $\lambda$ from $(1-u^2)/B$ gives a maximum relative discrepancy of $8.75\times10^{-6}$. This is a consistency check of the same invariant. It cannot test breakdown of magnetic moment conservation in full gyromotion.

| Field | By 100 µs | By 1 ms | By 10 ms | Wilson 95% interval |
|---|---:|---:|---:|---:|
| Eight | 26 | 34 | 34 | 11.5 to 21.2% |
| Sixteen, cap 3 | 28 | 35 | 37 | 12.7 to 22.7% |
| Sixteen, cap 5 | 23 | 31 | 35 | 11.9 to 21.7% |

The paired discordant counts, eight only versus baseline only, were 0 versus 3 and 3 versus 4. A second grid with 144 planes, spacing $1/72$ and step .078 gave identical classifications on the first 32 launches per set. Sampling intervals omit model and interpolation errors. The comparison cannot isolate modular ripple from geometry or finite orbit width. It says nothing about slowing down to thermal energy.

Each row of `orbits` in [the particle archive](r2_transport_results.json) stores time in model units, maximum energy and inferred moment errors, closest signed distance, velocity sign changes, $\lambda$, final $R,\phi,Z,u$, loss flag and a reserved zero. Starts store $R,\phi,Z,u$. Each particle reached the chosen edge or 10 ms.

## Public comparison and novelty

[Landreman and Paul, PRL 2022](https://terpconnect.umd.edu/~mattland/assets/pdf/LandremanPaul_2022_PRL_Precise_quasisymmetry.pdf) targeted two periods, aspect six and mean transform .42. Their precise QA solution ranges from .423 to .416. They report individual violating harmonics at most 50 µT for 1 T mean field. A largest harmonic cannot fix the root sum of squares.

[Wechsung et al., PNAS 2022](https://pmc.ncbi.nlm.nih.gov/articles/PMC9060451/) used four distinct modular coils per half-period, 16 total. The longest sets reach individual errors around or below 50 µT. The paper's figure 2 does not establish a universal 0.1 to 0.5% RMS range. Published alpha fractions depend on scale, boundary and runtime. We did not pool them with our results.

[Giuliani's global optimisation](https://doi.org/10.1017/S0022377824000412) and [the expanded QUASR study](https://arxiv.org/abs/2409.04826) precede this work. We screened the [Navigator index](https://quasr.flatironinstitute.org/QUASR.pkl) as data without deserialising objects. It contains 371,701 rows. Rows can describe similar or repeated designs.

The screen keeps zero helicity, two periods and the listed number of coils per half-period. The next column also requires $|A-5.91|\le1$ and $||\bar\iota|-.42|\le.05$. The last column further requires measured length at most 63.3 and curvature at most 3.01. The index lacks the required matched force and plasma clearance tests.

| Total coils | QA rows | Near the target | Also short and low curvature |
|---|---:|---:|---:|
| 8 | 27,229 | 932 | 10 |
| 12 | 24,330 | 1,153 | 10 |
| 16 | 12,331 | 633 | 0 |

From each eight-coil subset we took the lowest database error. We recomputed the surface RMS in our convention because the index uses a different objective. Each public set was traced for 200 turns at its supplied outer surface, then 80 turns at the adjusted aspect with a fitted rotation frequency. The adjusted surface extends beyond the original target.

| Public case | Length | Peak κ | RMS at A≈6.67 | RMS at A≈5.91 | Adjusted gap | Adjusted ι | Adjusted well |
|---|---:|---:|---:|---:|---:|---:|---:|
| [Lowest index error](https://quasr.flatironinstitute.org/simsopt_serials/0766/serial0766425.json) | 72.0 | 4.165 | .0246% | .0399% | .364 | .3961 | −3.03% |
| [Lowest after length and curvature cuts](https://quasr.flatironinstitute.org/simsopt_serials/0361/serial0361944.json) | 50.0 | 2.893 | .3435% | .4907% | .283 | .3978 | −3.20% |

An 80-turn fit on the second native surface had condition number 45,005 near the 2/5 resonance and was discarded. The 200-turn fit reduced this to 1.55 and recovered the database aspect. For the first adjusted case the simple winding average gave a section error of .0114 at 100 turns. Frequency fitting reduced that to less than $10^{-6}$ on the shorter trace. These comparisons are sensitive to line analysis.

The numerical rows, theoretical identities and coil count all remain N0 for novelty. The metadata screen and two retraces cannot establish priority or global dominance. We assign neither N1 nor N2. The [data release](https://zenodo.org/records/13717741) credits Andrew Giuliani. The two sets of extracted coefficients in `public_inputs.json` preserve their public identifiers and source hashes.
