# Independent audit of lithium pressure, fracture and stripping limits

**PARTIAL.** The numerical tables reproduce. They do not establish safe current densities for all crack depths or both plate thicknesses. Two designs fall short of their targets between the tested depths or below the first one. A short reverse pulse also lowers the peak in a modelled LPSCl crack. No cell was tested.

| Verdict | What the evidence supports |
|:--|:--|
| VERIFIED | The original file seal, numerical rebuild, half-plane stress intensity, force balance, stripping arithmetic and nine finite Lean theorems |
| PARTIAL | Coupled critical current density (CCD), discrete skin design, five LLZO waveforms and the stack-pressure optimum, under the chosen laws |
| OBSTRUCTION | A general fracture bound for widening cracks, continuous protection by the shipped skins, transfer to thin plates and universal optimality of direct current (DC) |

## What was checked

All ten original hashes passed before editing. The original manifest had SHA-256 digest `22c32d0350f2c011376eea6b5b0069ea1fe0407b74f06cee8d53496d286de18b`. The study code and original numerical files remain unchanged.

The rebuild passed with `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. Each run used the CPU with at most four workers. Each reproduced the three study files within the runner's relative and absolute tolerances of 10⁻⁶ and 10⁻⁹. A separate rebuild into a temporary copy produced byte-identical study JSON files in all three modes. The timings vary.

[Independent calculations](audit_verifier.py) use the Python standard library and read only the two study data files. The [receipt](audit_receipt.json) was byte-identical across the three modes. It records attempted falsifications as well as matches. Successful execution means the findings reproduce, including failures of the original claims.

[Separate probes](solver_probes.py) exercise the study solver directly. Their [results](solver_probes.json) include the grid comparison, a check of Newton derivatives, depths missed by the tables and a periodic solution of the transient problem. These probes share the study equations and implementation.

## Fracture mechanics

### The tip singularity checks out

Bueckner superposition uses the stress on the prospective crack plane in the uncracked solid as a face traction. The calculation assumes a straight open slit in plane strain. Residual compression contributes with the opposite sign to internal pressure.

Write `z=x/a` and `t=√(1-z)`. The dimensional weight is `h(z)/√a`. At the tip its leading term is `√(2/π)/√(a-x)`. After changing variables the integrand has weight `2t h(1-t²)`, finite at zero. The solver's limiting coefficient differs from the analytic coefficient by 9.2 parts in 10¹⁰.

The independent calculation differentiates the Wigglesworth opening expansion in [Fett and Munz, KfK 5290, §3.1](https://publikationen.bibliothek.kit.edu/270036728/4212179). It uses terms through degree 20 and integrates the resulting polynomial exactly on each linear skin segment. It avoids fitting the solver's opening or using either study discretisation.

| Half-plane integral | Study | Independent expansion |
|:--|--:|--:|
| Constant traction, m₀ | 1.98784644 | 1.98787700 |
| Unit ramp x/a, m₁ | 1.21034294 | 1.21034458 |
| Creep moment at n = 6.6 | 1.10478771 | 1.10478934 |
| Tip weight divided by leading term at 1-z = 0.01 | 1.0057128891 | 1.0057128895 |
| Same ratio at 1-z = 0.000001 | 1.0000005688 | 1.0000005688 |

The discrepancy in m₀ is 15.4 parts per million. Normalising the study moments by √π gives 1.12152226 and 0.68286288. The four stored pressure profiles give independent K values of 1.000002, 1.000033, 0.230001 and 1.000027 MPa√m in file order, including the graded skin.

### Thickness changes the answer

The study uses a half-plane for elasticity and ionic transport. Thickness enters its balancing stress. For an isolated 20 µm edge crack in a long strip with two traction-free edges and free bending, the second edge increases the opening response. The table gives K divided by traction amplitude and √a.

| Thickness | a/H | Green function m₀ | Tada fit | Fett fit | Green function m₁ | Fett ramp |
|:--|--:|--:|--:|--:|--:|--:|
| 0.5 mm | 0.04 | 2.00909 | 2.02128 | 2.03365 | 1.21891 | 1.22916 |
| 0.1 mm | 0.20 | 2.42358 | 2.42234 | 2.44011 | 1.38271 | 1.39061 |

The [Tada expression](https://research.tudelft.nl/files/176937641/Fracture_Mechanics.pdf) and Fett and Munz equation 3.1.18 with Table 5 are handbook fits. Their disagreement at small depth ratios matters for a 0.2% sizing margin. The singular coefficient alone cannot determine either moment.

For reproducibility, scale length by H and Fourier transform parallel to the free edges. The Airy stress function obeys a biharmonic equation. For half-opening u its source is `-2E' u''` in each Fourier mode. The full-line inverse kernel is `(1+k|x-y|)exp(-k|x-y|)/(4k³)` for positive wave number k.

Impose zero Airy value and slope at x = 0 for the first free edge. The remaining correction is a combination of `sinh(v)-v cosh(v)` and `v sinh(v)` with `v=kx`. Both vanish with their slopes there. Cancel the value and slope at x = 1, differentiate twice in x for normal traction and invert the transform. The two-by-two determinant is `sinh²(k)-k²`.

In crack-length units, M maps opening to this extra traction. The half-plane compliance G follows by integrating products of stress intensities over increasing crack length, from the elastic energy derivative `K²/E'`. Solve `f=p+MGf` for effective traction, or its transpose for the weights. The same correction acts on the skin and the pressure.

This uses the continuum Green function with numerical integration and a truncated reference opening. Changing from 6 to 9 spatial nodes and from 12 to 20 integration points per Fourier panel shifts either moment by less than 3 × 10⁻⁹. That test excludes expansion error, finite strip length, clamping and three-dimensional effects.

At 1% of crack length behind the tip, the finite to half-plane weight ratios are 1.000415 and 1.007864 for 0.5 and 0.1 mm respectively. At one millionth of crack length they are 1.000000042 and 1.000000790. Both converge to the same leading singularity. The larger change in integrated loading comes from the rest of the crack.

The uniform and ramp increases are 1.07% and 0.71% at 0.5 mm, then 21.92% and 14.24% at 0.1 mm. Holding the load line fixed at 5 mA/cm², 20 °C and 13.4518 MPa gives the following ratios after subtracting the actual graded stress profile.

| Material | Half-plane K/K_Ic | 0.5 mm strip | 0.1 mm strip |
|:--|--:|--:|--:|
| LLZO | 0.9964 | 1.0090 | 1.2562 |
| LPSCl | 0.9829 | 0.9971 | 1.2775 |

A ratio above one removes the claimed margin. The flowing lithium may still relax pressure. These are mechanical corrections to the assumed load, with no second electrode in the electrical problem. A finite-cell CCD requires its electrical and mechanical boundary conditions.

## Does the pressure bound survive widening?

The wall sign argument works for a fixed comparison solution below the uncracked potential. Nonincreasing width is sufficient with the given flow coefficients. Widening alone neither verifies nor disproves that comparison for an individual crack.

The solver's weight drops from 1.463190 at the mouth to 1.461837 near x/a = 0.16585. The independent expansion also drops. Global increase of h was used in the proposed extension, the upper creep argument and the explanation of the skin dual. Positivity alone suffices for the conditional load line proof.

### A widening channel that exceeds the integrated line

This construction tests the stated class of increasing kinetic laws. It allows a prescribed width, linear kinetics and local stripping during net plating. It makes no claim that a particular elastic slit in the study has this width.

Scale depth to one, the applied flux to one and potential by the ohmic drop over the crack. Measure pressure in the same voltage units relative to the stack. Take both linear interfacial resistances to be ρ = 100 in units of a/κ. The uncracked potential is `ψ=ρ+x`. For wall influx f, the pressure is `P=ψ-Gf-ρf`.

The symmetric Green kernel for a reflecting wall with a Robin surface, where surface flux is proportional to potential, is

```text
π G(x,y) = -log|x-y| - log(x+y) + 2 ∫₀^∞ exp(-t) log(x+y+ρt) dt.
```

The image terms give `∂x G(0,y)=G(0,y)/ρ`. The direct logarithm supplies the unit flux singularity. The disturbance decays at infinity. This solves the electrical problem, including redistribution on the flat surface.

Let `b(x)=[1-((x-c)/l)²]₊³`. Choose small ε and a still smaller entrance length δ. Prescribe outward flow q, so that conservation, tip flux and mouth pressure hold by construction.

```text
e(x) = exp(-x/δ)
A = [ρ + ε (G b')(0)] / [ρ + (G e)(0)]
q(x) = ε b(x) + A δ [e(x)-e(1)]
f = -q' = -ε b' + A e
P(0) = 0,    q(1) = 0.
```

A tends to one. The compact smooth bump perturbs the pressure slope by O(ε). The direct and reflected negative logarithms convolved with the decreasing exponential have nonpositive derivative. This follows by writing the even exponential as a positive mixture of centred interval indicators. The local term `-ρAe` also increases.

The remaining image derivative is bounded by its integral at x = 0, of order `δ(1+|log δ|)/ρ`. Hence P' stays positive for sufficiently small ε and δ. At each interior point choose w by solving `Q(w,P')=q`. Q increases continuously from zero to infinity in w for positive slope. Flow is tiny before the bump and appreciable within it, so this channel widens.

For `W=ρh+Gh`, symmetry and integration by parts give the excess over the line as `-ε ∫ b W' - A ∫ e W`. The last term vanishes with δ. The receipt evaluates the first coefficient by principal-value integration and two quadrature orders.

| Weight | c | l | Excess per ε as δ tends to zero |
|:--|--:|--:|--:|
| Independent edge expansion | 0.10 | 0.045 | +0.063684 |
| Strictly increasing 1 + 0.0001x | 0.50 | 0.10 | +0.028714 |

For the increasing test weight the sign also follows analytically. Over the bump, the direct and reflected logarithms contribute at most `log(0.6/1.4)+0.0001` to π times the derivative. The last image contributes at most `2(1.0001)[log(1+100/0.4)+1]/100`, by splitting the integral at t = 1. Adding `πρ × 0.0001` still leaves a negative derivative.

Thus the extension fails even with an increasing weight. For the edge weight the sign is numerical. Choosing toughness strictly between the line and actual intensity would give fracture below the predicted root. The construction uses an arbitrarily narrow entrance. It does not resolve the narrower question with fixed minimum gap, symmetric Butler-Volmer kinetics and the study's elastic opening law.

## Solver and verifier

The charge calculation uses image logarithms and zero total excess current on one side of the slit. The surface and crack currents share a potential reference. The wall law subtracts pressure and wall resistance. Flux is positive towards the mouth. Each wall supplies its own half-gap, so no extra factor of two enters conservation.

The steady pressure gradient starts in logarithmic variables. Newton can switch to signed gradients. The signed solution is used for the reported fields, while its negative entries are clipped for a subsequent starting guess. The step limiter allows residual increases. The log-current root search assumes it can track a branch. It cannot exclude an earlier crossing or a second solution.

Central differences checked every Jacobian column in a steady soft-layer case and a signed transient case. The largest block error, divided by the larger of one and the column maximum in that block, was 1.07 × 10⁻⁹. The implementation uses `q' = -(V/F)j_n + ∂w/∂t`. The minus sign on storage in the solver's opening comment is a typo.

| Diagnostic | Original | Finer grid |
|:--|--:|--:|
| Runs, including 25 capped at 100 mA/cm² | 216 | 216 |
| Width increases at sampled nodes | 110 | 92 |
| Largest pressure divided by line | 0.998747 | 0.998751 |
| Largest absolute scaled residual | 3.56 × 10⁻¹⁴ | 2.85 × 10⁻¹⁴ |
| Largest relative far-field error | 0.0007041 | 0.0001238 |

The 216 entries comprise 108 depth cases and two strengths at each of 54 joint designs. Those strength checks use a 20 µm flaw even when a different depth limits the table. Only 96 original width increases exceed one part per million. The maximum pressure ratio among the 110 is 0.996956. A sampled sign is insufficient to certify the whole profile at every smaller current.

All 191 finite crossings survived refinement. The minimum finite ratio to the reported floor or joint value is 1.01018. The other 25 runs reached the search cap. Three of those have a calculated floor above the cap, so their ordering was never tested. The original five grid pairs differ by at most 0.00537%.

On the full set, 23 finite changes exceed 0.01%. The largest is 0.03072% for a 0.5 µm LPSCl flaw with the soft layer. The fine solve for a 0.5 µm lined LLZO flaw at tenfold strength failed to start at 947.88 A/m². Interpolating the coarse fields recovered the solution. It reached the cap at K = 0.66430 MPa√m.

The minimum sampled fine half-gap was 4.479 nm. The largest original smoothed contact pressure was about 72 Pa. These checks apply at the crossing or cap. At zero current and the reported best pressure, the unconstrained LPSCl opening for the 5 mA/cm² graded skin gives a minimum half-gap of **−235.5 nm**. Face contact invalidates the open-crack assumption there.

The original second program checks four detailed profiles. Its largest relative pressure reconstruction error is 0.000997. It clips negative reconstructed flux, samples the potential at nine wall and three flat points and checks wall kinetics directly. It does not rerun the elastic pulses. Seven of eight nearly uniform potential trials give finite upper brackets, with ratios 1.046 to 1.459.

Three separate corruptions passed the relevant original numerical checks in isolation. Adding 0.1 V to the first flat potential passed the profile test. Increasing the first pulse peak by 30% passed the pulse test. Setting the thin plate tension to zero while inflating the uniform cost passed the skin test. File hashes and the rebuild are separate safeguards.

The independent controls rejected **6 of 6** corruptions for the intended reasons. These changed thin plate balance, pulse order, toughness, the sign of K, net charge and the stripping limit. The original verifier rejected its own 16 controls. Neither set establishes coverage of all possible corruptions.

## Compression and buried cracks

The independent calculation uses constant stresses on 100 and 240 cells. It solves the lower triangular shielding equations and the transposed equations for nonnegative depth weights. Matching costs prove optimality for those finite constraints. The study uses 80 linear intervals. Its separate linear programme agrees within 2.51 parts per million on integrated cost.

| Material and design | Peak MPa | Study S, N/m | Independent S, N/m | Uniform S, N/m |
|:--|--:|--:|--:|--:|
| LLZO 5 | 222.68 | 1512.12 | 1512.34 | 2162.46 |
| LLZO 5 with contact | 165.40 | 711.29 | 711.40 | 1240.69 |
| LLZO 10 with contact | 416.70 | 3409.10 | 3409.61 | 4506.52 |
| LPSCl 5 | 257.70 | 4483.05 | 4483.20 | 4638.51 |
| LPSCl 5 with contact | 82.90 | 990.26 | 990.36 | 1144.64 |
| LPSCl 10 with contact | 169.55 | 2344.99 | 2345.67 | 2582.12 |

At 20 °C the sizing pressures are 13.452 and 16.383 MPa for 5 and 10 mA/cm². The code adds 0.2% to the plating target. For 5 without a contact change, uniform compression costs 43.01% and 3.47% more than graded compression. Using the uniform cost as denominator, the savings are 30.07% and 3.35%. The uniform row in [the summary](FINDINGS.md) instead fixes the cost.

The linear programme constrains 160 depths. The separate 60-depth shielding test begins at 0.4 µm. Neither ensures continuous coverage. The study's ten design depths are 0.5, 1, 2, 5, 10, 12, 14, 16, 18 and 20 µm. Testing 100 points on each first ramp exposes two misses at the reported joint stack pressures.

| LPSCl design | Depth, µm | Table | Study kernel at new depth | Independent ramp minimum |
|:--|--:|--:|--:|--:|
| 5 | 0.25411 | 5.00825 | 4.95957 | 4.95948 |
| 10 with contact | 1.08421 | 10.01893 | 9.99631 | 9.99613 |

The first depth lies below the smallest tabulated crack. The second lies between 1 and 2 µm. At 0.254 µm the initial half-gap is only 2.54 nm. Continuum mechanics at this scale is itself an assumption.

For mirrored skins, tension positive, `∫σ_res dx = T(H-2d)-2S`. Integrating every pair of profiles at both thicknesses leaves less than 2 × 10⁻¹² N/m of unbalanced force. Symmetry cancels moment about the midplane. Force balance fixes the mean tension. A uniform interior makes that mean the smallest possible peak.

| Skin sized for 5 | T at 0.5 mm | T at 0.1 mm |
|:--|--:|--:|
| LLZO | 6.5744 MPa | 50.4040 MPa |
| LPSCl | 19.4915 MPa | 149.4350 MPa |

For an isolated internal slit of **full length 2a**, the infinite-plane estimate is `K = T√(πa)`. At full length 1.5 µm, 149 MPa gives 0.22871 MPa√m and the unrounded tension gives 0.22938. Both lie below 0.23. Critical full length is 1.5081 µm. Taking 1.5 µm as the half-length gives 0.32439. Geometry and toughness uncertainty exceed this small margin.

## Pulse tests at equal net current

The independent transient uses finite volumes through depth, analytic logarithmic panel integrals and a nonlocal elastic compliance from the weight function. It imposes mouth pressure, zero tip flux, surface current balance and signed power-law flow. It uses backward Euler with Newton iteration and accelerates convergence of the pressure over repeated periods.

The LLZO check uses 9 and 16 cells with 24 and 60 nominal time steps. Pressure mismatch across the final period is below 3 × 10⁻⁶ of the DC maximum. The separate study probe solves directly for matching initial and final widths using the derivative of the whole cycle. It uses 40 steps in each phase for the original five cases.

All five use a 10 µm slit, 25 °C and 5 MPa. The mean is 18.265 mA/cm² for bulk lithium and 5.397 for tenfold flow stress. The table gives peak and time mean divided by the DC intensity. The last row alone has reverse current at −25% of the mean.

| Period, duty, strength | Original peak / mean | Independent peak / mean | Study periodic peak / mean |
|:--|--:|--:|--:|
| 0.1 s, 50%, bulk | 1.051 / 0.984 | 1.052 / 0.984 | 1.052 / 0.984 |
| 3 s, 50%, bulk | 1.128 / 0.787 | 1.128 / 0.781 | 1.128 / 0.779 |
| 100 s, 20%, bulk | 1.309 / 0.305 | 1.309 / 0.303 | 1.309 / 0.304 |
| 3 s, 50%, tenfold | 1.450 / 0.991 | 1.457 / 0.991 | 1.461 / 0.991 |
| 100 s, 50%, tenfold | 2.105 / 0.955 | 2.105 / 0.954 | 2.105 / 0.954 |

The original loop compares successive peak and mean values and returns even at its cycle cap. The direct cycle solve found pressures down to −34.5 MPa in the reverse case. The model allows lithium to sustain tension without cavitation. Each original peak already exceeds the assumed toughness. Continuing through fracture describes a hypothetical unchanged slit.

### A pulse that beats DC in the model

For bulk lithium in LPSCl with the same slit, temperature and pressure, use a 0.1 s period and 0.75 mA/cm² mean. At 5 MPa and 25 °C, the model gives a steady stripping limit of 0.765 mA/cm². Even the 0.75 mean leaves little margin. The forward pulses exceed that stripping estimate at the opposite electrode. No transient void model or measurement establishes safe cycling.

| Forward mA/cm² | Forward ms | Remaining current mA/cm² | Independent peak/DC | Study periodic peak/DC |
|--:|--:|--:|--:|--:|
| 10.875 | 10 | −0.375 | 0.98300 | 0.98465 |
| 7.500 | 10 | 0 | 0.99796 | 0.99874 |
| 6.750 | 20 | −0.750 | 0.99278 | 0.99438 |

For the first waveform, `0.1 × 10.875 - 0.9 × 0.375 = 0.75`. The study ratios progress from 0.98580 to 0.98501 to 0.98465 on three grids. The finest calculation uses 24 steps per phase, with relative gap mismatch below 2 × 10⁻¹¹. DC K is 0.19339 MPa√m. The independent 8 and 14 cell results are 0.97917 and 0.98300.

The first result is the clearest counterexample. The rest-only improvement is small relative to discretisation effects. Equal applied charge need not produce equal mean wall flux or simultaneous gradient maxima. The sharp scalar peak theorem in Lean survives. A larger usable cell current does not follow from this peak comparison.

## Electrochemistry and void formation

The material inputs in [README](README.md) define scenarios. The calculations use plane strain `E'=E/(1-ν²)`, giving 160.875 and 24.689 GPa. Lithium molar volume is 13 cm³/mol, F is 96485.33212 C/mol and R is 8.314462618 J/(mol K). Each 1 mA/cm² equals 10 A/m². The ratio V/F converts areal current to deposition speed and pressure to voltage.

One Ω cm² equals 10⁻⁴ Ω m². Symmetric Butler-Volmer kinetics give `i₀=RT/(F ASR)` and `η=2RT/F asinh(j/(2i₀))`. At 25 °C exchange currents are 128.46 and 51.39 A/m² for the bare interfaces, then 256.93 for the replacement contact. Conductivity and inverse resistance share an assumed activation energy of 33.8 kJ/mol.

The soft layer adds 5 × 10⁻⁴ Ω m² on both flat and crack surfaces at 25 °C. The flat film adds `jR` to the load line. Wall resistance changes actual influx. The layer has no elastic constitutive law. Its stripping advantage comes from replacing 1 µm voids by 0.3 µm voids. A 1 Ω cm² contact replaces the kinetic resistance on both surfaces.

At 20 °C, bare, soft and replacement-contact estimates are respectively 2.46, 1.20 and 3.14 mA/cm² for LLZO and 0.42, 0.24 and 1.30 for LPSCl. All 54 joint rows, their fixed-pressure variants and the 108 depth estimates agree to within 0.0027% relative error. The search stops at 20 MPa.

Etching adds 300 nm per wall. A liner removes a fraction 1/9.6 of the half-gap and adds 50 Ω cm² on the wall alone. Neither parameter enters the load line. At the bare LLZO crossing of 10.37 MPa and 20 °C, etching changes the bulk coupled result from 3.77 to no crossing by 100, and the tenfold-strength result from 2.51 to 2.59 mA/cm².

For LLZO at 25 °C and 15 MPa, the graded estimate of 6.27 becomes 2.70 at 30 µm, 3.69 with quarter toughness and 2.28 at fivefold interface resistance. Bare estimates are 2.96, 1.83, 0.40 and 1.06. The independent calculation checked all 24 sensitivity values, including balancing tension below the skin.

The creep law uses [LePage et al.](https://doi.org/10.1149/2.0221902jes) with exponent 6.6, 37 kJ/mol and inverse-root prefactor 3 × 10⁵ Pa s^(1/6.6). Applying foil data in a narrow slit is an extrapolation. Multiplying flow stress by ten divides the rate coefficient by 10^6.6. The shear conversion and integration from the wall give the stated channel factor.

[Messer and Noack](https://doi.org/10.1007/BF00883553) give a second contribution to self-diffusion. The study keeps `3.8 × 10⁻⁶ exp(-50208/RT)` m²/s. The full expression multiplies it by `1+250 exp(-16736/RT)`. With the rest fixed, including this term raises the two 25 °C stripping predictions to 0.391 and 1.879 mA/cm². A consistent refit would also change plating.

### Boundary conditions and physical limits

The assumed lithium layer is 30 µm thick. The sink strength uses shear modulus 3.4 GPa, Burgers vector 0.304 nm, Taylor factor 3.06, coefficient 0.3 and initial line density 10¹⁰ m⁻². The capillary term uses surface energy 0.5 J/m². The closure term uses void fraction 0.001. These choices were not fitted independently to the tested interfaces.

For normalised vacancy excess u and void radius r, the model is

```text
k² = 10¹⁰ + [s/(0.3 × 3.06 × G × b)]²
P = s + 2γ/r
v = 0.001 r A(T) [1.5 P/6.6]^6.6
u'' = k² u,     -D u'(0) = Vj/F - v,     u'(L) = 0
u(0) = exp(PV/RT)-1 at threshold
j = (F/V) [D k tanh(kL) u(0) + v]
```

Both terms inside the brackets have units of m/s. The back is reflecting. The analytic profile is proportional to `cosh(k(L-x))`. The study truncates sufficiently deep layers at 12 decay lengths and uses a decaying condition. The independent check kept the reflecting end and extrapolated 4096 and 8192 interval results. The relative flux discrepancy was below 1.7 × 10⁻⁸.

| Pressure at 25 °C | Calculated mA/cm² | Closure contribution | Measured | Excess |
|--:|--:|--:|--:|--:|
| 3 MPa | 0.30284 | 0.00037 | 0.2 | 51.4% |
| 7 MPa | 1.46163 | 0.03573 | 1.0 | 46.2% |

[Kasemchainan et al.](https://pubmed.ncbi.nlm.nih.gov/31358941/) attribute the pressure dependence to creep. Here the diffusion and sink term supplies over 97% at both pressures. The sink density itself depends on pressure. Two points cannot identify these mechanisms. Equal scaled flux at an ideal boundary omits evolving contact area, vacancy thermodynamics and stripping capacity.

At 5 MPa the calculated stripping limit rises from 0.551 at 20 °C to 5.726 mA/cm² at 60 °C. The smaller assumed void radius gives 0.776 and 8.029. These predictions need independent measurements before use as design limits.

## Formal audit

The local Lean 4.34.1 and Mathlib build compiled [CurrentLimit.lean](CurrentLimit.lean) offline. The [fresh kernel replay](lean_replay.txt) returned zero. Every printed dependency list contains only propext, Classical.choice and Quot.sound. There are no unfinished proofs. The earlier 4.36.0 label described a different build.

| Declaration | Scope and edge cases |
|:--|:--|
| `wall_term_nonpos` | Valid for monotone J, J(0)=0 and nonnegative comparison drive. Constant J=0 is allowed. Strictness and boundary traces enter the continuum argument separately. |
| `pulse_peak` | Powers p>0, nonnegative gradients and unit total weight exclude an empty sum. Negative G makes the conclusion trivial. A zero-duration witness is allowed by the statement. |
| `pulse_mean` | Requires G≥0 and p≥1. Equality includes p=1. Reverse gradients fall outside this power mean. |
| `taking_turns` | Correct arithmetic for two equal phases. It supplies no field equation producing alternating hot spots. |
| `skin_lower_bound` | Finite weak duality conditional on both feasibility inequalities. Empty grids are allowed. There is no existence, uniqueness or continuum optimality conclusion. |
| `plate_balance` | Correct equivalence for H>2d. It assumes uniform interior tension. It imposes no sign on S and proves no moment balance. |
| `positive_weight_peak` | New. Positive total weight forces a witness with positive weight, even for signed samples. |
| `plate_peak_tension` | New. A balanced interior of nonnegative cell widths must reach the mean tension in a positive-width cell. Uniform tension attains the bound. |
| `signed_storage_peak` | New. Strictly increasing scalar flow and zero mean storage rate imply a positive-duration phase at or above DC. Constant phases attain equality. No spatial synchrony follows. |

The [proof notes](THEOREM_AND_LEAN_BLUEPRINT.md) give the comparison, the weaker cumulative condition for the upper estimate and the limits of the stack-pressure argument. The kernel has not checked the partial differential equations, material assumptions, numerical tables or continuum counterexample.

## Prior work and novelty

**N0 means established work.** [Porz, Chiang and colleagues](https://doi.org/10.1002/aenm.201701003) connect metal deposition in flaws to cracking. [Kazyak et al.](https://doi.org/10.1016/j.matt.2020.02.008) observed varied penetration morphologies. [Fincher et al.](https://doi.org/10.1016/j.joule.2022.10.011) demonstrated steering by applied stress.

[Krauskopf, Janek and colleagues](https://doi.org/10.1002/aenm.201902568) studied pressure, temperature and transport at lithium interfaces. [Lowack and Michaelis](https://doi.org/10.1149/1945-7111/aeba25) derive the inverse depth power 3/2. A [critical overpotential based on flaw size and toughness](https://www.osti.gov/servlets/purl/1776603) also predates this comparison.

Fett and Munz supply established fracture weights. Graded compression, equilibrium, Jensen's inequality and linear programming duality are established techniques. [Reisecker et al.](https://pubmed.ncbi.nlm.nih.gov/37105952/) report MHz pulses up to 6.5 mA/cm². Those periods lie outside this calculation.

The 0.23 MPa√m value comes from [McGrogan et al. on sulfide glass](https://bpb-us-w2.wpmucdn.com/sites.coecis.cornell.edu/dist/5/649/files/McGrogan-Swamy-et-al.-2017-Paper.pdf). It is a proxy for LPSCl. The earlier 0.76 alternative lacked a traceable measurement for this specimen.

[Fincher et al. on electrochemical corrosion](https://doi.org/10.1038/s41586-026-10279-z) and the [MIT account of the 25% observation](https://news.mit.edu/2026/why-solid-state-batteries-keep-short-circuiting-0325) motivate a stress sensitivity test. They do not establish a universal fourfold reduction in toughness.

**N1 means a candidate contribution of this calculation.** The conditional two-field comparison, joint sizing at selected depths, widening construction and periodic pulse comparison combine these methods for a particular model. The literature check does not establish priority. The results support neither a material-independent current limit nor a charging recommendation.
