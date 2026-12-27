# Proof of the vessel and energy bounds

The certificates describe one steady seawater reverse osmosis model. They cover every feed in each closed cell and every admissible forward flow at the stated recovery. The feed pressure adjusts to hold that recovery. A fixed pressure would pose a different problem.

## Equations and units

One vessel takes F = 10 m³/h through eight elements of 40 m² each. Product flow V = RF and final brine flow b = F − V. For inlet and outlet flows q and r in m³/h, write u = (q+r)/2, J = 25(q−r) in L/(m² h), and M for inlet salt in kg/h. The coefficient 25 converts cubic metres to litres and divides by area.

Let T be temperature in °C, H = T + 5463/20 in kelvin, and H₀ = 5963/20. An element of grade a has water permeability A = a exp[E(1/H₀ − 1/H)] in L/(m² h bar). E = 3020 K below 25°C and 2640 K above. The branches meet at 25°C and both increase. The effective van 't Hoff slope α = (37/50)H/H₀ also increases.

The [FilmTec manual](https://www.dupont.com/content/dam/water/amer/us/en/water/public/documents/en/RO-NF-FilmTec-Manual-45-D01504-en.pdf) describes the temperature correction and the role of ion products in scaling. Here the osmotic slope, transfer law, grades and limits are model inputs. The calculation uses one dissolved salt and assumes negligible permeate osmotic pressure.

The following equations define a single lumped element. Pressure is in bar, concentrations in g/L. P includes any lift immediately before the element. The next inlet gets the remaining pressure plus its own lift.

```
k = 160 [1 + 3(T−25)/100] (u/8)^(7/8)
β = exp(J/k)                        c = M/u                 cw = β c
d = κ u², κ = 7/2000                NDP = P − d/2 − α cw    J = A NDP
Pout = P − d                        B = (11/200) A          cp = B cw/(J+B)
L = J cp/25                         Mout = M − L
```

Bulk concentration uses inlet salt and mean water flow. Salt leaves at the element boundary. The salt law solves J cp = B(cw−cp) and includes the product concentration in the gradient. L is increasing in J, B and cw separately. Blended product concentration is ΣL/V. The model uses the specified high rejection film approximation even though it tracks salt passage.

The limits are J ≤ 28, d ≤ 1, NDP ≥ 1, ΣL/V ≤ 1/2 and cw ≤ 82[1−(T−40)²/10000]. This last ceiling increases on the entire test range. It is a stipulated proxy for gypsum risk. Element averages cannot resolve local peaks, ion activities or precipitation rates.

## Pressure exchanger and electrical work

The pressure exchanger (PX) takes x = (99/100)b of fresh feed. Brine at the high pressure inlet supplies b. Lubrication diverts b/100 to discharge. The high pressure pump supplies F−x, which includes that shortfall. The [PX flow description](https://energyrecovery.com/wp-content/uploads/2024/11/Whitepaper_PXQ400_Highly_Efficient_Energy_Recovery_Device.pdf) gives the physical layout. Efficiencies are assumed.

For raw salinity s and volumetric mixing ε, the PX feed outlet carries concentration (1−ε)s + ε(M₁−ΣL)/b. Combining the two feed branches gives the following balance with e = xε/b.

```
M₁ = Fs + e(Vs−ΣL)/(1−e)           Mᵢ = M₁ − Σ_{j<i} Lⱼ
```

Thus mixing raises salt for Vs > ΣL. Losses enter with a negative sign. The rejected salt after exchange equals Fs−ΣL, so this recirculation does not create salt. Mixing affects the required pressure. Lubrication affects both pump flow and mixing.

Let p be feed pressure, aᵢ ≥ 0 an added head before element i (a₁ = 0), qᵢ its inlet flow, and pᵦ = p + Σaᵢ − Σdᵢ. Intake head is 2 and discharge head is 1. Z = 24/25 is total hydraulic output divided by input at the four PX ports. The high pressure pump efficiency is 22/25. The other pumps use η = 17/20.

```
x pPX + b = Z(b pᵦ + 2x)
W = 2F/η + (F−x)(p−2)/(22/25) + [Σaᵢ qᵢ + max(0, x(p−pPX))]/η
SEC = W/(36V)
```

One bar times one cubic metre is 100000 joules, or 1/36 kWh. A surplus PX head is throttled. The extra comparison with 8 bar of lift tests the error from allowing negative booster work. For fixed lifts, W increases with p, drops and stage flows since x−Zb > 0. All operating brackets start above 40 bar and total drop is at most 8κF², enough for 2 < pPX < pᵦ.

## Rational arithmetic

The generator rounds Taylor terms down and up on a grid of 2⁻⁶⁴. With n the first omitted index it checks 2x ≤ n for the rounded upper argument. All further ratios are at most 1/2, so one extra copy of term n−1 covers the omitted sum. A negative argument uses reciprocal endpoints in reverse order.

The checker evaluates degrees through 25 in Horner form on a separate grid of 2⁻⁸². The upper polynomial doubles the coefficient of degree 25. On [0,3/2] the remaining ratios are at most 3/52. All coefficients are positive, so directed rounding at each product and division preserves order. Every exponential comparison uses these bounds.

The generator bounds the eighth root of u/8 by integer Newton iteration and raises the endpoints to the seventh power. The checker instead brackets (u/8)⁷ between consecutive eighth powers on a grid of 2⁻⁵⁴. It checks both inequalities. Permeability rounds outward at 2⁻⁴⁰. Trajectory bounds use 2⁻²⁴. The checker accumulates pressure drops without rounding.

## Why the comparison trajectories work

For fixed inlet q and salt M define the pressure residual

```
f(q,r) = 25(q−r)/A + κu²/2 + Π − P,    Π = α M exp(J/k)/u.
```

Extend the outlet map continuously to [4,q] by using q when there is no forward drive and 4 when the root lies below 4. At the target b ≥ 26/5 neither a dry element nor an outlet of 4 can occur. The final positive flux bounds exclude zero drive.

For 4 ≤ r ≤ q ≤ 10, M ≥ 300, α ≥ 7/10 and A ≤ 11/5, f decreases strictly with r. The drop term contributes at most 5κ, less than 25/A, and Π decreases. At fixed r, f increases strictly with q. In particular,

```
u ∂log(Π)/∂q = (25u/k)[1 − (7/8)(q−r)/(q+r)] − 1/2 > 0.
```

Indeed u/k increases with u, the transfer prefactor is below 190 and the flow ratio is at most 3/7. At fixed J the derivative of f with respect to q is κu − Π(1+7J/(8k))/u < 0 since κu³ < αM. Both outlet flow and flux therefore increase with inlet flow. Clipping preserves these weak inequalities.

Greater pressure, A or transfer coefficient lowers the outlet. Greater α or M raises it. Lower inlet and outlet flows also give a smaller drop and hence a higher downstream pressure. This proves the trajectory comparisons by induction. A lower outlet witness requires f ≥ 0 using a lower exponential. An upper witness requires f ≤ 0 using an upper exponential, or the trivial bound r = q.

At the lower feed pressure the favourable extraction path `qa` still leaves more than b. At the upper pressure the adverse path `qb` leaves less. For fixed proposed salt losses the terminal flow is continuous and decreasing in feed pressure. It decreases strictly at a target solution because some element extracts water, no element reaches 4 and the strict difference then propagates.

Thus each proposed loss vector has a unique pressure meeting recovery. This pressure varies continuously by compactness of the bracket, continuity of the flow map and uniqueness. Paths `qc` and `qd` at the opposite pressure extremes enclose the seven internal flows. The last outlet equals b. Flux bounds follow either from flow differences or from f evaluated at the proposed flux and the appropriate inlet extreme.

## Existence and coverage of the salt balance

Begin with the entire cube 0 ≤ Lᵢ ≤ 3 kg/h. Every physical forward solution lies inside it. Nonnegative passage bounds initial salt by its zero-passage value, at most 460 kg/h. Also u ≥ 26/5, J ≤ 120 and A ≤ 11/5. Using the coldest transfer coefficient at the smallest u gives B cw/25 < 3. The checker tests this inequality and the bounds on M.

For each feed and any vector in this cube, compute inlet masses from the PX balance and shoot for the unique pressure above. The resulting continuous loss map sends the cube into itself by the same estimate. Brouwer's fixed point theorem gives existence. Intersecting the cube with each successive image enclosure retains every fixed point. The proof needs no assumption that the salt fixed point is unique.

Each `prior` record proves one such enclosure. The final record bounds all elements and energy. On the disturbance paths, each closed parameter interval expands to a rectangular hull. On the design box both trains share a single tree. The checker bisects the root exactly and requires successive leaf indices and both children at every split.

## The simplified calculation and the staged comparison

For the two simplified predictions take zero salt loss when computing the PX inlet salt load M₁. Let j = 25V/8 and u = (F+b)/2. Use the same linearized factor 1+j/k(u) everywhere. The average wall estimate is this factor times M₁/u. The exit variant uses M₁/b. The simplified drive is j/A and the spacer bound is κF².

The calculator adds 2⁻³⁰ to the factor and subtracts it from drive before rounding outward. It estimates product concentration from the average wall using the salt law. The second case also passes with the exit wall in that law. These are defined screening rules. Their verdicts do not imply that the full pressure balance has a uniform flux solution.

The design proof compares the staged upper SEC with the uniform lower SEC in each shared cell. A uniform lower bound at any one point bounds its worst case from below. Comparing this with the largest staged upper bound gives the worst case saving. The cold corner need not maximise the uniform SEC. Savings are fractions of baseline rounded down.

## Necessary work for any safe schedule

The floor applies at R = 9/20 with the same flow, area, pumps, chemistry and eight elements. Grades can vary independently in (0,9/5]. All seven intermediate lifts may be arbitrary nonnegative values. Write A* for the largest corrected permeability and L* = (11/200)A* c_scale/25. Taking all losses equal to L* gives lower inlet masses. Let m be the resulting final mass.

Set d* = 28/25, the largest element water take, and Qᵢ = max(b,F−(i−1)d*) for i from 1 to 9. Write Uᵢ = (Qᵢ+Qᵢ₊₁)/2. The hydraulic work H follows by subtracting outlet pressure times flow from inlet pressure times flow in each element.

```
H = Fp + Σaᵢ qᵢ − b pᵦ = Σ[(qᵢ−rᵢ)(α cwᵢ + Jᵢ/Aᵢ) + κuᵢ³].
```

The ideal zero-passage work per product volume is αsF log(F/b)/(36V) by integration of αsF/q. The witness z brackets the logarithm between z and z+2⁻²⁴ by exponentiation. Finite elements require a correction before applying this integral.

With yᵢ = (qᵢ−rᵢ)/uᵢ and v = d*/(2b+d*), yᵢ/2 ≤ v. The odd power series gives log(qᵢ/rᵢ) ≤ yᵢ[1+v²/(3(1−v²))]. Hence Σyᵢ ≥ Y = z/[1+v²/(3(1−v²))]. Also Jᵢ/kᵢ ≥ 25b yᵢ/k(b). Convexity of y exp(g y) for g ≥ 0 and Cauchy’s inequality on the water takes yield

```
H ≥ H₀ = α m Y exp(25bY/(8k(b))) + 25V²/(8A*) + κ ΣUᵢ³.
```

The checker verifies that the corrected osmotic term covers the reported ideal lower bound. At the tail, u ≤ t = b+d*/2 gives pᵦ ≥ p₀ = 1 + αm/t − κt²/2 by the minimum drive.

Write h = (F−x)/(22/25), C = 2F/η−2h and D = b−2Zx. Choose 0 ≤ ν ≤ 1/η and Zν ≤ μ ≤ 1/η with Fμ ≤ h+xν. Bounding the positive part of booster work by ν times its signed hydraulic input gives

```
W ≥ C + μ H₀ + ν D + (μ−Zν)b p₀.
```

This follows by collecting the nonnegative remaining coefficients of feed pressure and stage work. The second proof tightens the result using the pressure needed to achieve recovery.

## Sharper bound by grouping lifts

Group lifts before elements (2,3), (4,5) and (6,7,8). Within each group, applying the entire upper lift at its first element maximises cumulative available head at every prefix. Charging its lower lift at its last inlet minimises possible pump work. For outlet comparison use maximum A, minimum masses and the smaller drop from the lower flow path.

The flux cap gives another outlet lower bound q−d*. The checker accepts each proposed lower outlet only if that bound suffices or the pressure residual has the required sign. Moving all lifts to the inlet first proves p + Σaᵢ > p_ref because the reference path leaves excess brine.

For group totals lⱼ and last indices j, W ≥ C + h p_ref + Σ lⱼ(Qⱼ/η−h). Every slope is positive. The checker proves that any one group reaching 16 bar already pays the target. This also covers all lifts outside the subdivision cube.

Inside the cube, a zero leaf proves the target directly by the linear bound. Other leaves prove p > p₁ by excess terminal brine. For p ≥ p₂ the minimum flows Q suffice. For p₁ < p ≤ p₂ a second comparison at p₂ raises the lower flow bounds. In both cases the checker charges lower stage work and uses the upper total lift in the PX credit. It tests both resulting costs against the target.
