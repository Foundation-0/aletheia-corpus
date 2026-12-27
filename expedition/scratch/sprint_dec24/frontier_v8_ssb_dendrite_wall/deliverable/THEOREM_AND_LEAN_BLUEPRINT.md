# Limits on plating current in a cracked solid electrolyte

A comparison argument bounds the pressure of lithium inside some open cracks. Integrating that pressure against a positive weight gives a bound on the force driving fracture. The argument does not cover every width profile. The [audit](AUDIT_FINDINGS.md) gives a counterexample and tests the numerical assumptions.

## Model and signs

The electrolyte occupies a half-plane. A straight lithium-filled slit of half-width `w(x)` runs from the surface to depth `a`. Let `s` be the stack pressure, `V` the molar volume and `F` Faraday's constant. Use SI units, positive deposition and positive flux `q` towards the mouth. The derivative normal to a face points into the electrolyte.

```text
Δφ = 0,                  κ φ_x → j in the far field
κ φ_x = Je(φ - Vs/F)     on the flat surface
κ φ_n = J(φ - Vp/F)      on one crack face
q' = -(V/F) J(φ - Vp/F)  in steady state, q(a) = 0, p(0) = s
Q(x,g) = B |g|^(n-1) g w^(n+2)/(n+2) + (D V/RT) g w
q = Q(x,p'),             B = 3^((n+1)/2) A
K = √a ∫₀¹ h(z) [p(az) - c(az)] dz
```

Here `c` is compressive residual stress. Contact reactions would add another opening traction. The proofs assume none. The surface and wall laws increase strictly and vanish at zero. Write `η = Je⁻¹`, including any surface film. For `j ≥ 0` the uncracked potential is `ψ(x) = Vs/F + η(j) + jx/κ`.

The half-plane weight is positive. Its moments against 1 and z are 1.987846 and 1.210343. It dips slightly near the mouth. Any argument using monotonicity needs a separate hypothesis or a replacement.

## Theorem 1. Conditional pressure comparison

Freeze the width of the candidate solution. Assume positive width in the open interval, strictly increasing flow in the gradient, and sufficient regularity for the tests below. Assume the excess fields decay so the boundary terms at infinity vanish. Let the pressure in voltage units under the uncracked field solve

```text
-(F/V) [Q(x,(F/V)m')]′ = J(ψ-m),    m(0)=Vs/F,    Q at a = 0.
```

If `m ≤ ψ`, then `Vp/F ≤ m` and `φ ≤ ψ`. These are statements about existing solutions. The nonlinear elastic problem may have multiple branches.

**Proof.** Set `u = φ-ψ`, `v = Vp/F-m` and `d = ψ-m`. Test the charge and lithium differences with the positive parts of u and v. The sum of the two weak equations is

```text
κ ∫ |∇u⁺|² + ∫surface [Je(φ-Vs/F)-Je(ψ-Vs/F)] u⁺
 + (F/V) ∫crack [Q(x,p')-Q(x,(F/V)m')] (v⁺)'
 = ∫crack [J(d+u-v)(v⁺-u⁺) - J(d)v⁺].
```

The left terms are nonnegative. At `v ≤ 0` the right integrand is nonpositive because a positive u gives nonnegative current. At `0 < v ≤ u` both terms are nonpositive. For `v > max(0,u)`, the first current is at most `J(d)` and its multiplier is in `[0,v]`. This proves the sign in all cases.

Thus the positive parts have zero gradients. The surface term and the mouth value fix their constants at zero.

**Sufficient condition.** Let `Q₀(x) = Q(x,jF/(Vκ))` be nonincreasing. This follows for nonincreasing width with constant coefficients. Test the comparison equation with `b=(m-ψ)⁺`. The source term is nonpositive. The flow term dominates `(F/V) ∫ Q₀ b'`. This integral is nonnegative since `b(0)=0`, `Q₀(a)≥0` and `dQ₀≤0`. Strict monotonicity gives `b=0`.

## Theorem 2. Load line bound

Suppose Theorem 1 applies at the current in question, the skin stays fixed and `K(0)<K_Ic` for the static open state. For a continuous increasing unbounded surface law with continuous unbounded inverse, the following equality has a unique positive root.

```text
√a { m₀ [s + (F/V) η(j)] + m₁ (F/V) j a/κ } - K_skin(a) = K_Ic
```

At any smaller current satisfying the hypotheses, positivity of h bounds K by the left side, which increases strictly. In the zero-stack, zero-skin, purely ohmic limit the root is `Vκ K_Ic/(m₁ F a^(3/2))`. A no-flow limit would require control of a mouth boundary layer. No convergence theorem for that limit is supplied.

A blocked entrance and a freely flowing pocket can raise pressure above the line near the shallow end of the pocket. Even an integrated bound can fail for general widths. The audit constructs a positive flow and recovers its width by inversion of Q.

## Theorem 3. Bounds using creep

**Lower estimate.** Assume no skin, no films, `w ≥ w₀ > 0`, and the comparison bound. Also assume `p ≥ s`. This follows by the lower comparison with constant potential and pressure at the mouth value when the far field lies above it. The wall influx cannot exceed `J_tip = J(η(j) + ja/κ)`.

Integrating from the tip bounds q by `(V/F) J_tip (a-x)`. For positive gradients, discard the positive diffusion flux and use the minimum width. Negative gradients already satisfy the resulting upper bound. Integrating the gradient from the mouth and weighting the pressure gives the sufficient condition

```text
J_tip < (F/V) B w₀^(n+2)/((n+2)a) [(K_Ic - m₀√a s)/(c_n a^(3/2))]^n
c_n = ∫₀¹ h(z) n/(n+1) [1-(1-z)^((n+1)/n)] dz
```

The toughness margin must be positive. For `n=6.6`, `c_n=1.104788`. At zero stack the right side scales as `A w₀^8.6 K_Ic^6.6 a^(-10.9)`. Turning this into an applied current requires inverting the wall law. A separate film-dominated approximation maximises `t(w₀-t)^(n+2)` at `t=w₀/(n+3)`.

**Upper estimate.** Assume a spatially uniform wall potential, matched bare kinetics, no skin, no contact and an upper width envelope. Assume pressure stays between stack and the uniform ceiling. Nonnegative influx gives nondecreasing pressure. Use the additional cumulative weight condition

```text
∫₀ᶻ h(t) dt ≤ m₀ z     for every z in [0,1].
```

Integration by parts against `dp` gives `∫ h p ≥ m₀ ∫ p`. Thus if the crack survives, mean pressure is below `P = K_Ic/(m₀√a)`. The cumulative condition is weaker than monotonicity of h. The numerical edge profile supports it. A continuum proof for the exact weight remains open here.

Convexity of the positive branch of the hyperbolic sine bounds mean influx below by J at the drive corresponding to P when that drive is positive. Call this lower bound `Mj`. Since influx is at most j, flux at depth z is at least `(V/F) ja (M-z)⁺`.

Inverting Q at the largest permitted width gives a lower gradient. Integrating it with factor `a(1-z)` and adding s gives a lower mean pressure. If this exceeds P, survival is impossible under the assumptions. The numerical width envelope and the use of a large finite conductivity in the examples remain approximations.

## Theorem 4. What pulsing can change

For a rigid slit assume the local flux at each depth is a fixed nonnegative factor times the same nonnegative waveform. Let Q be strictly increasing and convex on nonnegative gradients with `Q(0)=0`. The mean of `Q(g)` equals `Q(G)` at the steady gradient G. Jensen gives `mean g ≤ G`. The waveform maximum gives `max g ≥ G` simultaneously at all depths.

Integrating in space with positive weights preserves the order for K with fixed stack and skin. For creep alone the ratio `(j_peak/j_mean)^(1/n)` applies to the increment above the static contribution. If extrema are unattained, use essential suprema.

For one scalar mode the peak claim survives signed current and periodic storage. If `j=Q(g)+rate`, the mean storage rate is zero and Q increases strictly, then some positive-duration phase reaches G. Constant input attains equality.

Different depths can peak at different times. Two square-law sites alternating between 0 and √2 each average one unit of flux. Their gradient sum is always √2, below the steady sum of 2. The elastic crack redistributes current and stores lithium. Its peak needs a separate calculation.

## Theorem 5. Minimum integrated compression

At target current define `D(a)` as the unshielded load line intensity minus toughness. For nonnegative compression c supported in a skin of depth d, require `∫ H(x,a)c(x) dx ≥ D(a)` for every protected depth. Here H denotes the dimensional weight, zero beyond the crack tip.

Every nonnegative measure μ on depths with `∫ H(x,a) dμ(a) ≤ 1` at every x gives

```text
∫ D dμ ≤ ∫∫ H c dx dμ ≤ ∫ c dx = S.
```

Equality requires tight shielding where μ places mass and a tight dual constraint where c is positive. A positive solution of the transposed finite system certifies the selected basis and constraints only. Between knots, the interpolated skin can supply too little shielding.

For two symmetric skins on a plate of thickness H greater than 2d, force balance gives interior mean tension `2S/(H-2d)`. The maximum is at least that large, with equality for uniform interior tension. Symmetry also cancels the bending moment.

## Theorem 6. Stack pressure

For positive plating roots at finitely many depths the minimum decreases strictly with stack pressure. The stripping law increases strictly at nonnegative pressure. If they cross inside the search interval, the smaller current is largest there. Otherwise use the limiting endpoint. A plating root clipped to zero loses strictness. The bare LLZO crossing at 20 °C is 10.37 MPa and 2.46 mA/cm².

## Lean coverage

The [replay](lean_replay.txt) checks nine finite statements. The audit lists the hypotheses of each. The sign lemma for the wall leaves the energy identity and the passage to the continuum as paper arguments. Neither the numerical root search nor the fracture kernel is formalised.

| Result | Lean declarations |
|:--|:--|
| Comparison integrand | `wall_term_nonpos` |
| Finite pulse phases | `pulse_peak`, `pulse_mean`, `taking_turns` |
| Positive sample and signed storage | `positive_weight_peak`, `signed_storage_peak` |
| Finite weak duality | `skin_lower_bound` |
| Balanced plate and peak tension | `plate_balance`, `plate_peak_tension` |
