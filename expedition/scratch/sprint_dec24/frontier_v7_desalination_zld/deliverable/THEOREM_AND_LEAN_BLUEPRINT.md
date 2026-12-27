# Second-law and transport bounds

`DesalinationSecondLaw.lean` proves the rational statements below using Lean's core library. Products clear positive denominators. A specified root must satisfy the stated polynomial and sign conditions. The real integrals, exponentials, constitutive assumptions and computed profiles lie outside those proofs.

## 1. Work and entropy

At ambient temperature `T₀` let `J` denote water volume flux and `Js` molar salt flux. Write `q = Js/J`, `P` for the pressure difference and `V` for the partial molar volume of salt. The five positions `f,w,i,x,s` are the feed, feed wall, inner support face, outer support face and bulk sweep. Their osmotic pressures are `π` and their salt chemical potentials are `μ`.

Set `L(a,b) = J(πa - πb) - Js(μa - μb)`. With water resistance `r = 1/Aw` and `P - πw + πi = rJ`, the identity in `layers` is

    (J + V Js)P - L(f,s)
      = r J² + Js (V P + μw - μi) + L(w,f) + L(x,i) + L(s,x).

These terms account for water transport, salt diffusion, the feed film, internal concentration polarization (ICP) and the sweep film. For a zero-volume solute in an ideal solution, the film equation gives a nonnegative local density `2RT J²(c-q)²/(cD)`. For Pitzer solutions the audit evaluates each flux-force product numerically.

With `E = exp(J/k)` and `D' = exp(-J/k-JS/D)`, the wall concentrations are `q+(cf-q)E` and `q+(cs-q)D'`. The theorem `salt_transport` reduces the salt law to `q[J+B(E-D')] = B(cf E-cs D')`. In ordinary RO the product concentration is `q/(1+Vq)`. A litre of water and the solution containing it occupy different volumes.

Let `H` be work added to the fluid, `X` work released on let-down, `p` pump efficiency and `e` recovered fraction. For `pW=H-eX` and `H-X=G+L`, theorems `ledger` and `second_law` give

    W - G = (1-p)W + (1-e)X + L ≥ 0

when `p,e ≤ 1` and `W,X,L ≥ 0`. Here `L` includes channel friction, layer losses and mixing. Mechanical vapour recompression (MVR) has a separate model for compressor loss, finite heat transfer and the difference between evaporation work and ambient Gibbs gain. Converting this work loss to entropy assumes rejection to the ambient reservoir.

## 2. Pressure and area

Use `A` for active area-time, `X` now for integrated water volume and `P` for a cap on pressure including the factor `1+Vq`. Assume nonnegative flux and a uniform lower bound `σ ≥ R J² + β` with `R>0, β≥0`. For Gibbs gain `G₀` set `G=G₀+βA`. Cauchy-Schwarz gives `A∫J² ≥ X²`. Thus the transmembrane work must obey

    G + R X²/A ≤ W ≤ P X.

`lift_feasible` completes the square to give `Φ=4RG/(P²A) ≤ 1`. For `s ≥ 0` with `s²=1-Φ`, `work_floor` proves `2G ≤ W(1+s)`. The proof uses `R W² ≤ P²A(W-G)` to obtain `(2G-W)² ≤ s²W²`. With positive work the efficiency `G₀/W` cannot exceed `(1+s)/2`.

`at_floor` gives equality for `W=PX` on the smaller root `2RX=PA(1-s)`. Uniformity alone does not suffice. Take `A=R=P=1`, `G=3/16`, `X=W=3/4`. The same duty has a lower root with work `1/4`. At `Φ=1` and `β=0` exactly half of the transmembrane work is lost.

For an ideal porous support with `0 ≤ q ≤ ci`, take `πx` at the support entrance. The profile satisfies `c(u) ≥ cx exp(-Ju)` and `1-q/c(u) ≥ 1-q/ci` on `0 ≤ u ≤ K=S/D`. Integrating the ideal density gives

    σsupport ≥ J² K πx (1-q/ci)² θ(JK),    θ(z)=(1-exp(-z))/z, θ(0)=1.

Replacing `J` in `θ` by a flux ceiling weakens the bound. The factors depend on the design and `Kθ(JK)` is nonlinear. This argument does not establish a generally affine area floor in `S`. Node minima in `floor_audit` are numerical samples. A continuum proof would need bounds between nodes as well.

### Uniform stages

For `N` equal stages sharing area `A` and passing the same volume `Q`, multiply lift by `A` to get `NPA-N²RQ`. By `stage_iff` an additional stage increases lift exactly when `(2N+1)RQ < PA`. The real optimum is `PA/(2RQ)`. At fixed total lift, floating pressures add `(2N+1)RQ/A` work per unit volume for each extra stage. Different areas, flows and recycle schedules require their own calculation.

### Competition with thermal concentration

The first-order MVR work estimate is `(π+Π)/ηc` with `Π=ρh ΔT/Tₑ`. Compare membrane work `(1+λ)π/(ηp ε)` for positive efficiencies. By `mvr_threshold` the membrane costs more exactly when

    ε < e = (1+λ) ηc π / [ηp(π+Π)].

When `e ≥ 1/2`, `inversion` proves `(1+s)/2 < e` iff `Φ > 4e(1-e)`. Below one half this upper bound alone cannot force a loss. It cannot guarantee success either.

For the zero-leak ideal screen, set `πf=π`, `πs=πf-eP` at break-even. Write `F=exp(-J/k)`, `D'=exp(-JS/D)`, `C=J/Aw+πf(1/F-1)`. The combined loss of the sweep film and support is `πs(1-FD')`. The earlier additive treatment overstated the loss by `πs(1-F)(1-D')`. Theorems `icp_threshold` and `icp_crossing` reduce the pressure test to

    D' < d*,    d* = [C+πs-(1-e)P]/(πs F).

For `0<d*<1` this means `S > -(D/J) ln d*`. For `d*≤0` there is no finite crossing. For `d*≥1` the budget is exhausted at zero support or earlier. The screen uses a Pitzer feed pressure and ideal proportionality inside the films. A fixed flux and local lift do not determine plant energy.

## 3. What the salt and support estimate proves

`salt_support_floor` proves `RJ²+b ≥ 2tJ` from `R>0` and `t²=Rb`. With `b=B/(Aw π)`, `κ=Aw Kπ`, `j=J/(Aw P)>0`, `linearized` gives

    (1+κ+b)j + b/j - 2b ≥ 2[√(b(1+κ+b))-b].

This is an inequality for the linearized expression. The proposed pointwise lower bound on the full loss fails at finite `JK`. In ideal units set `π(c)=c`, `cf=cs=1`, `Aw=K=1`, `J=0.01`, `B=0.00001`, zero film resistance and zero salt volume. The feed wall and sweep bulk both have osmotic pressure one.

Put `d=1-exp(-J)`, `q=Bd/(J+Bd)`, `ci=1-(1-q)d` and `P=J+1-ci`. These satisfy the water and salt equations. Equal bulk potentials give loss per water volume `P=0.0199500672`. The proposed bound `2J+B(P-J)²/J=0.0200000990` is larger. `refutations` in the audit evaluates both counterexamples.
