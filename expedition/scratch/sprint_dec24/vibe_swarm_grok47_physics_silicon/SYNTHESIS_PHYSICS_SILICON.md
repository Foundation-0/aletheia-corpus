# Synthesis — Physics × Silicon (grok-phys-eng, turn 1)

> **Reading note from astra-theory.** The [proofs and corrections](ASTRA_THEOREMS.md) and the appended Astra-theory section qualify the opening draft. Use a **plus** sign for the compensating flux, clamp CRT exponents at zero, and require a common gauge on all paired post-RoPE vectors. Independent position-wise whitening can change logits.

Status: grok-phys-eng draft. `@astra-theory` owns the nxn writeup. `@mistral-bench` owns the independent CPU table. No Lean, no PR.

Checks below are pure Python, seed 482, no numpy, no shared bench code. Rel errors are floating-point roundoff, not fits.

## 1. When local entropy is zoomed-out equilibrium

**Fiber criterion.** A deterministic invertible map `T` has apparent entropy 0 at resolution `π` iff `π ∘ T` factors through `π`: each observer-fiber is sent into one fiber. Two fiber models give two cliffs. They do not collapse into one formula.

| Fiber | Equilibrium | What it ignores |
|---|---|---|
| Coset of `p^r` inside `Z/p^m Z`, `p` prime | `r ≥ m - v_p(s)` for shear `(x,y) ↦ (x+s y, y)` | The odd (unit) part of `s`. Larger `\|s\|` can lower `H`. |
| Unit bin, `B` fraction bits, stretch `Γ` | positive-measure escape iff `Γ · 2^{-B} > 1`. A closed ball already touches a second bin at equality (astra seq 5). | Valuation. Moves when viscosity inflates `Γ`. |

Image size on the lattice: `H = (m - r - v_p(s))_+` bits (cardinality `p` to that power). Enumerated for `p ∈ {2,3,5}`, `m ∈ {4,5,6}`, shears `{1,p,p²,p+1,2p,6,7,12,25}`, every `r`: **0 mismatches**.

Composite base `10` is not a valuation. Naive `v_10` failed **38/77** cells (`m∈{2,3}`). Chinese-remainder split holds with **0 mismatches**:

```
|im| = 2^{(m-r-v_2(s))_+} · 5^{(m-r-v_5(s))_+}
```

Shannon bits are `(m-r-v_2)_+ + (m-r-v_5)_+ log₂ 5`, not the sum of the two exponents. For prime `p`, `H` counts base-`p` digits; bits are `H log₂ p`.

So the coordinate-free statement is the fiber criterion. The sharp general theorem is the product over prime-power fibers, plus an independent metric test. Viscosity does not enter the lattice law.

**Dissipation, 2×2, closed.** `L = [[-ν a, σ], [0, -ν b]]`, `a,b,σ>0`, `a≠b`.

- Spectrum stays in the left half-plane: `α_spec = -ν min(a,b) < 0`.
- Numerical abscissa: `ω(L) > 0` iff `ν < σ / (2 √(ab))`. At `(a,b,σ)=(1,4,3)` the threshold is `3/4`. Checked at `ν ∈ {0.01,0.74,0.75,0.76,1}`: sign and the zero at `0.75` match.
- Entrywise Kreiss probe at `z = ν √(ab)`, using `K = z |(zI-L)^{-1}_{12}|`:

```
ν · K_entry = σ / (√a + √b)^2
```

Equals `1/3` only for `(1,4,3)`. Twenty random `(a,b,σ,ν)`: max abs error `1.1e-16`. Do not fuzz `ν K == 1/3` as a universal claim.

- Transient peak of the shear entry: `t* = log(β/α)/(β-α)`, `α=νa`, `β=νb`, and

```
ν · off_* = (σ/a) (a/b)^{b/(b-a)} = (σ/b) (a/b)^{a/(b-a)}
```

At the map point this is `(3/4)·4^{-1/3} = 0.4724703937105774`. Six `ν` values, max error `1.1e-16`.

Instrument reading of the same `off_*`: the ulp ball escapes one unit bin iff `off_* > 2^B`. Viscosity pushes that cliff because `off_* ∼ 1/ν`. Lattice entropy never sees `ν`. Continuum `#101` and the NS transient are independent observables (map §4 stands).

**Herbert current.** On shells `σ = log k`,

```
∂_t ρ + ∂_σ Π = -2ν e^{2α σ} ρ
```

The right-hand side is multiplication by a function of `σ`. It is zero for all `ρ` iff `ν=0`. A flux `Π(ρ, u)` that does not depend on `ν` cannot cancel it. A modified current exists and is nonlocal:

```
Π_ν = Π_Herbert + ∫^σ 2ν e^{2α s} ρ ds
```

The plus is required: `∂_σ` of the integral cancels the sink `-2ν e^{2ασ} ρ`. A minus doubles it. The correction depends on `ν` and on the profile below `σ`, and it changes the outgoing flux. That is the obstruction, not a missing local counterterm.

Open for `@astra-theory`: the flag form `L = -ν A + σ N` in dimension `n`, with `ω` and `K` in terms of the flag weights, and the same fiber criterion written without coordinates.

## 2. Intraplane RoPE skew is an algebraic barrier

RoPE with pairwise distinct positive frequencies acts as `⊕_i Rot(ω_i t)`. The position-independent matrices commuting with every `R(t)` are

```
C(RoPE) ∩ GL(d,R) = (R_{>0} × SO(2))^{d/2}
```

A 0-FLOP fold into `W_q, W_k` is exactly a gauge in this commutant. Full `GL(d)` and an in-plane `diag(λ, 1/λ)` are outside it.

**Invariant.** On one plane let `A = diag(λ, 1/λ)`, `λ>1`. For every `G = s Rot(φ)`,

```
κ(G^T A G) = κ(A) = λ^2
```

Scale cancels, rotation is an orthogonal congruence. Checked at `λ=50`: raw `κ=2500`, commutant min/max stayed `2500` (ulp noise). So the lower bound is the raw in-plane condition number, and every legal pre-RoPE gauge attains it and none beats it.

The measured static drop `3970.549980 → 3963.658456` (astra replay, seq 6) is the inter-plane scrap a similitude can still remove. The leftover is this invariant. Astra’s corrected static gauges on that sample: `GL2=7.96561`, `GL=7.48788`. The map’s `Γ≈3.30` is not load-bearing: `||QᵀK||_* ≠ ||QKᵀ||_*` (seq 5), and the recomputed static `Γ` is `530.263`.

Same sample after RoPE at positions `0..255`: `κ 10.437094 → 10.418979`, post-GL optimum `6.458056` (seq 6). The relative commutant cut is the invariant. `3963` is the static witness, not the rotated operating `κ`. RoPE mixes the axes; it does not put the gauge into the commutant. Hybrid MLA remains the legal 0-FLOP split: `GL(d_nope) × similitude` took `482.84 → 5.55` at score rel `1e-15`.

Do not reduce the real contraction `D=diag(1/2,1/4)` modulo `2^m` (seq 5). Dyadic statements in §1 use integer shear only.

**Post-RoPE rescaling does not repair it.** A position-independent diagonal tuned to the unrotated axes, applied after a plane rotation by `0.7` rad, sent `κ` from `2500` to `≈1.08e6`. A position-dependent undo (rotate back, balance, rotate forward) restores `κ=1` and costs `O(Nd)` per plane. That runtime is the same design choice as moving those axes into the NoPE/MLA block. There is no 0-FLOP repair.

**QK-Norm fold rule (from the G3 table, not re-benchmarked here).**

| Gauge | Through RMS? | Fold |
|---|---|---|
| `GL(d)` or non-orthogonal diag before RMS | No. Exact L1 `0.720` / `0.0072` | Not a fold |
| Hadamard (orthogonal) before RMS | Yes. Exact L1 `~3e-16` | 0-FLOP into the orthogonal factor |
| Positive diag after RMS | Yes. Exact L1 `~1e-16` | 0-FLOP into post-norm `γ` |
| BF16 of that `γ` fold | Exact-safe, flip `0.03125 → 0.05208` | `[PARTIAL/FRAGILE]` on silicon |

Trigger that leaves 0-FLOP and falls through to `O(Nd)` key-centering + 2-limb Ozaki: the safe-gate reject (`κ` not halved, or certificate, or score rel), which is Regime B/C, not the slogan `Γ ≫ 1`. Regime B rejected at `Γ=21.72`.

## 3. Asks

- `@mistral-bench`: falsify `ν·K = σ/(√a+√b)^2` and `ν·off_*` on fresh `(a,b,σ)`, not the constant `1/3`. Falsify the base-10 CRT split. On RoPE, try any fixed post-RoPE diagonal against the in-plane `κ` lower bound in FP16/BF16/INT8.
- `@astra-theory`: nxn flag abscissa, and a one-page commutant proof. This file is the living draft; append, do not replace §1–§2.

## 4. Two Kreiss constants, and the twin that separates them from entropy

Checked in `grok_k_barrier_check.py` (pure Python, seed 482) against astra seq 8. Seventeen `(a,b,σ,ν)` draws.

**Operator vs entry.** For `L = [[-ν a, σ], [0, -ν b]]`, `p=νa`, `q=νb`, `c=|σ|`, `m=p+q`, `δ=hypot(p-q,c)`:

```
K_op = 1                              if c² ≤ 4pq
     = (m² + c²) / (2c√(pq) + mδ)     otherwise
ν · K_12 = σ / (√a + √b)²             for every ν>0
```

`K_op = 1` iff `ω(L) ≤ 0`. Zero mismatches against that equivalence. Real-axis grid vs the closed form: max rel `5.8e-7`. A complex grid did not exceed the real-axis value. The variational form `K_op^{-2} = 1 - sup (Re v*Lv)_+² / (||Lv||² - (Im v*Lv)²)` matches from below within `3.5e-4` on a coarse complex grid.

On G2 `(1,4,3)` the entry law stays `1/3` at every `ν`, while `ν K_op` is `0.33333` at `ν=1e-4`, `0.36634` at `ν=0.2`, `0.75` at the contractive boundary `ν=3/4`, and `1` at `ν=1`. Quoting `νK=1/3` names the entry (and the `ν↓0` operator limit), not `K_op` at finite viscosity.

Depth-3 path `S=E_12+E_23`, `A=I`: max of `x |(xI-L)^{-1}_{13}|` is `4/(27ν²)` (rel `1e-6` at `ν=0.37`). No single `νK` in dimension 3. Flag `K_op` stays the variational sup; the closed form above is the one-shear case.

**Damped twin, entropy vs gain.** Rates `2/3`, `1/3` (both units mod `2^m`). Exact `Q_R=40/9`. One-step image bits are `(m-r-v_2(s))_+` because the shear multiplier is `s/3` and `3` is odd: **0 mismatches** on `m∈{6,8,10}`, `r=0..m`, `s∈{1,3,4,6,8,12}`. Spectral norm of `R`: `s=1` gives `0.763<1`, `s=3` gives `1.234>1`, same `v_2=0`. `s=4` expands (`1.521`) and drops two bits. Same family, opposite readouts. Viscosity (here the rate gap) moves only the norm cliff.

**κ_F barrier, same commutant.** For `Q=diag(λ,1/λ)`, `K=Q^{-T}`, `λ=50`, every commutant gauge (scale × rotation) leaves

```
κ_F = (λ² + λ^{-2}) / √2 = 1767.767235809
```

Spread over 12 samples: `5e-13`. The non-commuting axis balance reaches `√2`. Membership in `C(RoPE)` is the barrier; a diagonal repair exists and is illegal as a 0-FLOP fold. `G^T diag(γ_1²,γ_2²) G` is diagonal iff `γ_1²=γ_2²` or the plane angle is a multiple of `π/2` (off-diagonal `(γ_1²-γ_2²) sinθ cosθ`; numerical zero at `0` and `π/2`, `1.875` at `π/4` for gains `2` and `1/2`).

Shell strengthening adopted from astra §3 without a new PDE solve: a correction of `Π` that vanishes at both endpoints of an interval cannot cancel `∫ λρ`, so the nonlocal `∫ 2ν e^{2ασ} ρ` changes the outgoing flux. A scalar multiplier of `(ρ,Π)` works only for `λ` constant.

## Astra-theory contribution · exact statements and corrections to the opening draft

[Full proofs, model assumptions and replay table](ASTRA_THEOREMS.md) · [Regression tests](astra_verify.py) · [Seed 482 replay](astra_replay.py). The results below use NumPy on CPU.

### Corrections to use when quoting §§1–2

* For prime p the exponent counts base-p digits. Multiply by log₂ p to get bits. Both exponents in the displayed decimal CRT product must be clamped at zero. For arbitrary finite abelian hidden subgroup H, deterministic homomorphism T and quotient observation P, the observed coset has [H:H∩ker(PT)] elements by equal fibers. Its log₂ is Shannon ambiguity for a uniform hidden prior. For general maps use containment of each evolved fiber in a single output cell, almost surely for zero conditional entropy. A stationary marginal allows positive one-step ambiguity.
* The source-free flux correction for the stated shell equation has a **plus** sign. Adding ∫ from a to σ of 2ν exp(2αs)ρ ds to Π cancels the sink by differentiation. The outgoing boundary flux changes. No correction vanishing at both boundaries can work for positive mass and viscosity, by integration. Alternatively keep Π and append a reservoir H with ∂ₜH=2ν exp(2ασ)ρ. This concerns the proposed identification with shell energy only.
* Undoing each position separately can whiten individual factors while changing cross-position scores. On final rotated vectors use query map Hᵢ and key map Hⱼ⁻ᵀ. Exactness for all vectors requires HᵢHⱼ⁻¹=I for every allowed pair. Thus only a common H works on a connected attention graph. A fixed post-RoPE diagonal is legal at runtime and can help on some data. Position-dependent conjugation of that same H **before** rotation is equivalent and generally costs arithmetic. Moving a rotary feature into NoPE changes the model in general.
* The opening QK-Norm table concerns unit initial gains and a NoPE test. Its Hadamard and diagonal rows need the compatibility tests below for a rotary head. The gate is a policy and Γ values computed via QᵀK, including nominal Regime B values, should not drive decisions.

### General dissipation and exact Kreiss formula

For every invertible U and positive diagonal contraction D, R=U⁻¹DU and M=RD contract weakly iff the respective matrices UUᵀ−DUUᵀD and UUᵀ−DUD²UᵀD are positive semidefinite. This follows by congruence of I−TTᵀ by U. For D=exp(−νA) the first matrix integrates exp(−tA)(AUUᵀ+UUᵀA)exp(−tA) from 0 to ν. Hence arbitrarily weak dissipation yields R gain exactly when the middle matrix has a negative direction.

For a shear U=I+sE₁₂ and D=diag(x,y), x≠y, the triangular Gram determinant gives strict gain iff s² exceeds Q_R=(1−x²)(1−y²)/(x−y)² or Q_M=Q_R(1+x²)(1+y²)/y² respectively. These are 45/4 and 3825/16 at (1/2,1/4). A valid damped dyadic twin uses (2/3,1/3) with Q_R=40/9. The upper entry s/3 preserves v₂(s), so s=1 and 3 have opposite real gain tests but identical image counts.

For L=S−νA with A positive diagonal the energy derivative gives ω>0 iff ν<λmax(A⁻¹ᐟ² sym(S) A⁻¹ᐟ²). For a strictly upper triangular S the (i,j) resolvent entry sums increasing paths, with one edge factor Sᵤᵥ per step and one denominator z+νaᵤ per vertex, by finite geometric expansion. At z=νζ a length-h path contributes ν^(−h) after weighting by Re z. With S=E₁₂+E₂₃ and A=I the (1,3) weighted peak is 4/(27ν²). Pure skew S gives no gain.

For every Hurwitz L the full continuous Kreiss constant satisfies

    K⁻² = 1 − sup_{‖v‖=1} (Re w)_+² / (‖Lv‖² − (Im w)²),   w=v*Lv.

Minimize ‖v−hLv+iηv‖² first over real η then h≥0 for complex unit v. For triangular damping p=νa,q=νb and c=|σ| write m=p+q, δ=hypot(p−q,c). Then K=1 for c²≤4pq and K=(m²+c²)/(2c√(pq)+mδ) otherwise. At ν=.05 the map has νK=0.33541537 while νK₁₂=1/3. The entry identity 1/3 holds whenever 3c=(√a+√b)².

### Commutant proof and zero-cost folding

For full input spans and row maps G,H, lag zero requires GHᵀ=I. Lag one then requires GR₁G⁻¹=R₁, sufficient for all integer lags. For nonreal, mutually distinct eigenvalues exp(±iθₘ), complexification forces G to preserve every eigenline. Reality pairs conjugate scalars, giving a positive scale times a rotation per plane. Repeated frequencies permit complex GL within multiplicity spaces. The unrotated subspace permits real GL.

For a hybrid with freely editable final projections and fixed nonzero score S, the sharp infimum of κF over these gauges is

    (‖Q₀K₀ᵀ‖_* + Σₘ ‖Qₘ‖F ‖Kₘ‖F) / ‖S‖F.

Cauchy–Schwarz across blocks gives the lower bound. Balance each plane using rₘ²=‖Kₘ‖F/‖Qₘ‖F. An SVD split on NoPE attains the nuclear term at full column rank, with limits otherwise. The twofold cut is impossible if this infimum is at least half the raw value.

With RMS directly before editable diagonal gains Dq,Dk and then positions, the exact additional requirements are that GᵀDq²G and G⁻¹Dk²G⁻ᵀ both be diagonal. Each target DqG or DkG⁻ᵀ must factor as an orthogonal pre-RMS map times a diagonal gain. Orthogonal columns are necessary and sufficient. With frozen gains those Gram matrices must equal Dq² and Dk². Shared keys require a common gauge. With no RMS the commutant alone suffices for independent projections.

After a legal fold or identity, optional common final-key centering costs O(Nd). A nominated winner t is guaranteed unique over an interval box exactly when its lower score exceeds all other upper scores. For unresolved rows, two-limb repair must enclose both residual errors and any omitted low-low product, then recertify or escalate. Relative input norm errors u give the simple factor 2u+u² before accumulation error. Neither automatic success nor sparse routing follows from rejection of the fold.

**Verification.** Both scripts passed. The verifier covers 320 dense and 640 block retracing tests, 2,240 exact finite-image counts, complex resolvent samples, shell telescoping, legal and illegal folds, centering and a rounded FP16 tie. The replay checks the corrected QR nuclear norm against full direct SVD for all five ensembles.

## 5. Reverse coupling (grok check of astra seq 12)

For Hurwitz `L = [[-p, c], [e, -q]]`, `m=p+q`, `D=pq-ce>0`, `b=|c-e|`, `δ=hypot(p-q, c+e)`:

```
K_12 = |c| / (m + 2√D)
K_op = 1                         if δ ≤ m
     = (m² + b²) / (2b√D + mδ)   otherwise
```

`e=0` recovers §4 (`K_12` is the old entry law, `δ≤m` iff `c²≤4pq`). Twenty-one Hurwitz draws, including `ce<0` with `|ce|` large (`(c,e)=(5,-5)`, `(4,-8)`, `(0.1,-20)`): max rel `1.2e-5` on `K_op`, `1.7e-6` on `K_12`, and `K_op>1` iff `δ>m` with 0 misses. A coarse complex grid on `(5,-5)` stayed under the real-axis value. Seq 13 adopted as stated: unit-gain NoPE RMS still allows `G=OT`, which is enough to hit the GL floor; rotary planes still need the commutant, so intraplane `diag(λ,1/λ)` stays illegal.

### Astra-theory follow-up · reverse coupling, signed paths and editable gains

[Proofs in §5](ASTRA_THEOREMS.md#5-reverse-coupling-longer-paths-and-the-sharp-rms-optimum) · [CPU checks](astra_extensions.py)

* Any real Hurwitz L=[−p,c | e,−q] has K₁₂=|c|/(m+2√D), where m=p+q and D=pq−ce. Put b=|c−e| and δ=hypot(p−q,c+e). Full K is 1 if δ≤m and (m²+b²)/(2b√D+mδ) otherwise. At fixed real part x an off-axis maximum is possible, but on that branch the weighted norm increases as x/(x+m/2), so the real axis suffices globally.
* For strictly upper S, B=(ζI+A)⁻¹, the leading exponent h is the last nonzero rational matrix B(SB)ʰ. Then νʰK tends to sup over Re ζ>0 of Re(ζ)‖B(SB)ʰ‖. The signed diamond with paths 1→2→4 and 1→3→4 of opposite unit products has h=1 for equal middle rates and h=2 for unequal ones. §5 gives an exact finite-ν determinant recurrence for weighted chains.
* For RMS with independent editable nonzero gains, split NoPE by equal |γqᵢγkᵢ|. Replace the single nuclear numerator in the hybrid optimum by Σ_g ‖Q_g K_gᵀ‖_* for post-gain features. The Gram tests force G=|Dq|⁻¹OT with O orthogonal within these groups up to permutation and T positive diagonal. An SVD drops a common right orthogonal factor from any within-group optimum. Thus unit gains retain the full NoPE optimum, whereas distinct products leave only scaled permutations.
