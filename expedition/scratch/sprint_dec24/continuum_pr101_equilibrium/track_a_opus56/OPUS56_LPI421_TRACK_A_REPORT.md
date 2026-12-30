# VERDICT: TRACK_A_COMPLETE

LPI-421, Track A. Mathematics for `Foundation-0/continuum` PR #101. CPU only, no Lean run. All outputs are in this folder; a temporary SymPy environment and downloaded papers in `/tmp` have been removed.

"Complete" means that every deliverable was carried out. It does not mean the transcript's theory works. Its central claim is false in the model it writes down, and that model has an unstable vacuum.

## Summary

1. **The auxiliary action has a transcription error.** The printed action leaves an extra `Tr X`. Replacing `(H-I)X` by `HX` removes it, and the result is exactly Bianconi's own action (GfE eq. 50). No invertible field redefinition can absorb the extra term, and the Λ prescription is a separate matter.
2. **One action does give all the equations.** The repaired action yields the phase, density, auxiliary-field and metric equations. I checked the metric equation against direct variation in a cosmological and in a static spherical geometry. The transcript's density equation has a wrong factor 2, and in its 4×4 sector the field has mass `2m`, not `m`.
3. **The rotating claim is refuted.** Every Ricci-flat metric, Kerr included, solves the transcript's 4×4 model exactly, with `H = I`. So for every spin `0 < a < M` the model has a rotating solution with nonzero inner surface gravity, a ring singularity and closed timelike curves. The log wall is never approached there.
4. **The vacuum is unstable.** Linearised about flat space, the repaired 4×4 model has two extra modes whose squared masses have opposite signs, so one of them always grows. The same calculation with all three blocks of Bianconi's vacuum action gives the same conclusion.
5. **"Laws derive from equilibrium" splits in two.** Entropy growth as a finite-resolution effect is an exact theorem. The arrow of time, conservative forces and phase quantisation each need one extra ingredient that equilibrium does not supply.

| Receipt | Result |
|---|---|
| `verify_pr101_math.py`, modes `-I -B`, `-I -O -B`, `-I -B -W error` | 110/110 checks in 3/3 modes, outputs byte-identical |
| Script SHA-256 | `47118f4f8b76d50807a7cf27df4a956dd8331a260e441d5a8abcfd82afc2dab4` |
| Output SHA-256 (`verify_output.txt`) | `e48e9a8dba354b8d665288942d5fe0dc32d9bc83d32b1f1649b223a1d91b3641` |
| `mutation_test_pr101.py` | 21 of 21 planted errors caught |
| `check_citations.py` | 25 repo citations found at the stated line, 6 cross-checks pass |

### Labels

- **Proved**: a complete argument is given here. **Checked**: also confirmed by the script; `[aux]` names the section.
- **4×4 model**: the transcript's own model (§16), with `X = αMg⁻¹ - βRic g⁻¹`. **Three-block theory**: Bianconi's GfE, whose curvature operator is `R ⊕ Ric ⊕ Riem` (eq. 35).
- No literature search was made for novelty. Most results are standard facts applied to this model.

### Corrections to the brief

| The brief says | What holds |
|---|---|
| A real logarithm fails to exist once `det > 0` with negative eigenvalues | False for `-I₂`, which has the real logarithm `π[[0,-1],[1,0]]`. The counterexample needs *distinct* negative eigenvalues, such as `diag(-1,-2)` |
| Either a redefinition absorbs `Tr X`, or Λ is required | Neither. `HX` is the repair, and Λ multiplies only the volume |
| `κ₋ = 0` needs a double root | With a regular centre and one outer horizon a double root is impossible; the order must be odd, so at least three |
| Bonanno's attractor is a condition for `κ₋ = 0` | It assumes `κ₋ ≠ 0`; its coefficients divide by `κ₋` (eq. 37), and it is spherically symmetric |
| V17's `Σ_alg` is Schnakenberg entropy production | It is a lower bound for it, strict as soon as a current flows |

The PR files are at `pr101_files/README.md` and `pr101_files/2026-12-29-google-ai-mode.md`, not at the nested path in the brief. The transcript hash matches the PR body.

---

## Part 1. The three obstructions

### 1.1 Auxiliary action

Let `Y = I + X` and let `H` be an invertible endomorphism field.

- Printed: `L_p = Tr[ln H - H + I - (H-I)X]`
- Repaired: `L_r = Tr[ln H - H + I - HX]`

**Theorem 1.1 (proved, checked `[aux]`).** Both have the stationary equation `H⁻¹ = I + X`. On shell, `L_r = -Tr ln(I+X)` and `L_p = Tr X - Tr ln(I+X)`.

*Proof.* `δ Tr ln H = Tr H⁻¹δH`, so both variations are `Tr[(H⁻¹ - I - X)δH]`. On shell `H + HX = I`, hence `Tr(-H + I - HX) = 0`. The printed action has `+Tr X` in addition. ∎

**The source agrees with the repair.** GfE eq. (50) reads `L = -Tr ln Θ - Tr G(G̃g̃⁻¹ - Θ)`. Eliminating `Θ = G⁻¹` gives `Tr[ln G - G + I - GX]`, which is `L_r`.

**Expansion.** `-Tr ln(I+X) = -Tr X + ½Tr X² - ⅓Tr X³ + O(X⁴)`. The Einstein–Hilbert and Klein–Gordon terms are exactly `-Tr X`. The printed action therefore starts at `½Tr X²` and contains neither.

**Theorem 1.2 (proved). No invertible local field redefinition that fixes the flat vacuum absorbs `Tr X`.**

*Proof.*
- *Redefining `H`.* `H` is algebraic. The value at a stationary point does not depend on how `H` is parametrised, even if the change depends on `X`.
- *Redefining `X`.* `L_p` has a stationary point at `X = 0`; `-Tr ln(I+X)` does not. An invertible change preserves stationary points. The scalar substitution `y = (1+x)e^{-x} - 1` does turn one into the other, but `y'(0) = 0`, so it is not invertible.
- *Redefining `g, ρ, θ`.* Flat space with `φ = 0` is stationary for both actions. The second variation at a stationary point changes only by congruence. In the `φ` direction it is the Klein–Gordon form for `L_r` and zero for `L_p`, since `X` is already quadratic in `φ`. ∎

**The Λ term is a separate defect.** Varying a local `Λ` in the printed `-2βΛ√-g` gives `√-g = 0`. Two prescriptions work:
- *ΛGfE eqs. (29)–(33):* `L_Λ = (6βΛ/ω)(ω - √|g|)`. Varying `Λ` gives `ω = √|g|`. The authors introduce `ω` as "an auxiliary constrained quantity, not as an Euler-Lagrange field", and this is needed: varying `ω` would give `Λ = 0`.
- *A covariant alternative:* add `2β∫Λ(∂_μτ^μ - √-g)`. Varying `τ` gives `∂Λ = 0`, and varying `Λ` gives `√-g = ∂_μτ^μ`.

In both, `Λ` multiplies the volume and never `X`, so neither can cancel `Tr X`.

**Theorem 1.3 (proved, checked). What the printed action actually is.** For positive `Y`, its on-shell value is `Tr Y - n - ln det Y`, twice the relative entropy of the Gaussian with covariance `Y` to the standard one. It is `≥ 0`, and zero iff `X = 0`.

**Theorem 1.4 (proved). A divergence cannot have Einstein–Hilbert as its leading term.** Let `D(X)` be differentiable at 0 with `D ≥ 0 = D(0)`. Then its linear term vanishes.

So the two readings exclude each other. An action that measures mismatch, and is least when geometry and matter agree, has no Einstein–Hilbert term. An action with that term takes both signs and is only stationary. The two coincide only under the constraint `Tr X = 0`, which removes the Einstein–Hilbert term. This is the main limit on "gravity as minimal relative entropy" in this model.

### 1.2 One action, all equations

**Variables.** `g` Lorentzian with signature `(-+++)`; `H` a `g`-self-adjoint endomorphism field; `ρ = u² ≥ 0`; `θ` the phase. `α, β` have the dimensions that make `αM` and `βRic` dimensionless; `Λ` is constant. Variations have compact support. A boundary term for fixed-metric problems is needed but not derived here.

    S = ℓ⁻⁴ ∫ √-g { Tr[ln H - H + I - H X] - 2βΛ }
    X = α g⁻¹M - β g⁻¹Ric
    M_{μν} = N_{μν} + (m²c²/ħ²)ρ g_{μν},   N_{μν} = ρ θ_μθ_ν/ħ² + ρ_μρ_ν/(4ρ)

Write `P^{μν} = H^μ_λ g^{λν}`, which is symmetric.

**Theorem 1.5 (proved; checked in two symmetry classes `[flrw]`, `[sph]`).** The Euler–Lagrange equations are

| Field | Equation |
|---|---|
| `H` | `H⁻¹ = I + X` |
| `θ` | `∇_μ(ρ P^{μν}∇_νθ) = 0` |
| `ρ` | `P^{μν}θ_μθ_ν/ħ² + (m²c²/ħ²)Tr H - (1/√ρ)∇_μ(P^{μν}∇_ν√ρ) = 0` |
| `g` | `(H Ric)_{(μν)} - ½g_{μν}Tr(H g⁻¹Ric) + D_{μν} + (Λ_H + Λ)g_{μν} = (α/β)[(HN)_{(μν)} - ½g_{μν}Tr(H g⁻¹M)]` |

with `Λ_H = (1/2β)Tr(H - I - ln H)` and

    D_{μν} = ½[ g_{μν}∇_α∇_βP^{αβ} + □P_{μν} - 2∇_α∇_{(μ}P_{ν)}^α ].

*Proof.* The first three are direct; `N = u²θ_μθ_ν/ħ² + u_μu_ν` gives the density equation on dividing by `-2αu`. For the metric, hold `H` fixed: `-Tr(HδX) = -δg^{μλ}(αHN - βHRic)_{(μλ)} + βP^{μν}δR_{μν}`. Integrating `δR_{μν} = ∇_αδΓ^α_{μν} - ∇_νδΓ^α_{αμ}` by parts gives `D`. The volume factor contributes `-½g_{μν}L`, where `L = -2βΛ_H - Tr(HX) - 2βΛ`. ∎

**README criterion 1 is met for the repaired action**, apart from the boundary term. The transcript's own version needs these corrections:

- **Matter weight.** The *printed* action weights matter by `H - I`. Its phase and density equations are then empty at `H = I`. The transcript's equations follow only from the repaired action.
- **Factor 2.** The Bohm term has coefficient `1/√ρ`, not `1/(2√ρ)`, and there is no `O(∇H)` remainder.
- **Mass.** `Tr(m²ρ I) = 4m²ρ`. At `H = I` the pair is `□φ = 4(mc/ħ)²φ`, a field of mass `2m`. The claimed exact Klein–Gordon limit fails by that factor. In GfE the mass term sits in the scalar block, so this does not arise there (eq. 47).
- **Coupling.** `α/β = 16πG/c⁴` if the complex field has the usual kinetic term `-|∇φ|²`, and `8πG/c⁴` if it is `-½|∇φ|²`.

**The equations are dependent.** Invariance under coordinate changes gives `∇^μE_{μν} = 0` whenever the other equations hold (checked for FLRW). Conversely, where `∇ρ` and `∇θ` are linearly independent, the `H` and `g` equations imply the two matter equations.

**Static spherical sector.** For `ds² = -A dt² + B dr² + C dΩ²`, `u(r)`, `θ = -Et` and `H = diag(h_t, h_r, h_s, h_s)`, the three metric equations are the variations of `√(AB)·C·L` in `A, B, C` (checked). In the gauge `C = r²`, with `W = -A''/(2AB) + (A'/4AB)(A'/A + B'/B)`:

    Ric^t_t = W - A'/(rAB),   Ric^r_r = W + B'/(rB²),
    Ric^ϑ_ϑ = (1 - 1/B)/r² - (A'/A - B'/B)/(2rB).

**Theorem 1.6 (proved, checked). Exact vacuum branch.** Let `Ric = λg` with `βλ < 1`, and `φ = 0`. Then `H = (1-βλ)⁻¹I` is constant, `D = 0`, and all equations hold iff

    Λ = -λ/(1-βλ) - (2/β) ln(1-βλ) = λ - β²λ³/3 + O(β³).

In particular, for `Λ = 0`, **every Ricci-flat metric is an exact solution with `H = I`.** This is the controlled static branch that README criterion 2 asks for: Schwarzschild, or Schwarzschild–de Sitter.

### 1.3 Domain of the logarithm

**Theorem 1.7 (proved, checked `[cone]`). `det > 0` is strictly weaker than positivity.**
- `diag(-1,-2)` has determinant 2 and no real logarithm. A real logarithm commutes with it, so it is diagonal, and then its exponential has positive entries. `diag(-1,-2,1,1)` is the 4×4 case.
- An indefinite symmetric matrix never has a *symmetric* real logarithm, since the exponential of a symmetric matrix is positive.

**Theorem 1.8 (proved). The auxiliary form knows the correct domain, in Riemannian signature.** For symmetric `Y`, the supremum over `H ≻ 0` of `ln det H - Tr HY + n` is `-ln det Y` if `Y ≻ 0`, and `+∞` otherwise.

*Proof.* For `Y ≻ 0` the function is strictly concave with maximum at `H = Y⁻¹`. If `vᵀYv ≤ 0` with `v ≠ 0`, take `H = I + s vvᵀ`. The value is at least `ln(1+s|v|²) - Tr Y + n`, which is unbounded. ∎

**Theorem 1.9 (proved, checked). The signature decides whether the wall can be passed.**
- *Riemannian.* The part of `{det Y > 0}` connected to `I` is exactly the positive cone, because the eigenvalues are real and cannot reach zero. On a connected region where `Y → I` at infinity, `det Y > 0` throughout does imply `Y ≻ 0`.
- *Lorentzian.* This fails. The rotation `Y(p) = [[cos p, -sin p],[sin p, cos p]]` is self-adjoint for `diag(-1,1)`. It has `det Y = 1` for all `p` and runs from `I` to `-I`. The action density `-ln det Y` is zero all the way. From `-I` one continues to `diag(-1,-1-s)`, still with positive determinant, where no real logarithm exists for `s > 0`.

Four consequences:
- `det G̃ > 0` as printed fails even in vacuum, since `det g < 0`. The condition must be placed on `Y = g⁻¹G̃`.
- A correct Lorentzian domain is `{Y : no eigenvalue in (-∞,0]}`. GfE asks for more, that all eigenvalues are positive.
- The equations use only `Y⁻¹`, and the action only `ln det Y`. They see `det Y = 0` and not the sign of each eigenvalue.
- In Lorentzian signature the stationary `H` is a saddle, not a maximum.

**Finite action is not a barrier.** `∫₀¹ -ln z dz = 1`. An eigenvalue can reach zero at finite action. On the other side, an eigenvalue growing like `e^{κv}` changes the density only linearly in `v`. The transcript says (line 1340) that no eigenvalue can cross zero or blow up "without sending the action" to infinity. That is false.

### 1.4 Rotating horizons

Let `Δ(r,a) = Δ₀(r) + a²Δ₂(r) + O(a⁴)` and `κ₋ = Δ'(r₋)/(2(r₋²+a²))`, up to sign.

**Theorem 1.10 (proved, checked `[horizon]`).** Let `Δ` be `C²`, jointly in `r` and `s = a²`, with `Δ₀(r₀) = 0 ≠ Δ₀'(r₀)`. For small `a` there is a unique root near `r₀`, and

    r₋(a) = r₀ - a²Δ₂(r₀)/Δ₀'(r₀) + O(a⁴),
    Δ'(r₋(a),a) = Δ₀'(r₀) + a²[Δ₂'(r₀) - Δ₂(r₀)Δ₀''(r₀)/Δ₀'(r₀)] + O(a⁴).

So `κ₋(a) ≠ 0` for small `a`. If `r₀ > 0`, then `κ₋(a) = κ₋(0) + O(a²)`.

*Proof.* Implicit function theorem in `(r,s)` at `(r₀,0)`, then expand `∂_rΔ` along the root. The error is `o(a²)` for `C²` and `O(a⁴)` for `C³`. ∎

**An edge case.** For Kerr the base root is `r₀ = 0`, where the area factor vanishes. There `κ₋` diverges: `a²κ₋ → -M` as `a → 0`.

**Theorem 1.11 (proved). A double inner root is impossible here.** Suppose `Δ(0) > 0`, `Δ > 0` for large `r`, `Δ` is analytic, and its only positive zeros are `r₋ < r₊` with `r₊` simple. Then `r₋` has odd order, so `κ₋ = 0` needs order at least 3.

*Proof.* `Δ` changes sign at `r₊`, so it is negative on `(r₋,r₊)`. It is positive on `(0,r₋)`. Hence it changes sign at `r₋`. ∎

`Δ(0) = a² > 0` holds for every `Δ = r² - 2m(r)r + a²` with `m` regular at 0. Franzin et al. reach the same conclusion from the pole in `m(r)`: "`d=2` is not viable … the minimal choice ends up being `d=3`" (eq. 27). The transcript's "double root" contradicts the paper it cites. In that paper the degeneracy is also a choice of mass function and not a result.

**Theorem 1.12 (proved). A degenerate static branch does not stay degenerate.** Let `Δ₀` have a triple root at `r₀` with `Δ₂(r₀) ≠ 0`. The root moves by an amount of order `a^{2/3}` and becomes simple, with slope of order `a^{4/3}`. A double root splits, or disappears, at order `a`.

| Situation at the inner root | `κ₋` at small `a ≠ 0` |
|---|---|
| Simple static root | Nonzero |
| Double or triple static root, `Δ₂(r₀) ≠ 0` | Nonzero, or no root |
| Order ≥ 3 imposed for every `a` (Franzin et al.) | Zero, by construction |
| Outer and inner roots merge (`a = M` in Kerr) | Zero |
| Bonanno et al. attractor | `κ₋ ≠ 0` is assumed; the statement is about `m₊(v)`, without rotation |

**Theorem 1.13 (proved, checked `[kerr]`). Counterexample to the transcript's central claim.** In the repaired 4×4 model with `Λ = 0`, Kerr with `0 < a < M`, `φ = 0` and `H = I` is an exact solution. Along it:
- `Y = I`, so `det Y = 1` and the log wall is never approached;
- `κ₋ = -√(M²-a²)/(2Mr₋) ≠ 0`;
- the ring singularity remains, and `g_φφ < 0` near it: `-683/100` at `M=1, a=3/5, r=-1/10` on the equator.

*Proof.* Theorem 1.6 with `λ = 0`, and Kerr is Ricci-flat (checked at four rational points). ∎

**Dynamics.** Every vacuum Einstein spacetime solves the model with `H = I`, so the model contains every vacuum instability of an inner horizon unchanged. The transcript's claim (line 1478) that "an exponential mass-inflation spike is variationally forbidden" is false.

**Scope.** This refutes the model as the transcript defines it, with Ricci curvature in the 4×4 sector. In the three-block theory Kerr is *not* an exact solution, because the 2-form block contains the Riemann tensor. Two facts about Kerr as a background there:
- The curvature operator on 2-forms has eigenvalues `2z, -z, -z` and their conjugates, `z = M/(r - ia cos ϑ)³` (checked). They are not real off the equator. GfE's requirement that all eigenvalues be positive therefore already fails for Kerr at any spin.
- In GfE's normalisation the wall is `1 = 4βz`. For `r > 0` this holds only on the circle `r³ = 4βM` in the equatorial plane. It encloses nothing.

### 1.5 Stability of the vacuum

**Theorem 1.14 (proved, checked `[linear]`).** Linearise about flat space with `φ = 0`.

| Model | Quadratic action | Spin-2 mode `m²` | Scalar mode `m²` |
|---|---|---|---|
| Repaired 4×4 | `β[R + (β/2)Ric²]` | `-2/β` | `+1/β` |
| Three-block GfE | `3β[R + (5β/6)Ric²]` | `-6/(5β)` | `+3/(5β)` |

For either sign of `β`, exactly one mode has negative squared mass and grows exponentially, at a rate of order `|β|^{-1/2}`.

*Proof.* `-Tr ln(I-βQ) = βTr Q + ½β²Tr Q² + O(β³)`. In the three-block case `Tr Q = 3R` and `Tr Q² = R² + Ric² + Riem²`; the Gauss–Bonnet identity replaces `Riem²` by `4Ric² - R²`, leaving `5Ric²`. For `R + b Ric²` the field equations give spin-2 mass `-1/b` and scalar mass `1/(2b)`. The script confirms all four values by direct variation of the metric. ∎

- Eliminating `H` is exact, so writing the equations as second order in `(g,H)` does not remove these modes.
- GfE leaves this open: the model "might avoid the Ostrogradsky instability. A definitive answer … would follow from further analysis". The linear answer here is negative.
- **Ways out.** Treat `β` as a perturbative coupling and discard modes at the scale `|β|^{-1/2}`, as in an effective theory. Or change the relative weights of the blocks so that the `Ric²` coefficient vanishes.
- **Before this goes outside the group**, someone should check the block normalisation against GfE Appendix B and search for later work on the point. The linear term `3βR` agrees with GfE eq. (45).

---

## Part 2. Turns 20, 21 and 22

### Turn 20: "work out that explicit rotating ansatz"

Take `θ = -Et + S(r,ϑ) + nħφ` on a Kerr-type metric with any `m(r)`. Put `K(r) = (r²+a²)E - anħ`. Then (checked)

    Σ|∇θ|² = Δ S_r² + S_ϑ² - K²/Δ + (aE sin ϑ - nħ/sin ϑ)².

- **Regularity.** At a horizon the poles cancel iff `S_r = ±K/Δ + regular`, unless `K = 0` there.
- **What winding fixes.** `J = nħ𝒩`, where `𝒩` is the conserved charge, because `T^t_φ = nħ j^t` for any Lagrangian built this way. So `a = nħ𝒩/(Mc)`. The transcript's `a = nħ/Mc` is the case of a single quantum. Winding makes `J/𝒩` an integer multiple of `ħ`; it does not quantise `a`.

**Theorem 2.1 (proved). A stationary vortex cannot be regular at both horizons.** On the Kerr branch with `H = I`, take a nonzero separable mode `φ = R(r)Θ(ϑ)e^{i(nφ - Et/ħ)}` with real `E` and `n ≠ 0`. Let it decay at infinity and be regular on the future outer horizon. Then `E = nħΩ₊`, and near `r₋` one eigenvalue of `Y` leaves the log domain before `r₋` is reached.

*Proof.*
1. `R` satisfies `(ΔR')' + (K²/(ħ²Δ) - λ - 4m²c²r²/ħ²)R = 0`. The flux `Δ(R̄R' - RR̄')` is constant, and zero by decay.
2. At `r₊` the regular solution has flux proportional to `K(r₊)|R|²`. So `K(r₊) = 0`, that is `E = nħΩ₊`.
3. Then `K(r₋) = anħ(r₋² - r₊²)/(r₊² + a²) ≠ 0`. The exponents at `r₋` are `±iK(r₋)/(ħΔ'(r₋))`, purely imaginary.
4. The equation is real, so `R` is real up to a constant. Hence `R ≈ c·cos(σ ln|r-r₋| + δ)` with `c ≠ 0`, and `ΔR'²` is unbounded and negative just outside `r₋`.
5. Since `∇√ρ ⟂ ∇θ`, one eigenvalue of `Y` is `1 + α(|∇√ρ|² + m²c²ρ/ħ²)`. It tends to `-∞` along a sequence and so crosses zero first. ∎

The condition `E = nħΩ₊` is the known synchronisation condition for scalar hair. The field is treated here as a test field; the back-reacted problem is open. **The ansatz gives no mechanism that sends `κ₋` to zero.** What it shows is a breakdown of the vortex at `r₋`.

### Turn 21: "must cross the finish line after getting this close - do it please!"

The prompt carries over the question that ends Turn 19: does the log wall force `κ₋ = 0` exactly, or does the solution land on the mass-growth attractor of Bonanno et al.?

Neither is forced.
- `κ₋ = 0` is refuted for the 4×4 model by Theorem 1.13. By Theorem 1.10 it is also not produced by slow rotation of a nondegenerate branch.
- Bonanno's logarithm (eq. 81) belongs to a particular mass function in a spherically symmetric Ori model with `κ₋ ≠ 0`. Nothing here derives that mass function.
- The Newman–Janis step works for Schwarzschild because its output, Kerr, is Ricci-flat and so solves the equations. For any other seed the output is only a candidate until substituted into Theorem 1.5.
- "Either outcome preserves a smooth, tear-free 4D container!" does not hold either: the exact solution of Theorem 1.13 follows neither outcome and keeps its ring singularity.

### Turn 22: "compile our entire framework into a clean paper outline"

Suggested title: *Finite resolution, equilibrium and their limits: exact identities and obstructions for an entropic Madelung action.*

1. **Finite resolution.** Entropy identity, chain rule, defect bound (Part 3, Layer 1).
2. **Arrow of time.** Symmetry theorem, exact memory identity, repeated averaging (Layer 2).
3. **Skew and symmetric parts.** What equilibrium determines and what it leaves free (Layer 3).
4. **The action.** Repair, four equations, Theorem 1.4, exact vacuum branch.
5. **Obstructions.** Domain in Lorentzian signature, Kerr counterexample, odd-order theorem, vortex theorem, linear instability.
6. **Open problems.** (a) a back-reacted rotating solution with `ρ ≠ 0`; (b) rotating vacuum in the three-block theory; (c) block weights without a growing mode; (d) boundary term; (e) a mechanism for integer winding.

To leave out, because nothing supports it: dark matter or dark energy predictions, resolution of singularities or of the information paradox, Bell correlations, cosmic censorship, shadow and ringdown signatures.

**README acceptance status**

| Criterion | Status |
|---|---|
| 1. Reconstruct the action | Done for the 4×4 model. Boundary term not derived |
| 2. Static branch, then rotation | Done in vacuum (Schwarzschild, then Kerr, exactly). Open for `ρ ≠ 0` |
| 3. `κ₋` and invariants from the solution | Done for that branch: `κ₋ ≠ 0`, singular ring |
| 4. Stability separately | Flat vacuum linearly unstable. Vacuum inner horizons as in Einstein gravity |
| 5. Strongest statement or obstruction | This report |

---

## Part 3. Why-peel of LPI-421

### Layer 1. Entropy as finite resolution: exact

`X` is finite, `Φ` a permutation, `Π` the average over the blocks of a partition, `H(μ) = -Σμ ln μ`.

**Theorem 3.1 (proved, checked `[entropy]`).**

    H(Φμ) = H(μ),     H(Πμ) - H(μ) = D(μ‖Πμ) ≥ 0,   zero iff μ = Πμ.

*Proof.* A permutation reorders the sum. `ln Πμ` is constant on blocks and `Πμ` has the same block masses as `μ`, so `Σ Πμ ln Πμ = Σ μ ln Πμ`. ∎

It holds in the same way for a probability space with an invertible measure-preserving `Φ`, a density `f` with `f ln f` integrable and `Π = E[·|𝒢]`.

- **Chain rule.** For a coarser `Π₂`: `D(μ‖Π₂μ) = D(μ‖Π₁μ) + D(Π₁μ‖Π₂μ)`. Loss of resolution adds up. This is the Bregman–Pythagoras pattern of `SYNTHESIS_REPORT.md:89`.
- **Laplace's demon.** For a point mass, `H = 0` at all times and the resolved entropy is `ln |block|`. All of it is resolution. For a general `μ₀`, `H(μ₀)` is prior ignorance; it is conserved, and finite resolution does not explain it.
- **A caution.** `Π` spreads mass evenly inside each block. The entropy of the *block law* itself can only fall: `ln 4 → ln 2` for four equal states in two blocks. The brief's formula needs the first reading.

**Bridge to P11 (proved, checked).** Let `π` give block masses and `Φ_macro = πΦs`, with `s` the even lift. Then `Rμ = πΦμ - Φ_macro πμ = πΦ(μ - Πμ)`, and

    ‖Rμ‖₁ ≤ ‖μ - Πμ‖₁ ≤ √(2D(μ‖Πμ)).

`Φ_macro` is stochastic, so it is a contraction, which P11's telescope requires (`PhysicsRetrodictionS1.lean:569`, `:592`). Therefore

    ‖πΦ^Tμ₀ - Φ_macro^T πμ₀‖₁ ≤ Σ_{t<T} √(2[H(Πμ_t) - H(μ₀)]).

The hidden entropy bounds the error of the coarse law. If it stays zero, the coarse law is exact.

**Bridge to V17 (proved, checked `[current]`).** Take nine states `(b,k)` with `b, k ∈ ℤ/3`; states with `k = 0,1` move to `b+1`, states with `k = 2` to `b-1`. This is a permutation and preserves the uniform measure. Its block flows are `2/9` forwards and `1/9` backwards: V17's driven ring (`Examples.lean:53`) scaled by `1/3`. **Fine equilibrium does not imply coarse detailed balance.** A sufficient condition is a time reversal that maps every block to itself.

V17's `dissipation` is zero iff balance holds (`Current.lean:119`), and balance holds iff all cycle products agree (`Markov.lean:130`). It is a *lower bound* for entropy production (`Entropy.lean:118`), strict when a current flows (`:125`). Here it is `2/9` against `(ln 2)/3`.

### Layer 2. The arrow of time is not in the equilibrium principle

**Theorem 3.2 (proved, checked `[arrow]`).** Let `μ₀ = Πμ₀`.
1. For every permutation `Ψ`, `H(ΠΨμ₀) ≥ H(μ₀)`. This includes `Φ^t` and `Φ^{-t}`.
2. If a reversal `J` with `JΦJ⁻¹ = Φ⁻¹` permutes blocks of equal size and fixes `μ₀`, then `H(Πμ_t) = H(Πμ_{-t})` for all `t`.
3. On a finite space `t ↦ H(Πμ_t)` is periodic. If it is monotone, it is constant.

*Proof.* (1) Theorem 3.1. (2) `J` commutes with `Π` and preserves `H`. (3) `Φ` has finite order. ∎

Example: the cat map on `(ℤ/15)²` with 3×3 cells. Resolved entropy is the same forwards and backwards at every step, rises at once, and returns to its starting value at `t = 20`.

**What does give an arrow.** Average again after every step: `μ_{t+1} = ΠΦμ_t`. Then `H(μ_{t+1}) - H(μ_t) = D(Φμ_t‖ΠΦμ_t) ≥ 0`. The gain equals the information discarded. The same holds with `Φ⁻¹`, so even here the direction lies in the order of "evolve, then forget".

**Exact memory identity (proved by induction, checked).** With `U = Φ` and `Q = 1 - Π`:

    ΠU^{t+1} = Σ_{s=0}^{t} [ΠU(QU)^sΠ] U^{t-s} + ΠU(QU)^t Q.

The `s = 0` term is `Φ_macro`. The rest is memory, and the last term is the initial hidden part, which vanishes for a resolved start. P11's defect is `R = ΠUQ`; if it is zero, all memory vanishes.

**Bedrock.** A strict arrow needs one of two inputs: a special initial state, or a repeated loss of hidden information. Two equilibria, the transcript's proposal in §9, do not replace either.

### Layer 3. Forces

**Theorem 3.3 (proved, checked `[generic]`).** Let `ẋ = M(x)∇S` with `M` symmetric and `M ⪰ 0`.
1. `Ṡ = ∇S·M∇S ≥ 0`, and every periodic orbit is a rest point.
2. At a critical point of `S` the linearisation `M Hess S` has real spectrum.

So no such flow is an oscillator, for any `S` and `M`. *Proof of (2).* `KKᵀH` and `KᵀHK` have the same characteristic polynomial, and the second is symmetric. ∎

V17 has the discrete versions: `no_periodic_orbit` (`Flow.lean:248`) and `turn_is_not_a_flow` (`Examples.lean:135`).

**The positive sign is what matters.** With the indefinite `M = diag(1,-1)` and `S = xp`, the oscillator *is* `M∇S`. The obstruction comes from positivity and not from symmetry.

**GENERIC.** Let `ẋ = L∇E + M∇S` with `L` skew, `M ⪰ 0`, `L∇S = 0` and `M∇E = 0`. Then `Ė = 0` and `Ṡ ≥ 0`. A maximum of `S` at fixed `E` with `∇S = b∇E`, `b ≠ 0`, is a rest point. The converse information is missing: the equilibrium does not determine `L`. V17's ring shows it, since the same uniform state is stationary with current `0` or `1/3`.

| Force | From equilibrium alone? |
|---|---|
| Relaxation, diffusion, friction | Yes: the `M` part |
| A potential force `T∇S(q)` as a function of position | Yes, but motion under it, `q̇ = p/m, ṗ = T∇S`, needs `L` |
| Inertia, oscillation | No. `L` is a separate input |
| Magnetic force `v × B` | No. It does no work and is no gradient in `q`; it is part of `L` |
| Quantum potential `Q` | `Q` is the variation of the Fisher term `(ħ²/8m)∫|∇ρ|²/ρ` (checked). The motion again needs the skew pairing of `ρ` and `θ` |

**Three extended principles that do give conservative dynamics:**
- **Stationary action.** `mẍ = -U'(x)` is the rest shape of an elastic string in the potential `-U`. It is stationary but not always minimal: for the oscillator on `[0,T]` the second variation on `sin(πt/T)` is `(T/2)((π/T)² - ω²)`, negative once `T > π/ω`. Equilibrium becomes stationarity, as in Theorem 1.4.
- **Madelung.** `ρ_t = δE/δθ`, `θ_t = -δE/δρ` with the Fisher term in `E`. The same functionals with a symmetric operator give diffusion.
- **Maximum path entropy.** If the reference measure and all constraints are symmetric under time reversal, the maximiser is unique by strict concavity, hence symmetric, hence reversible. A steady current appears only if a time-odd quantity is constrained.

### Layer 4. Squarefree numbers, sampling, double slit, winding

**Squarefree flow.** Let `𝒜` be the set of 0–1 sequences whose support misses a residue class mod `p²` for every prime `p`. Sarnak (*Three Lectures*, Theorem 8) shows that `𝒜` is the orbit closure of `μ²`.

**Theorem 3.4 (known; proof included).** `h_top = (6/π²) ln 2`.

*Proof.* *Lower bound:* subsets of admissible sets are admissible, and `{1..N}` contains `(6/π²)N + o(N)` squarefree numbers, so there are at least `2^{(6/π²)N+o(N)}` words. *Upper bound:* fix `z` and choose a missed class mod `p²` for each `p ≤ z`. There are finitely many choices, and each leaves a set of size `N∏_{p≤z}(1-p⁻²) + O_z(1)`. Let `z → ∞`. ∎

| Entropy | Value | Source |
|---|---|---|
| Topological | `(6/π²) ln 2` | Sarnak Thm 8; Peckner arXiv:1205.2905 |
| Kolmogorov–Sinai, for the measure that `μ²(n)` samples | `0` | Sarnak Thm 9; Cellarosi–Sinai arXiv:1112.4691, Corollary |
| Of the unique measure of maximal entropy | `(6/π²) ln 2` | Peckner Thm 1.1 |

The transcript's value is right and its reading is wrong. It calls the flow "completely deterministic", but in this subject a flow is *deterministic* when its topological entropy is zero, and Sarnak's Proposition 2 says that `μ²` is **not** deterministic. The sequence `μ²(n)` itself is typical for a measure of zero entropy. The positive entropy counts sequences in its orbit closure, which another measure sees. The transcript's citation arXiv:1305.4361 is by el Abdalaoui and Disertori; it re-proves an orthogonality theorem that it attributes to Cellarosi–Sinai.

**Sampling.** Aliasing shows that finite sampling can make motion look discrete. It does not show that discreteness is only apparent.

**Double slit, against `expedition-double-slit-continuum`:**
- **Route A** (linear, stochastic) keeps `I_ABC = 0`, as for Regime I with a linear bath. A purely local classical model is limited to CHSH `≤ 2` (`verify_classical_ensemble_bound`, `double_slit_continuum_observer.py:499`; report §1).
- **Route B** (the nonlinear action) is not linear in `φ`: `-Tr ln(I+αM) = -αTr M + ½α²Tr M² + …`, whose next term is quadratic in the density. This has the form of Regime III-B. That regime's quartic model gives `I_ABC = 36η` and `κ₃ = 12η/(1+η)` at three unit amplitudes (cross-checked with the repo's own function, `:771`) and depends on intensity. The map from `α` to `η` is not derived.
- Route B's two key claims are unproved: that averaging over initial phases restores the Born rule, and that it prevents signalling. The CHSH bound does not decide the matter, since Route B gives up independence of the settings.

**Theorem 3.5 (proved, checked `[madelung]`). Integer winding is an extra condition.** The hydrodynamic action depends on `θ` only through `dθ`, and variations of `θ` are single-valued, so its equations hold for any winding. In the plane, `u = sin(kr)/√r` with winding `½` is an exact solution. Quantisation needs the statement that `dθ/2πħ` has integer periods, or that `φ` is a function.

*Typed bridge.* On a ring, single-valued functions on the double cover split into integer and half-integer windings. This is the splitting into `χ = +1` and `χ = -1` of the repo's signed two-lift (`double_slit_continuum_observer.py:442`), checked for rings of 3, 4 and 5.

### False-bedrock sieve

T1: error or bug. T2: change of basis, metric or ansatz. T3: dual or inverse view. T4: certificate that the obstruction is real.

| Obstruction | T1 | T2 | T3 | T4 | Result |
|---|---|---|---|---|---|
| Leftover `Tr X` | **Yes**: sign slip against GfE (50) | Redefinitions fail (1.2) | It is twice a Gaussian relative entropy (1.3) | Divergence and Einstein–Hilbert exclude each other (1.4) | False bedrock; 1.4 lies beneath |
| Local Λ variation | **Yes**: prescription omitted | — | Volume as a divergence `∂τ` | — | False bedrock |
| `det > 0` as domain | Yes: wrong object, `det g < 0` | Riemannian: enough on connected regions; Lorentzian: not | Fenchel dual finds the cone (1.8) | Determinant-1 path from `I` to `-I` (1.9) | **Bedrock** in Lorentzian signature |
| `κ₋ = 0` forced | Double root contradicts the cited paper | A regular conformal factor leaves `κ₋` unchanged | Reverse: impose it, then order ≥ 3 | Kerr is an exact solution (1.13) | **Refuted** in the 4×4 model |
| Growing vacuum mode | No: two methods agree | Any sign of `β` | `(g,H)` form has the same solutions | Opposite-sign masses (1.14) | **Bedrock** unless `β` is perturbative or the weights change |
| Arrow of time | No | Changing `Π` keeps the symmetry | Reversal gives the same curve | Theorem 3.2 | **Bedrock**: needs an initial condition or repeated forgetting |
| Conservative forces | No | Indefinite `M` removes the obstruction | String picture, imaginary time | Theorem 3.3 for `M ⪰ 0` | **Bedrock** for true gradient flows; `L` is an input |
| Winding quantisation | No | Any real winding is stationary | Double cover gives half-integers | Theorem 3.5 | **Bedrock**: a condition on `φ`, not an equation |

### The thesis after the peel

> At finite resolution, entropy growth is exactly the information hidden below the resolution. Equilibrium fixes where a system can rest and, with a positive operator, how it relaxes. It does not fix a direction of time, the reversible part of the motion, or the winding of a phase. Those are an initial condition, a skew operator and an integrality condition.

---

## Part 4. Handoff

### Bare-operator table (Stage A → Stage B)

| Objects | Hypotheses | Identity or obstruction | Where |
|---|---|---|---|
| Permutation `Φ`, block average `Π`, law `μ` | Finite set | `H(ΠΦμ) - H(μ) = D(Φμ‖ΠΦμ) ≥ 0` | 3.1 |
| Nested averages `Π₂ ≤ Π₁` | — | `D(μ‖Π₂μ) = D(μ‖Π₁μ) + D(Π₁μ‖Π₂μ)` | Layer 1 |
| Block map `π`, even lift `s` | `Φ_macro = πΦs` | `‖(πΦ - Φ_macro π)μ‖₁ ≤ √(2D(μ‖Πμ))` | Layer 1 |
| `U`, projections `Π + Q = 1` | None | `ΠU^{t+1} = Σ ΠU(QU)^sΠU^{t-s} + ΠU(QU)^tQ` | Layer 2 |
| `Φ`, reversal `J` | `J` permutes equal blocks, fixes `μ₀ = Πμ₀` | Resolved entropy is even in `t`; no strict monotone | 3.2 |
| Permutation with uniform law | — | Block flows may be asymmetric: `2/9` against `1/9` | Layer 1 |
| `M ⪰ 0`, function `S` | Symmetric `M` | `M∇S` has no periodic orbit; `M Hess S` has real spectrum | 3.3 |
| `L` skew, `M ⪰ 0` | `L∇S = 0 = M∇E` | `Ė = 0`, `Ṡ ≥ 0`; `L` not determined by rest points | Layer 3 |
| Invertible `H`, any `X` | `H(I+X) = I` | `Tr(-H+I-HX) = 0`; the variant with `(H-I)X` leaves `Tr X` | 1.1 |
| `D ≥ 0 = D(0)` | Differentiable at 0 | No linear term | 1.4 |
| Self-adjoint `Y` | Definite form | Component of `{det>0}` at `I` is the positive cone | 1.9 |
| Self-adjoint `Y` | Indefinite form | Determinant-1 path from `I` to `-I` | 1.9 |
| `F(g) = -Tr ln(I - β Ric)` | `Ric = λg`, `βλ < 1` | Stationary with constant `Λ(λ)`; `λ = 0 ⇒ Λ = 0` | 1.6 |
| Same, about flat metric | `β ≠ 0` | Two extra modes with squared masses of opposite sign | 1.14 |
| `Δ₀ + sΔ₂` | `Δ₀(r₀) = 0 ≠ Δ₀'(r₀)` | Root and slope expansion; slope stays nonzero | 1.10 |
| Analytic `Δ`, `Δ(0) > 0`, zeros `r₋ < r₊` | `r₊` simple | Order of `r₋` is odd | 1.11 |
| Closed 1-form in a stationary action | Variations are exact | Periods are free | 3.5 |

### Typed bridges

| Target | Bridge | Citation |
|---|---|---|
| P11 (LPI-25) | Entropy excess bounds the commutation defect; the per-step version of the telescope is in the blueprint, §3 | `studies/physics_retrodiction_s1/PhysicsRetrodictionS1.lean:592`, `:622`, `:845` |
| V17 (`definition#57`) | Driven ring as image of a uniform permutation; zero dissipation iff balance; no gradient flow turns | `Current.lean:119`, `Markov.lean:130`, `Entropy.lean:118`, `Flow.lean:248`, `Examples.lean:53`, `:135` |
| `expedition-double-slit-continuum` | Half-integer winding as the `χ = -1` sector; the action's nonlinearity has the form of Regime III-B | `double_slit_continuum_observer.py:442`, `:771` |
| `expedition-synthesis` | Chain rule as Bregman–Pythagoras | `SYNTHESIS_REPORT.md:89` |

No bridge was found from the matrix-log action to V17 or to the double-slit package beyond these, and none is claimed.

### Lean

`LEAN4_BLUEPRINT_PR101.md` holds `Init`-only statements, proofs or proof sketches, and witnesses. **None of it has been compiled.** One trap found there: the obvious hypothesis for a rational-valued logarithm cannot be satisfied, so theorems that use it would be vacuous.

### Limits of this work

- The metric equation is derived in general, but checked by machine only for cosmological and static spherical metrics.
- Kerr's Ricci-flatness was checked at four rational points; in general it is the classical theorem.
- Theorem 2.1 is a test-field statement. No solution with `ρ ≠ 0` and back-reaction was found or excluded.
- The three-block results are the linear stability of flat space and the Kerr background facts. No rotating solution of that theory was studied.
- GfE, ΛGfE, Franzin et al., Bonanno et al., Peckner and Sarnak were read in the parts cited, not in full.

### Files

| File | Purpose |
|---|---|
| `verify_pr101_math.py`, `verify_output.txt` | 110 exact checks and their output |
| `mutation_test_pr101.py`, `mutation_output.txt` | 21 planted errors |
| `check_citations.py`, `citations_output.txt` | Line-exact citations and repo cross-checks |
| `LEAN4_BLUEPRINT_PR101.md` | Lean statements, uncompiled |
| `SHA256SUMS` | Hashes of all of the above and this report |

To reproduce, with SymPy 1.14.0 installed: `python -I -B verify_pr101_math.py` (about 10 seconds). Single sections run on their own, for example `python -I -B verify_pr101_math.py kerr linear`.
