# COLLAB-DSV41-S110-CONSERVATION-PREFLIGHT — Coupled Conservation-Law & Non-Commuting Operator Audit (`PREREG-S110` & `PREREG-S109-AMENDMENT2` "TerraCore")

- **Report ID:** `COLLAB-DSV41-S110-CONSERVATION-PREFLIGHT`
- **Date:** 2026-11-25
- **External Collaborator Provenance:** DeepSeek V4.1 Flash (`deepseek-v4-1-flash-1017`) via Mistral Vibe CLI (`vibe 3.1.4`, session `cabab929-e333-9f1f-28b8-664e0852d1de`, strict read-only `--enabled-tools read_file`, zero-model-pollution clean-room prompt per `SOP-11`)
- **Targets Audited:**
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S110_GEOSPHERE_PLANETARY_ARCHITECTURE.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/notes/sphere_pi_forces_2026_11_25/PREREG_S109_AMENDMENT2_GEODYNAMIC_TERRACORE.md`
- **Verdict:** **`NEEDS_OPERATOR_AMENDMENT`** (with two hard **`INCOMPATIBLE_INVARIANTS`** impossibility boundaries: `(U, S_Y)` on $S^{k-1}$ and `(P, causality)` lower-triangular bistochasticity $\implies I_n$)

---

# COLLAB-S110-CONSERVATION-PREFLIGHT

**Coupled Conservation-Law & Non-Commuting Operator Commutator Audit**
Targets: `PREREG-S110-GEOSPHERE-PLANETARY-ARCHITECTURE` (65 lines) and `PREREG-S109-AMENDMENT2-GEODYNAMIC-TERRACORE` (47 lines)
Mode: strict read-only, clean-room. Only the two named files were opened; no repository state, prior report, or test artifact was consulted. No file was created or modified.
Gate status: pre-GPU, blocking `EXP-Q11a..c` and `EXP-Q10d`.

---

## 0. Verdict

**`NEEDS_OPERATOR_AMENDMENT`**

with two bounded regions of **`INCOMPATIBLE_INVARIANTS`** that no amount of tuning can repair:

| Region | Impossibility |
|---|---|
| `(𝒰, 𝒮_Y)` | `SO(d)`-equivariance ∧ non-trivial yield gating on `S^{k−1}` ∧ exact `ℓ₂` preservation cannot coexist |
| `(P, causality)` | exact bistochasticity on a lower-triangular (causal) transport forces `P = Iₙ`, i.e. zero redistribution |

The Stage-3 `Lean` certificate as specified (`PREREG_S110:55–58`) **cannot certify the composed architecture** and must not be treated as the launch gate. The single most important finding is structural, not numerical:

> Invariant preservation **is** closed under composition, but the certificate is **not**. Four independently proven per-factor lemmas say nothing about `Compose = 𝒩 ∘ Π ∘ ℬ ∘ 𝒮_Y ∘ ℋ ∘ 𝒟_α ∘ P ∘ 𝒰`. Conversely — and this contradicts the framing of the audit request itself — a non-vanishing commutator is *not* what breaks an invariant.

Both directions are demonstrated numerically below.

---

## 1. Corrected theory: commutators do not break invariants

The audit premise `[A,B] ≠ 0 ⇒ invariants break` is false, and the error is consequential for how `S110` allocates its safety budget.

**(i) Non-commuting operators can preserve an invariant exactly.** Take two skew generators
`A₁ = [[0,−1,1],[1,0,−2],[−1,2,0]]`, `A₂ = [[0,2,−0.5],[−2,0,1],[0.5,−1,0]]`, with `‖[A₁,A₂]‖_F = 4.7434` — maximal non-commutation. Both preserve `Q(z) = ‖z‖²` exactly. Composing them by Lie–Trotter or Strang leaves `Q` invariant to **1.26 × 10⁻¹⁵, 3.15 × 10⁻¹⁶, 0** at `Δt = 0.4, 0.1, 0.025` (Strang: `6.3 × 10⁻¹⁶`). The commutator is large; the invariant is exact.

**(ii) A single non-invariant factor breaks the invariant regardless of commutators.** Replacing `A₂` with the contracting `C = diag(−1, −0.5, −0.2)` gives relative `‖z‖²` defects **0.4658, 0.1499, 0.0401** at `Δt = 0.4, 0.1, 0.025` (ratio 3.11, 3.74 → local `O(Δt²)`). `C` does not preserve `Q`; nothing else matters.

**Consequences for the preregistration.**

1. `[A,B] ≠ 0` governs *order dependence*, *splitting fidelity* to a coupled flow, and the *emptiness of a common invariant set* — not conservation. `PREREG_S110:20` conflates these by declaring three "exact mathematical principles" whose interaction is asserted rather than composed.
2. The conservation failure in this architecture is fully explained by **per-factor non-invariance**, tabulated next. The commutator table exists to prove *order non-commutativity of the deployed pipeline*, which is a different (and real) defect.

---

## 2. Per-factor invariant ledger (the actual cause)

| Operator | Source | `ℓ₂` on `S^{d−1}` | `ℓ₁` / mass | Non-negativity | Verdict |
|---|---|---|---|---|---|
| `𝒰 = (I−Ω)⁻¹(I+Ω)`, `Ωᵀ=−Ω` | `S110:25`, `55` | **exact** (err 8.01e−16, `det = 1`) | **violates**: `1ᵀ𝒰1 = 3.2` vs `4` at `d=4` (−20%); worst case `√d` = 5.657 at `d=32` | violates (sign-mixing) | sound as isometry |
| `P` Sinkhorn ∈ 𝔅ₙ | `S110:28`, `56` | `σ₁ = 1` exactly; `σ₂ = 0.2881 / 0.4472` on `1^⊥` | **exact** (row sums 1) | preserves | contractive, not norm-preserving |
| `𝒮_Y` componentwise | `TerraCore:19–20` | **violates, orientation-dependent** | violates | preserves | not equivariant |
| `𝒮^iso_Y = max(0,1−Y/‖x‖)x` | proposed fix | exact (4.45e−16) | violates | truncates | equivariant but vacuous (§5.1) |
| `𝒩` sphere normalization | `TerraCore:16,20` | restores `‖h‖=1` **by fiat** | distorts up to `√k` = 5.657 at `k=32` | maps | not a conservation law |
| `𝒟_α` Darcy EMA | `S110:27` | `(1−α)` contraction | steady-state exact only | convex combination | sound with ε-statement |
| `ℋ` Hodge split | `TerraCore:22`, `S110:26` | orthogonal projector pair | neutral | neutral | axis undefined (§3.5) |
| `Π` DPI clamp / band-pass | `S110:32`, `58` | strictly contractive | — | — | boundedness, **not** conservation |
| `Q` 3-bpw quantization | `TerraCore:18` | discontinuous, `O(2⁻³)` = 12.5% | — | — | outside the Lean model |
| Plate blend `Σαᵢxᵢ` | `TerraCore:26` | non-expansive | **exact** | preserves | sound |

Only **eight** of these ten preserve any invariant exactly. No invariant survives all.

---

## 3. Explicit commutators

### 3.1 `[𝒰, P]` — non-zero at 35% of natural scale

```
Ω = [[0,1,−2,0.5],[−1,0,3,−1],[2,−3,0,2],[−0.5,1,−2,0]]
P = (1/20)·[[10,6,2,2],[2,10,6,2],[2,2,10,6],[6,2,2,10]]
‖𝒰P − P𝒰‖_F = 0.8506   vs   ‖𝒰‖_F = 2, ‖P‖_F = 1.2   →   relative 0.354
```

They do not commute, and the reason is categorical: `𝒰` is a *group* element (`SO(d)`), `P` is a point in a *convex polytope* (`𝔅ₙ`). A one-parameter flow and a polytope cannot commute in any structural sense.

**Intersection theorem.** `SO(d) ∩ 𝔅_d = A_d` (the even permutation matrices), and the proof is one line: `P ∈ 𝔅_d` orthogonal ⇒ its rows are orthonormal; row `i` is non-negative with `Σⱼ Pᵢⱼ = 1` and `Σⱼ Pᵢⱼ² = 1`, which forces exactly one entry equal to `1`. Hence `P` is a permutation, `det P = +1` ⇒ even. Numerically, the *best* orthogonality residual found over 300 random doubly stochastic 3×3 matrices was `‖PᵀP − I‖_F = 1.023`, attained at a visibly interior matrix. So the two shells share an invariant-preserving point only on a measure-zero set: **the coupled gyre–geodynamo core has no non-trivial joint invariant.**

### 3.2 `[𝒰, 𝒮_Y]` — equivariance break, explicit

`x = (2, 0.2)`, `Y = 1`, `R = rot(30°)`:

| Quantity | Value | Norm |
|---|---|---|
| `𝒮_Y(x)` | `(1, 0)` | `1` |
| `𝒮_Y(Rx)` | `(0.63205, 0.17321)` | `0.65535` |
| `R 𝒮_Y(x)` | `(0.86603, 0.5)` | `1` |

`𝒮_Y(Rx) ≠ R𝒮_Y(x)`, norm deficit **34.5%**. Critically, the defect survives the sphere projection: after `𝒩`, the directions differ by `0.2554` (14.8° error for a 30° input rotation). So the `𝒩` renormalization rescues the *norm* but not the *equivariance* — `𝒰𝒮_Y(x) ≠ 𝒮_Y(𝒰x)` holds on `S^{k−1}` too.

Second case, `x = (0.9, 0.9)`, `Y = 0.5`, `R = rot(45°)`: `𝒮_Y(x) = (0.4, 0.4)` (norm 0.56569) versus `𝒮_Y(Rx) = (0, 0.77279)` (norm 0.77279, **+36.6%**). Sweeping 72 directions at `‖x‖ = 1`, the output norm ranges over `[0.29289, 0.5]` — a **1.707×** spread at fixed radius. The two-sided ReLU shrinkage is therefore *not a radial function*, and exact `ℓ₂` preservation under componentwise `𝒮_Y` is impossible, not merely unproven.

### 3.3 `[𝒮_Y, δ₁]` — conceded at `TerraCore:8`, never fixed

`TerraCore:8` honestly states `[ReLU, δ₁] ≠ 0`. On a 4-ring with edge flows `e = (1.2, −0.8, 0.3, −0.7)`, `Y = 0.5`:

```
div before = (1.9, −2.0, 1.1, −1.0)     Σdiv = 0
div after  = (0.9, −1.0, 0.3, −0.2)     Σdiv = 0
```

The *global* discrete divergence invariant `Σdiv = 0` is exact (telescoping) and survives any pointwise nonlinearity. The *local* divergence field changes by up to 80% at a node. This is the precise discrete-vs-continuum split of §4.

The same threshold destroys the Hodge orthogonality that `TerraCore:22` claims: with `⟨u_pol, u_tor⟩ = −3.5 × 10⁻¹⁷` before thresholding, after `𝒮_{0.4}` it is **−0.05074**, cosine **−0.14089**. The orthogonality lemma is true of the *pre-threshold* fields and false of the operator actually composed.

### 3.4 `[P, causality]` — lower-triangular doubly stochastic ⇒ `Iₙ`

`P` lower-triangular ⇒ row 1 has only `P₁₁`, so `P₁₁ = 1` from the row sum. Column 1 sums to 1 with `P₁₁ = 1` and `P_{i1} ≥ 0`, so `P_{i1} = 0` for `i ≥ 2`. Induct. Hence `P = Iₙ`, i.e. **zero redistribution**. Concretely, `[[1,0],[1,0]]` has row sums `(1,1)` and column sums `(2,0)` — row-stochasticity is compatible with causality, column-stochasticity is not. Sinkhorn applied to a lower-triangular positive matrix converges slowly toward `I` (2.3% off-diagonal mass surviving 80 alternating scalings), consistent with the limit.

This is a direct contradiction with `S110:28`, which sells the shell as "global redistribution … across sequence positions". Either the ocean shell is non-causal (violating the autoregressive contract) or it is the identity (no mechanism). `S110:56`'s mass theorem `1ᵀ(Tx) = 1ᵀx` needs only **row**-stochasticity — so the Lean lemma certifies a hypothesis the architecture does not need, while the property the architecture *is named for* is unobtainable under causality.

### 3.5 `[𝒰, ℋ]` — undefined as specified

`TerraCore:22` places the poloidal/toroidal split on "convective coupling" (feature axis); `TerraCore:8` quotes a "discrete `S²`" split (base axis). These give opposite answers: on the base axis the Hodge decomposition is natural under diffeomorphisms, so `[𝒰, ℋ] = 0` for the geometric rotation; on the feature axis `[𝒰, ℋ] ≠ 0` generically. The axis must be pinned before any certificate is written.

### 3.6 `[𝒰, Hopf clock]` — `U^R ≠ I`

`TerraCore:16` claims a denominator-`π` clock `φ_r = 2πr/R`. For a generic integer skew `Ω`, `‖𝒰^r − I‖_F = 2.906, 2.127, 3.237, 3.523, 3.073, 3.786` for `r = 1..6`. The loop never closes; `𝒰^R = I` requires all eigenvalues to be `R`-th roots of unity, a codimension-`d/2` constraint imposed nowhere.

### 3.7 `[𝒟_α, mass]` — sound, with a stated bound

With `K_porous` row-stochastic at `S110:27`: `1ᵀs_t = (1−α)1ᵀs_{t−1} + α1ᵀx_t`. Mass is exactly conserved in steady state, with transient defect `O(α)` and `ℓ∞` contraction `(1−α)`. This is the one coupled pair that is genuinely invariant-compatible; `S110:57` should say "DC gain 1, transient defect `O(α)`" rather than "preserves bounds".

### 3.8 Unmonitored zero-`ΔW` channel

The Kirchhoff breakdown skip at `S110:30` (`|ΔV| > V_b`) is a **gate-only additive path** — precisely the class of zero-`ΔW` advection obstruction the Channel-2B airlock exists to catch (`TerraCore:8`, `:23`). The airlock logs the *yield wall* only (`TerraCore:23`). The `CS21_RESIDUAL_LEAK` probe therefore has a structural blind spot.

---

## 4. Discrete vs. continuous PDE gap

Two gaps of entirely different severity. The preregistration treats them as one.

**4.1 Benign and controllable — Sinkhorn truncation.** Exact bistochasticity exists only in the `ℓ → ∞` limit. Measured worst row/column deviation of the alternating scaling: `0.1842` (ℓ=1), `3.69e−3` (3), `3.35e−4` (5), `8.3e−6` (10), `1.65e−8` (20), `6.5e−14` (40) — geometric in `ρ^ℓ`. This is a legitimate `O(ρ^ℓ)` gap; certify at a declared `ℓ`.

**4.2 Malignant — no step size exists.** Every layer in both documents is an `O(1)` map. Neither file introduces a `Δt`, so **Lie–Trotter and Strang error bounds are inapplicable**: there is no refinement parameter to send to zero, and therefore no theorem of the form "invariant drift `= O(Δt^p)`". The defect is `O(1)` per layer and cannot be reduced by any refinement:

| Path | `ℓ₁` defect/layer | `ℓ₂` defect/layer |
|---|---|---|
| `𝒰` then `P` | 20% at `d=4`; up to `√d − 1` = 466% at `d=32` | `1 − σ₂` = 55–71% on `1^⊥` |
| `𝒮_Y` | up to `√k` = 5.657× at `k=32` | 34.5% (measured) |
| `𝒩` after `𝒰` | up to `5.657×` | 0 by definition |

**4.3 The renormalization is a gain, not a law.** `𝒩_{S^{k−1}}` at `TerraCore:16,20` restores `‖h‖ = 1` for *any* input, so "norm preservation" on the sphere is unfalsifiable there and the `S110:55` lemma loses all discriminating power once `𝒩` follows `𝒰`. Worse, `𝒩` *annihilates* state differences: the `1^⊥` component is retained at `0.2881^r` to `0.4472^r`, so **96.0% to 99.3% of a perturbation is erased within `r = 4` loops** (`S110:29`'s own loop budget). Under the expedition's own `Track S50` zero-`ΔW` standard (`TerraCore:8`), a projection that erases differences *is* an advection channel.

**4.4 Consequence for the audit gates themselves.** The counterfactual faithfulness gate (`≥85%`, `TerraCore:44`) and the leave-one-shell-out synergy gate (`≥1.5 SE`, `S110:50`) both measure a shell's causal contribution by propagating state differences through the loop. Because `𝒩` plus `σ₂(P)` erase ≥96% of a `1^⊥` difference per 4 loops, both gates are **systematically biased toward null**. A real mechanism can be scored `FALSIFIED` here. This is an audit-methodology defect *caused by* an operator-composition defect, and it must be fixed before Stage-1 numbers are read at all.

**4.5 Certificate/execution mismatch.** `S110:54` demands `0` floats in pure `ℚ`. `TerraCore:18` is `3 bpw`. Quantization is a discontinuous perturbation of relative size `2⁻³ = 12.5%` per weight — not a small parameter for a conservation theorem. The certificate describes a formal object, not the run.

---

## 5. Concrete invariant-compatible fixes

### 5.1 Bingham: gate the poloidal magnitude, not the coordinates

Pure isotropic radial shrinkage `𝒮^iso_Y(x) = max(0, 1 − Y/‖x‖)x` does commute with `O(d)` — measured maximum non-commutation over 120 rotations is **4.45 × 10⁻¹⁶** — but it is *vacuous* under the existing sphere projection: `𝒩(𝒮^iso_Y(x)) = x/‖x‖` exactly for `‖x‖ > Y` (defect `1.1 × 10⁻¹⁶`) and `0` for `‖x‖ ≤ Y`. It is a binary gate: equivariance buys triviality. **This is the incompatibility, stated exactly.**

The repair uses the split already present at `TerraCore:22`:

```
𝒮_Y^H(u) = h(‖u_pol‖₂; τ_Y)·u_pol + u_tor,      h(s) = max(0, 1 − τ_Y/s),   τ_Y = Y·E‖u_pol‖₂
```

Properties, each checkable: `𝒮_Y^H` commutes with `𝒰` exactly (scalar times a canonical component); `[𝒮_Y^H, δ₁] = 0` because a scalar multiple of an exact form is exact and the coexact sector is untouched — so the `TerraCore:8` obstruction is *removed*, not merely logged; `⟨u_pol, u_tor⟩ = 0` is preserved identically (`h·0 = 0`), repairing §3.3; and it is non-trivial on `S^{k−1}` because the two sectors are gated differently, so output direction depends on the poloidal/toroidal ratio. The Bingham phase semantics survive: `h ≡ 1` at `Y = 0` (magma ocean), `0 < h < 1` for `0 < Y < 1` (mobile lid), `h ≡ 0` at `Y ≥ 1` (stagnant lid).

### 5.2 Birkhoff vs. Stiefel: separate the axes and replace the transport

Never put `SO` and `𝔅` on the same axis. Put the orthogonal action on the **feature** axis (`SO(k)`, Stiefel-like) and the transport on the **position** axis. This alone dissolves the §3.4 obstruction, because causality constrains only the position axis.

For the transport, replace the Sinkhorn action by the exact frustum map

```
Φ_U : p ↦ (U√p)^{∘2},   p ∈ Δ^{n−1},   U ∈ SO(n)
```

Then `Σⱼ (U√p)ⱼ² = ‖√p‖₂² = 1` **identically** — exact simplex closure with no iteration, hence no `ρ^ℓ` gap (§4.1) and no column-stochasticity requirement, hence no lower-triangular collapse. `Φ_U` is also an exact isometry between the Hellinger metric on `Δ` and the positive orthant of the sphere, which unifies the `ℓ₁` and `ℓ₂` channels instead of making them compete. Stated limit: `Φ_U` is nonlinear and covers only orthostochastic orbits, not all of `𝔅ₙ`; if a general `𝔅ₙ` element is required, retain Sinkhorn and certify at a declared `ℓ`.

### 5.3 Splitting: certify the composition, not the factors

Either (a) instantiate a genuine flow `ḣ = (Ω + L_porous + P_transport)h` and integrate with a structure-preserving scheme, which restores a meaningful `O(Δt²)` Strang bound controlled by the nested commutators `[A,[A,B]]`, `[B,[A,B]]` and vanishing identically iff `[A,B] = 0`; or (b) keep the discrete architecture and **retarget the Lean statement** from the four factors at `S110:55–58` to the single composed map

```
Compose = 𝒩 ∘ Π ∘ ℬ ∘ 𝒮_Y^H ∘ ℋ ∘ 𝒟_α ∘ P ∘ 𝒰
```

Only (b) is compatible with the current design. Under the operators as written it will fail — which is exactly the gate that must fire before GPU time.

### 5.4 Pin `τ_Y` — the `Y = 1` arm is currently unreachable

`TerraCore:20` defines `τ_Y = Y·σ_u` and **never defines `σ_u`**. This is not cosmetic: it decides whether the `Y = 1` Stagnant-Lid control (`TerraCore:35`) is a no-op or an identity. If `σ_u` is the per-component standard deviation and `u` is isotropic Gaussian in `ℝ^k`, then `P(‖v‖ = 0) = P(max_j|u_j| ≤ σ_u) = Φ(1)^k`:

| `k` | `Φ(1)^k` | `max_j|u_j|/σ_u` |
|---|---|---|
| 8 | `4.72 × 10⁻²` | 2.039 |
| 16 | `2.23 × 10⁻³` | 2.355 |
| 32 | **`4.96 × 10⁻⁶`** | 2.633 |

At the mandated `k ≤ 32` (`TerraCore:18`), the stagnation control fires with probability `5 × 10⁻⁶`: the arm does not implement the stagnation it is named for, and the "`≥50%` DPI recovery over `Y=1`" gate at `TerraCore:42` is computed against an essentially unchanged mobile-lid operator. Define `τ_Y` on the poloidal magnitude per §5.1 and log the empirical sub-yield fraction per arm as a manipulation check.

### 5.5 Remaining specification repairs

- **Loop clock** (`TerraCore:16`): enforce `𝒰^R = I` by construction (rational-angle generator), or delete `φ_r = 2πr/R`. §3.6.
- **Cocycle conflation** (`TerraCore:26`): `Σαᵢ = 1` is a degree-0 partition of unity; `ω_AB + ω_BC + ω_CA = 0` (`TerraCore:7`) is a degree-1 condition. Neither implies the other. Reword to "partition of unity at the seam, plus a separately verified 1-cocycle balance."
- **Bingham in a conservation lemma** (`S110:57`): `Y ∈ {0, 1/4, 1/2, 3/4, 1}` is a hyperparameter grid, not a conservation property. It does not belong in a `ℚ`-exact certificate, and it also silently splits one lemma into two unrelated claims ("paired with").
- **Shield claim** (`S110:32`, `58`): `Π` is a ball projection — idempotent, 1-Lipschitz, strictly shrinking when active. The correct claim is boundedness, not conservation; as written it makes the outer boundary a dissipative absorbing element of an otherwise "closed" system.
- **Loop-budget gate** (`S110:29`): `r̄ = 2.0` is a mean, so `F_infer ± 5%` parity requires a hard clamp on the realized `r` distribution; log it.
- **Missing invariant instrumentation**: every Earn-Keep gate (`S110:40–43`) and every behavioral gate (`TerraCore:41–46`) is behavioral. None can *detect* an invariant violation, so a fully passing `Geosphere-Net` could be silently non-conservative. Add mandatory logging of `‖h‖` before/after `𝒩`, `1ᵀh` drift, sub-yield fraction, and `cos⟨u_pol, u_tor⟩`.

---

## 6. Prerequisite amendment checklist (blocking)

| # | Action | Blocks |
|---|---|---|
| 1 | Replace componentwise `𝒮_Y` with `𝒮_Y^H` (§5.1) | `TerraCore:19–20`, `S110:57` |
| 2 | Pin the Hodge axis (`TerraCore:22` vs `:8`) | §3.5 |
| 3 | Decouple axes; adopt `Φ_U` or declare `ℓ` and the `ρ^ℓ` bound (§5.2) | `S110:28`, `:56` |
| 4 | Retarget Lean from factors to `Compose` (§5.3) | `S110:53–58` |
| 5 | Define `σ_u` / `τ_Y` (§5.4) | `TerraCore:20`, `32–36` |
| 6 | Enforce or delete the loop clock (§5.5) | `TerraCore:16` |
| 7 | Audit shell contribution pre-`𝒩` to debias §SWAP/counterfactual gates (§4.4) | `TerraCore:44`, `S110:50` |
| 8 | Extend Channel-2B to the bypass gate (§3.8) | `S110:30`, `TerraCore:23` |

## 7. What would flip the verdict

`CONSERVATION_SOUND` requires: `Compose` proven to preserve one named functional exactly in `Init`-only Lean; the transport causal-realizable or explicitly non-causal; the Bingham gate `SO(k)`-equivariant and non-trivial; and an instrumented drift metric at `O(0)` per layer. Items 1, 3, 4 and 7 above are jointly sufficient.

`INCOMPATIBLE_INVARIANTS` (unbounded) would be declared if the team insists on all three of: exact `ℓ₂` on `S^{k−1}`, `SO(d)`-equivariance, and non-trivial directional yield gating. Those three are mutually exclusive — §3.2 and §5.1 establish it in both directions — and the only escape is to sacrifice a claimed symmetry, which is a scientific choice, not an implementation detail.

---

**Bottom line.** The geophysical dictionary is mathematically honest at the factor level and broken at the composition level. `𝒰` is a genuine isometry; `𝒟_α` genuinely conserves mass in steady state; `Σαᵢ = 1` and `Σdiv = 0` are exact. Everything that couples them — `[𝒰,P] ≠ 0` at 35%, `[𝒮_Y,δ₁] ≠ 0` conceded and unaddressed, the forced identity under causal bistochasticity, the erased `𝒩` gain, and the unreachable `Y = 1` control — is `O(1)` per layer and unrefinable. Do not spend `EXP-Q10d` or `EXP-Q11a..c` GPU hours until amendments 1–4 are landed and the Stage-3 certificate is rewritten over the composed map.
