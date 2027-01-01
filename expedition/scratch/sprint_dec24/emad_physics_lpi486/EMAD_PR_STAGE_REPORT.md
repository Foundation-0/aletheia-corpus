# Signed clocks, spherical horizons, metric mirrors and hidden currents

**Initial status — isolated checks passed. Full verification is pending.** See the final section for any subsequent build and replay results.

Base `b073039c750e2f1dab7c817eacd229f091495a7a` on `proofs/signed-clock-horizons-mirror-kernel`. All four files below are modified. No new files in Git. The unstaged diff has 380 insertions and 32 deletions. Both `git diff --check` and `git apply --cached --check ../EMAD_PR_PATCH.diff` exited 0. No commit, push or PR.

## Peer PR outline

1. Classify moving affine clock readings for either cubic sign. Retain the positive-sign classification as a corollary.
2. Normalize the horizon equation and prove the two-root, double-root and no-root cases for positive scaled mass.
3. Characterize equality with the original mirror by the constant row sum condition. Include a diagonal counterexample and a five-cycle example.
4. Factor the ambient compression. Split complex hidden coefficients into scalar, skew and symmetric traceless coordinates using transpose. Prove the five-dimensional ambient kernel and rank 59 given EightCurrent.Facts. The unit history has rank 55.

Review the sine sign, strict inequalities at the critical mass, and transpose convention. Keep the optional Witt result separate. Require successful module builds, Checks and full replay before merging.

## Verification

Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. Commands used `lean -j1 -M4096 -DwarningAsError=true` with the local dependency cache. The module builder also disables Elab.async. The patch adds zero occurrences of sorry, admit, native_decide or axiom. The initial cache contained 66 compiled modules. The first consumer attempts both stopped at missing Limits.olean before verification.

| Initial run | Exit | Seconds |
|---|---:|---:|
| ClockExact | 0 | 8.482 |
| LimitTest | 0 | 4.495 |
| MirrorTest | 0 | 3.791 |
| KernelExact | 0 | 38.296 |
| Checks.lean | 1 | 0.252 |
| --run Replay.lean | 1 | 3.155 |

These receipts come from isolated proof extracts in `.emad_verify` beside the worktree. KernelExact includes the required fields of Facts only. Early extract attempts with missing declarations or imports were corrected and rerun. The exact signatures below come from the patch. The existing classify theorem is included because its proof changed.

## Derivations/ClockProjection.lean

`Physics.ClockProjection`

```lean
theorem rational_quadrature {H : ℝ} (n : H ≠ 0) :
    X H (Real.log 2 / H) = 4/5 ∧ Y H (Real.log 2 / H) = 3/5

theorem signed_clock {H L B c a b : ℝ} (n : H ≠ 0) (motion : a ≠ 0 ∨ b ≠ 0) :
    (∀ t, Residual H L B c a b (X H t) (Y H t) = 0) ↔
      (c = 0 ∧ b = 0 ∧ H^2 = L ∧ B*a^2 = 2*L) ∨
      (c = 0 ∧ a = 0 ∧ L = -2*H^2 ∧ B*b^2 = L)

theorem sine_negative {H L B b : ℝ} (n : H ≠ 0) (h : L = -2*H^2) (k : B*b^2 = L) :
    B < 0

theorem classify {H L B c a b : ℝ} (n : H ≠ 0) (pos : 0 < B) (motion : a ≠ 0 ∨ b ≠ 0) :
    (∀ t, Residual H L B c a b (X H t) (Y H t) = 0) ↔
    c = 0 ∧ b = 0 ∧ H^2 = L ∧ B*a^2 = 2*L

```

`#print axioms`

```text
'Physics.ClockProjection.rational_quadrature' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.ClockProjection.signed_clock' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.ClockProjection.sine_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.ClockProjection.classify' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Limits.lean

`Limits.Spherical`

```lean
theorem horizon_cubic {H ρ : ℝ} (M : ℝ) (h : H ≠ 0) (p : 0 < ρ) :
    -ρ * f H M (ρ / |H|) = ρ^3 - ρ + 2*(|H| * M)

theorem horizons {H M : ℝ} (mass_pos : 0 < |H| * M) :
    let μ := |H| * M
    let s := 1 / Real.sqrt 3
    (27*μ^2 < 1 → ∃ a b : ℝ, 0 < a ∧ a < s ∧ s < b ∧ b < 1 ∧
      ∀ ρ : ℝ, 0 < ρ → (f H M (ρ / |H|) = 0 ↔ ρ = a ∨ ρ = b)) ∧
    (27*μ^2 = 1 → μ = s/3 ∧ ∀ ρ : ℝ, 0 < ρ →
      -ρ * f H M (ρ / |H|) = (ρ-s)^2 * (ρ+2*s) ∧
      (f H M (ρ / |H|) = 0 ↔ ρ = s)) ∧
    (1 < 27*μ^2 → ∀ ρ : ℝ, 0 < ρ → f H M (ρ / |H|) < 0)

```

`#print axioms`

```text
'Limits.Spherical.horizon_cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Limits.Spherical.horizons' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Derivations/Alike.lean

`Physics.Alike`

```lean
variable {d : ℕ}
def metricMirror (G : M d) (x : Index d → ℝ) : Index d → ℝ

theorem metricMirror_iff (G : M d) (unit : IsUnit G.det)
    (nz : (∑ i, (G⁻¹ *ᵥ (1 : Index d → ℝ)) i) ≠ 0) :
    metricMirror G = theta ↔ ∃ l : ℝ, G *ᵥ (1 : Index d → ℝ) = l • (1 : Index d → ℝ)

theorem anisotropic :
    let G : M 2 := Matrix.diagonal ![2,1,1,1,1]
    G.PosDef ∧ (∑ i, (G⁻¹ *ᵥ (1 : Index 2 → ℝ)) i) = 9/2 ∧ metricMirror G ≠ theta

theorem cycle_five :
    let A : M 2 := !![1,1,0,0,0; 0,1,1,0,0; 0,0,1,1,0; 0,0,0,1,1; 1,0,0,0,1]
    let G := 1 + Aᴴ * A
    G.PosDef ∧ G 0 1 ≠ G 0 2 ∧ metricMirror G = theta

```

`#print axioms`

```text
'Physics.Alike.metricMirror' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.Alike.metricMirror_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.Alike.anisotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.Alike.cycle_five' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Physics/Cascade/EightCurrent.lean

`Physics.EightCurrent`

```lean
theorem observe_K (D : Three) (r : ℂ) (z : Pair) :
    observe (K D) r z = (1-r*star r*(∑ i, z i * star (z i))) • low D

def sectors : (ℂ × (Fin 3 → ℂ) × (Fin 5 → ℂ)) ≃ₗ[ℂ] Three

theorem low_zero_iff (D : Three) : low D = 0 ↔ Dᵀ = D ∧ D.trace = 0

def silentPart : (Fin 5 → ℂ) →ₗ[ℂ] Three

theorem silentPart_iff (D : Three) :
    D ∈ LinearMap.range silentPart ↔ Dᵀ = D ∧ D.trace = 0

def ambient : Eight →ₗ[ℂ] (ℂ → Pair → Two)

theorem ambient_zero_iff (D : Three) :
    ambient (K D) = 0 ↔ Dᵀ = D ∧ D.trace = 0

theorem ambient_kernel (d : Facts) :
    LinearMap.ker ambient = LinearMap.range (invisibleMap.comp silentPart)

theorem ambient_rank (data : Facts) :
    Module.finrank ℂ (LinearMap.range history) = 55 ∧
    Module.finrank ℂ (LinearMap.ker ambient) = 5 ∧
    Module.finrank ℂ (LinearMap.range ambient) = 59

```

`#print axioms`

```text
'Physics.EightCurrent.observe_K' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.EightCurrent.sectors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.EightCurrent.low_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.EightCurrent.silentPart' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.EightCurrent.silentPart_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.EightCurrent.ambient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.EightCurrent.ambient_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.EightCurrent.ambient_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Physics.EightCurrent.ambient_rank' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Integrated verification

Build log in `emad_pr_worktree/.lake/rebuild.log`. Columns give module, elapsed seconds, peak RSS in KiB, exit code and running peak aggregate PSS in KiB.
