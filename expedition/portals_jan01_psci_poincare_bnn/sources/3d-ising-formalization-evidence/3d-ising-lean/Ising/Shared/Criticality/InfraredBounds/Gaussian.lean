import Ising.Shared.Criticality.InfraredBounds.Mirror
import Ising.Shared.Criticality.InfraredBounds.Reflect

/-!
# Infrared bound, stage IR-E: Gaussian domination with edge fields on the even torus

`infra_gaussDom`: on the torus `(ℤ/L)³`, `L` even, `Z(f) ≤ Z(0)` for **every** edge field `f`
(not only for gradients), where `Z(f) = Σ_σ exp (-(β/2) Σ_{xy} (σ_x - σ_y + f'_{xy})²)`.

The proof is the extremal argument of Fröhlich–Simon–Spencer in the form of Biskup's notes
(Theorem 5.6), with edge fields:

* `infra_exists_max_min_count`: on a compact set of fields, there is a maximiser of a
  continuous function with the fewest nonzero bonds.
* `infra_gaussDom_of_step` (abstract extremal argument): if every field `g` with a nonzero bond
  has two fields `g₁`, `g₂` of sup norm at most `‖g‖` with `Z(g)² ≤ Z(g₁) Z(g₂)` and
  `N(g₁) + N(g₂) < 2 N(g)`, then `Z(f) ≤ Z(0)` for every `f`. (Maximise `Z` over the sup-norm
  ball of radius `‖f‖`; a maximiser with the fewest nonzero bonds has none.)
* `infra_torus_step`: the step on the torus — translate a nonzero bond onto the crossing plane
  `x_i = m - 1/2` and reflect (`infraZ_sq_le_mirror`, `infraCount_mirror_add_le`).
-/

open Metric

namespace Ising3D

noncomputable section

/-- On a nonempty compact set `K` of fields there is a maximiser of a continuous function `Z`
which has the least value of `N` among the maximisers. -/
theorem infra_exists_max_min_count {V : Type*} [Fintype V] (K : Set (V → V → ℝ))
    (hK : IsCompact K) (hne : K.Nonempty) (Z : (V → V → ℝ) → ℝ) (hZ : Continuous Z)
    (N : (V → V → ℝ) → ℕ) :
    ∃ g ∈ K, (∀ g' ∈ K, Z g' ≤ Z g) ∧
      ∀ g' ∈ K, (∀ g'' ∈ K, Z g'' ≤ Z g') → N g ≤ N g' := by
  obtain ⟨g₀, hg₀, hmax⟩ := hK.exists_isMaxOn hne hZ.continuousOn
  have hex : ∃ n, ∃ g ∈ K, (∀ g' ∈ K, Z g' ≤ Z g) ∧ N g = n :=
    ⟨N g₀, g₀, hg₀, fun g' hg' ↦ hmax hg', rfl⟩
  classical
  obtain ⟨g, hg, hgmax, hgN⟩ := Nat.find_spec hex
  refine ⟨g, hg, hgmax, fun g' hg' hg'max ↦ ?_⟩
  rw [hgN]
  exact Nat.find_min' hex ⟨g', hg', hg'max, rfl⟩

/-- **The extremal argument for Gaussian domination**, abstractly. Suppose that every edge
field `g` with at least one nonzero bond has two fields `g₁`, `g₂` with `‖g₁‖, ‖g₂‖ ≤ ‖g‖`,
`Z(g)² ≤ Z(g₁) Z(g₂)` and `N(g₁) + N(g₂) < 2 N(g)`. Then `Z(f) ≤ Z(0)` for every field `f`.

Proof: let `g` maximise `Z` on the closed sup-norm ball of radius `‖f‖`, with the fewest
nonzero bonds among the maximisers. If `N(g) > 0`, then `g₁`, `g₂` lie in the ball, so
`Z(g)² ≤ Z(g₁) Z(g₂) ≤ Z(g₁) Z(g)` makes `g₁` (and likewise `g₂`) a maximiser, whence
`2 N(g) ≤ N(g₁) + N(g₂) < 2 N(g)`. So `N(g) = 0` and `Z(f) ≤ Z(g) = Z(0)`. -/
theorem infra_gaussDom_of_step {V : Type*} [DecidableEq V] [Fintype V] (Vs : Finset V)
    (E : Finset (Sym2 V)) (β : ℝ)
    (hstep : ∀ g : V → V → ℝ, infraCount E g ≠ 0 → ∃ g₁ g₂ : V → V → ℝ,
      ‖g₁‖ ≤ ‖g‖ ∧ ‖g₂‖ ≤ ‖g‖ ∧ infraZ Vs E β g ^ 2 ≤ infraZ Vs E β g₁ * infraZ Vs E β g₂ ∧
        infraCount E g₁ + infraCount E g₂ < 2 * infraCount E g)
    (f : V → V → ℝ) : infraZ Vs E β f ≤ infraZ Vs E β 0 := by
  have hfK : f ∈ closedBall (0 : V → V → ℝ) ‖f‖ := by
    rw [mem_closedBall_zero_iff]
  obtain ⟨g, hgK, hgmax, hgmin⟩ := infra_exists_max_min_count (closedBall 0 ‖f‖)
    (isCompact_closedBall _ _) ⟨f, hfK⟩ (infraZ Vs E β) (infraZ_continuous Vs E β)
    (infraCount E)
  have hfg := hgmax f hfK
  by_cases h0 : infraCount E g = 0
  · rwa [infraZ_eq_zero_field_of_count Vs E β g h0] at hfg
  · exfalso
    obtain ⟨g₁, g₂, h1, h2, hsq, hlt⟩ := hstep g h0
    rw [mem_closedBall_zero_iff] at hgK
    have hg1K : g₁ ∈ closedBall (0 : V → V → ℝ) ‖f‖ := by
      rw [mem_closedBall_zero_iff]
      exact h1.trans hgK
    have hg2K : g₂ ∈ closedBall (0 : V → V → ℝ) ‖f‖ := by
      rw [mem_closedBall_zero_iff]
      exact h2.trans hgK
    have hZ := infraZ_pos Vs E β g
    have hm1 := hgmax g₁ hg1K
    have hm2 := hgmax g₂ hg2K
    have hge1 : infraZ Vs E β g ≤ infraZ Vs E β g₁ := by
      have : infraZ Vs E β g * infraZ Vs E β g ≤ infraZ Vs E β g₁ * infraZ Vs E β g :=
        calc infraZ Vs E β g * infraZ Vs E β g = infraZ Vs E β g ^ 2 := (sq _).symm
          _ ≤ infraZ Vs E β g₁ * infraZ Vs E β g₂ := hsq
          _ ≤ infraZ Vs E β g₁ * infraZ Vs E β g :=
            mul_le_mul_of_nonneg_left hm2 (infraZ_pos Vs E β g₁).le
      exact le_of_mul_le_mul_right this hZ
    have hge2 : infraZ Vs E β g ≤ infraZ Vs E β g₂ := by
      have : infraZ Vs E β g * infraZ Vs E β g ≤ infraZ Vs E β g * infraZ Vs E β g₂ :=
        calc infraZ Vs E β g * infraZ Vs E β g = infraZ Vs E β g ^ 2 := (sq _).symm
          _ ≤ infraZ Vs E β g₁ * infraZ Vs E β g₂ := hsq
          _ ≤ infraZ Vs E β g * infraZ Vs E β g₂ :=
            mul_le_mul_of_nonneg_right hm1 (infraZ_pos Vs E β g₂).le
      exact le_of_mul_le_mul_left this hZ
    have hc1 := hgmin g₁ hg1K fun g' hg' ↦ (hgmax g' hg').trans hge1
    have hc2 := hgmin g₂ hg2K fun g' hg' ↦ (hgmax g' hg').trans hge2
    omega

/-- **The reflection step on the torus.** An edge field `g` on the torus `(ℤ/2m)³` with a
nonzero bond `s(x, x + e_i)` is translated so that this bond becomes the crossing bond
`s(y, θ y)`, `y_i = m - 1`, of the reflection `θ = infraRefl (2m) i`; the two reflected fields
of the translate have sup norm at most `‖g‖`, satisfy `Z(g)² ≤ Z(g₁) Z(g₂)`, and together have
fewer than `2 N(g)` nonzero bonds. -/
theorem infra_torus_step (m : ℕ) [NeZero m] {β : ℝ} (hβ : 0 ≤ β)
    (g : InfraSite (2 * m) → InfraSite (2 * m) → ℝ)
    (hg : infraCount (infraEdges (2 * m)) g ≠ 0) :
    ∃ g₁ g₂ : InfraSite (2 * m) → InfraSite (2 * m) → ℝ, ‖g₁‖ ≤ ‖g‖ ∧ ‖g₂‖ ≤ ‖g‖ ∧
      infraZ Finset.univ (infraEdges (2 * m)) β g ^ 2 ≤
        infraZ Finset.univ (infraEdges (2 * m)) β g₁ *
          infraZ Finset.univ (infraEdges (2 * m)) β g₂ ∧
      infraCount (infraEdges (2 * m)) g₁ + infraCount (infraEdges (2 * m)) g₂ <
        2 * infraCount (infraEdges (2 * m)) g := by
  have hm := NeZero.ne m
  -- a bond with nonzero field
  obtain ⟨e, he⟩ := Finset.card_ne_zero.1 hg
  rw [Finset.mem_filter] at he
  obtain ⟨⟨x, i⟩, -, rfl⟩ := Finset.mem_image.1 he.1
  have hq : infraQuad g s(x, x + infraUnit (2 * m) i) ≠ 0 := he.2
  -- the translation
  set y : InfraSite (2 * m) := Function.update x i ((m - 1 : ℕ) : ZMod (2 * m)) with hy
  have hval : (y i).val = m - 1 := by
    rw [hy, Function.update_self, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hyc : y + (x - y) = x := by abel
  have hyc' : y + infraUnit (2 * m) i + (x - y) = x + infraUnit (2 * m) i := by abel
  have hyC : y ∈ infraCross m i := (infraCross_mem_iff m).2 (Or.inr hval)
  have hθy : infraRefl (2 * m) i y = y + infraUnit (2 * m) i := infraRefl_of_val_eq m i hval
  have hθ := infraRefl_involutive (2 * m) i
  have hLh := infraRefl_notMem_infraHalf m i
  have hEL := infraHalfEdges_mem m i
  have hC := infraCross_subset m i
  refine ⟨infraMirrorPlus (infraRefl (2 * m) i) (infraHalf m i)
      (fun a b ↦ g (a + (x - y)) (b + (x - y))),
    infraMirrorMinus (infraRefl (2 * m) i) (infraHalf m i)
      (fun a b ↦ g (a + (x - y)) (b + (x - y))),
    (infraMirrorPlus_norm_le _ _ _).trans (infra_translate_norm_le (2 * m) (x - y) g),
    (infraMirrorMinus_norm_le _ _ _).trans (infra_translate_norm_le (2 * m) (x - y) g), ?_, ?_⟩
  · have h := infraZ_sq_le_mirror (infraRefl (2 * m) i) hθ (infraHalf m i) hLh
      (infraHalfEdges m i) hEL (infraCross m i) hC hβ
      (fun a b ↦ g (a + (x - y)) (b + (x - y)))
    rw [infraHalf_union_image, ← infraEdges_mirror] at h
    rwa [infraZ_translate (2 * m) β (x - y) g] at h
  · have hq' : infraQuad (fun a b ↦ g (a + (x - y)) (b + (x - y)))
        s(y, infraRefl (2 * m) i y) ≠ 0 := by
      rw [hθy, infraQuad_mk, hyc, hyc']
      exact hq
    have h := infraCount_mirror_add_le hθ hLh hEL hC
      (fun a b ↦ g (a + (x - y)) (b + (x - y))) hyC hq'
    rw [← infraEdges_mirror, infraCount_translate (2 * m) (x - y) g] at h
    omega

/-- **Gaussian domination with edge fields** (IR-E). On the torus `(ℤ/L)³` with `L` even and
coupling `β ≥ 0`, for every edge field `f`,
`Σ_σ exp (-(β/2) Σ_{xy} (σ_x - σ_y + f'_{xy})²) ≤ Σ_σ exp (-(β/2) Σ_{xy} (σ_x - σ_y)²)`. -/
theorem infra_gaussDom (L : ℕ) [NeZero L] (hL : 2 ∣ L) {β : ℝ} (hβ : 0 ≤ β)
    (f : InfraSite L → InfraSite L → ℝ) :
    infraZ Finset.univ (infraEdges L) β f ≤ infraZ Finset.univ (infraEdges L) β 0 := by
  obtain ⟨m, rfl⟩ := hL
  have : NeZero m := ⟨by
    rintro rfl
    exact NeZero.ne (2 * 0) rfl⟩
  exact infra_gaussDom_of_step Finset.univ (infraEdges (2 * m)) β
    (fun g hg ↦ infra_torus_step m hβ g hg) f

end

end Ising3D
