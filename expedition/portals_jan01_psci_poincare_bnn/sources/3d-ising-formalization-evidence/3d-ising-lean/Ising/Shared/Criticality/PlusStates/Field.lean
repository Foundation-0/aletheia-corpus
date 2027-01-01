import Ising.Shared.Criticality.BoundaryConditions.Plus

/-!
# Plus magnetization, stage 2: plus states in an extra field; plus versus free

The plus state of a finite region `Λ ⊆ ℤ³` is the nearest-neighbour model on `Λ` in the boundary
field `adcsPlusField β Λ = β · adcsNExt Λ` (all the spins outside `Λ` frozen to `+`). This file
extends the two structural facts of `AdcsPlus` to plus states that carry an additional site
field, and compares the plus-boundary and the free partition functions.

* `plusMag_field_anti` (monotonicity in the region; `β ≥ 0`, arbitrary extra field `f`):
  `⟨σ_y⟩⁺_{Λ', f} ≤ ⟨σ_y⟩⁺_{Λ, f}` for `Λ ⊆ Λ'` and `y ∈ Λ`. Removing a site `v` of the larger
  region and freezing it to `+` raises the field felt by the other sites, and magnetizations
  are monotone in the site fields (FKG, `siteField_mag_sub_link_le`).
* `plusMag_field_translate` (translation covariance; uniform extra field `c`):
  `⟨σ_{y+a}⟩⁺_{Λ+a, c} = ⟨σ_y⟩⁺_{Λ, c}`.
* `plusMag_partitionFn_eq_siteField`, `plusMag_gibbs_eq_siteField`: the free-boundary
  partition function and Gibbs state of `PhysDefs` in a field `h` are the site-field model
  with the lattice coupling and the uniform site field `h`.
* `plusMag_abs_log_sub_free_le`:
  `|log Z⁺_Λ(h) - log Z_Λ(h)| ≤ β Σ_{x ∈ Λ} adcsNExt Λ x`, a boundary term.
-/

open Finset Filter Topology

namespace Ising3D

/-! ### Plus states decrease with the region, in an extra field `f` -/

/-- One step of the monotonicity in the region. For `β ≥ 0`, an extra site field `f`, a site
`v ∉ Λ` and `y ∈ Λ`: `⟨σ_y⟩⁺_{Λ ∪ {v}, f} ≤ ⟨σ_y⟩⁺_{Λ, f}`. The state on `Λ ∪ {v}` is a convex
combination of the states on `Λ` with `σ_v = ±1`, and the one with `σ_v = +1` is the plus state
of `Λ`, which dominates the other by monotonicity in the site fields. -/
theorem plusMag_field_insert_le {β : ℝ} (hβ : 0 ≤ β) (f : Site → ℝ) {Λ : Finset Site}
    {v y : Site} (hv : v ∉ Λ) (hy : y ∈ Λ) :
    siteField_mag (insert v Λ) (siteField_latticeCoupling β)
        (adcsPlusField β (insert v Λ) + f) y ≤
      siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ + f) y := by
  have hJ : ∀ x z, 0 ≤ siteField_latticeCoupling β x z :=
    fun x z ↦ siteField_latticeCoupling_nonneg hβ x z
  have hyv : y ≠ v := fun h ↦ hv (h ▸ hy)
  have hrem := siteField_mag_removal (insert v Λ) (siteField_latticeCoupling β)
    (adcsPlusField β (insert v Λ) + f) (Finset.mem_insert_self v Λ) hyv
  rw [Finset.erase_insert hv] at hrem
  have hp0 := siteField_plusProb_pos (insert v Λ) (siteField_latticeCoupling β)
    (adcsPlusField β (insert v Λ) + f) v
  have hp1 := siteField_plusProb_lt_one (insert v Λ) (siteField_latticeCoupling β)
    (adcsPlusField β (insert v Λ) + f) v
  have hle := siteField_mag_sub_link_le Λ (siteField_latticeCoupling β) hJ
    (adcsPlusField β (insert v Λ) + f) v y
  have hcongr : siteField_mag Λ (siteField_latticeCoupling β)
      (adcsPlusField β (insert v Λ) + f + siteField_link (siteField_latticeCoupling β) v) y =
      siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ + f) y :=
    siteField_mag_congr Λ _ (fun x _ ↦ by
      have := adcsPlusField_insert β hv x
      simp only [Pi.add_apply] at this ⊢
      linarith) y
  rw [hrem, ← hcongr]
  nlinarith [mul_nonneg (sub_nonneg.2 hp1.le) (sub_nonneg.2 hle)]

/-- **Plus states decrease with the region, in any extra field.** For `β ≥ 0`, an arbitrary
extra site field `f`, regions `Λ ⊆ Λ'` and a site `y ∈ Λ`:
`⟨σ_y⟩⁺_{Λ', f} ≤ ⟨σ_y⟩⁺_{Λ, f}`, where `⟨·⟩⁺_{Λ, f}` is the nearest-neighbour model on `Λ` in
the site field `adcsPlusField β Λ + f`. For `f = 0` this is `adcs_siteField_mag_anti`. -/
theorem plusMag_field_anti {β : ℝ} (hβ : 0 ≤ β) (f : Site → ℝ) {Λ Λ' : Finset Site}
    (h : Λ ⊆ Λ') {y : Site} (hy : y ∈ Λ) :
    siteField_mag Λ' (siteField_latticeCoupling β) (adcsPlusField β Λ' + f) y ≤
      siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ + f) y := by
  have key : ∀ U : Finset Site, Disjoint U Λ →
      siteField_mag (Λ ∪ U) (siteField_latticeCoupling β) (adcsPlusField β (Λ ∪ U) + f) y ≤
        siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ + f) y := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.union_empty]
    | insert v U hvU ih =>
      intro hd
      rw [Finset.disjoint_insert_left] at hd
      have hvn : v ∉ Λ ∪ U := fun h ↦ (Finset.mem_union.1 h).elim hd.1 hvU
      rw [Finset.union_insert]
      exact (plusMag_field_insert_le hβ f hvn (Finset.mem_union_left _ hy)).trans (ih hd.2)
  have h' := key (Λ' \ Λ) Finset.sdiff_disjoint
  rwa [Finset.union_sdiff_of_subset h] at h'

/-! ### Translation covariance with a uniform extra field -/

/-- **Translation covariance of plus states in a uniform field.** For every real `β` and `c`,
`⟨σ_{y+a}⟩⁺_{Λ+a, c} = ⟨σ_y⟩⁺_{Λ, c}`: the lattice coupling, the number of outside neighbours
and the uniform field `c` are invariant under the translation by `a`. For `c = 0` this is
`adcs_siteField_mag_translate`. -/
theorem plusMag_field_translate (β c : ℝ) (Λ : Finset Site) (a y : Site) :
    siteField_mag (Λ.image (· + a)) (siteField_latticeCoupling β)
        (adcsPlusField β (Λ.image (· + a)) + fun _ ↦ c) (y + a) =
      siteField_mag Λ (siteField_latticeCoupling β) (adcsPlusField β Λ + fun _ ↦ c) y := by
  have hJ : ∀ x ∈ Λ, ∀ z ∈ Λ, siteField_latticeCoupling β (x + a) (z + a) =
      siteField_latticeCoupling β x z := by
    intro x _ z _
    unfold siteField_latticeCoupling
    have hiff : (∃ d : Fin 3, z + a = x + a + unitVec d) ↔ ∃ d : Fin 3, z = x + unitVec d :=
      exists_congr fun d ↦ by rw [add_right_comm, add_left_inj]
    simp only [hiff]
  have hg : ∀ x ∈ Λ, (adcsPlusField β (Λ.image (· + a)) + fun _ ↦ c : Site → ℝ) (x + a) =
      (adcsPlusField β Λ + fun _ ↦ c : Site → ℝ) x := by
    intro x _
    simp only [Pi.add_apply, adcsPlusField, adcsNExt_image_add]
  unfold siteField_mag
  rw [adcs_siteField_gibbs_image (· + a) (add_left_injective a) Λ (siteField_latticeCoupling β)
    (siteField_latticeCoupling β) _ _ hJ hg]
  simp only [spin_image_add]

/-! ### The free partition function in a field, in site-field form -/

/-- The Boltzmann weight of the isotropic model on `Λ` with free boundary in the field `h` is
the site-field weight for the lattice coupling `siteField_latticeCoupling β` and the uniform
site field `h`: both are `exp (β Σ_{⟨x,y⟩ ⊆ Λ} σ_x σ_y + h Σ_{x ∈ Λ} σ_x)`. -/
theorem plusMag_boltzmann_eq_siteField (Λ : Finset Site) (β h : ℝ) (S : Finset Site) :
    boltzmann Λ (fun _ ↦ β) h S =
      siteField_weight Λ (siteField_latticeCoupling β) (fun _ ↦ h) S := by
  have h1 := siteField_weight_add Λ (siteField_latticeCoupling β) 0 (fun _ ↦ h) S
  rw [zero_add, siteField_latticeCoupling_weight] at h1
  rw [h1, boltzmann, boltzmann, zero_mul, add_zero, ← Real.exp_add, ← Finset.mul_sum]
  ring_nf

/-- The free-boundary partition function `Z_Λ(β, h)` of the isotropic model is the site-field
partition function for the lattice coupling and the uniform site field `h`. -/
theorem plusMag_partitionFn_eq_siteField (Λ : Finset Site) (β h : ℝ) :
    partitionFn Λ (fun _ ↦ β) h =
      siteField_partition Λ (siteField_latticeCoupling β) (fun _ ↦ h) := by
  unfold partitionFn siteField_partition
  exact Finset.sum_congr rfl fun S _ ↦ plusMag_boltzmann_eq_siteField Λ β h S

/-- The free-boundary Gibbs expectation `⟨A⟩_{Λ, β, h}` of the isotropic model is the
site-field expectation for the lattice coupling and the uniform site field `h`. -/
theorem plusMag_gibbs_eq_siteField (Λ : Finset Site) (β h : ℝ) (A : Finset Site → ℝ) :
    gibbs Λ (fun _ ↦ β) h A = siteField_gibbs Λ (siteField_latticeCoupling β) (fun _ ↦ h) A := by
  rw [gibbs, plusMag_partitionFn_eq_siteField, siteField_gibbs, siteField_sum]
  simp only [plusMag_boltzmann_eq_siteField]

/-! ### Plus versus free partition function -/

/-- **Plus versus free partition function.** For `β ≥ 0` and every field `h`,
`|log Z⁺_Λ(h) - log Z_Λ(h)| ≤ β Σ_{x ∈ Λ} adcsNExt Λ x`, where `Z⁺_Λ(h)` carries the boundary
field `adcsPlusField β Λ` in addition to `h`: the two weights of a configuration differ by the
factor `exp (Σ_x β · adcsNExt Λ x · σ_x) ∈ [e^{-b}, e^{b}]`, `b` being the right-hand side. -/
theorem plusMag_abs_log_sub_free_le {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (h : ℝ) :
    |Real.log (siteField_partition Λ (siteField_latticeCoupling β)
        (adcsPlusField β Λ + fun _ ↦ h)) -
      Real.log (siteField_partition Λ (siteField_latticeCoupling β) (fun _ ↦ h))| ≤
      β * ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) := by
  set b : ℝ := β * ∑ x ∈ Λ, (adcsNExt Λ x : ℝ) with hb
  have hB0 : ∀ x, 0 ≤ adcsPlusField β Λ x := fun x ↦ mul_nonneg hβ (Nat.cast_nonneg _)
  have hbsum : ∑ x ∈ Λ, adcsPlusField β Λ x = b := by
    rw [hb, Finset.mul_sum]; rfl
  have hw : ∀ S, siteField_weight Λ (siteField_latticeCoupling β)
      (adcsPlusField β Λ + fun _ ↦ h) S =
      Real.exp (∑ x ∈ Λ, adcsPlusField β Λ x * spin S x) *
        siteField_weight Λ (siteField_latticeCoupling β) (fun _ ↦ h) S := by
    intro S
    rw [add_comm (adcsPlusField β Λ), siteField_weight_add]
  have hlo : ∀ S, -b ≤ ∑ x ∈ Λ, adcsPlusField β Λ x * spin S x := by
    intro S
    rw [← hbsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have := abs_le.1 (siteField_abs_spin_le S x)
    nlinarith [hB0 x]
  have hhi : ∀ S, ∑ x ∈ Λ, adcsPlusField β Λ x * spin S x ≤ b := by
    intro S
    rw [← hbsum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have := abs_le.1 (siteField_abs_spin_le S x)
    nlinarith [hB0 x]
  set Zp := siteField_partition Λ (siteField_latticeCoupling β) (adcsPlusField β Λ + fun _ ↦ h)
  set Z := siteField_partition Λ (siteField_latticeCoupling β) (fun _ ↦ h)
  have hZ : 0 < Z := siteField_partition_pos _ _ _
  have hZp : 0 < Zp := siteField_partition_pos _ _ _
  have hup : Zp ≤ Real.exp b * Z := by
    simp only [Zp, Z, siteField_partition, Finset.mul_sum, hw]
    exact Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hhi S))
      (siteField_weight_pos _ _ _ _).le
  have hdown : Real.exp (-b) * Z ≤ Zp := by
    simp only [Zp, Z, siteField_partition, Finset.mul_sum, hw]
    exact Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hlo S))
      (siteField_weight_pos _ _ _ _).le
  have h1 : Real.log Zp ≤ b + Real.log Z := by
    have := Real.log_le_log hZp hup
    rwa [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at this
  have h2 : -b + Real.log Z ≤ Real.log Zp := by
    have := Real.log_le_log (by positivity) hdown
    rwa [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at this
  rw [abs_le]
  constructor <;> linarith

end Ising3D
