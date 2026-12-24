/- Reading edition
Finds a vector whose dot products with finitely many nonzero vectors are all nonzero, then
shows finitely many such product forms control ‖x‖ to the group order power.
-/

import Mathlib
import P.PureShimura.R.ReductionCellsPeakFormsAndFourierVanishing
set_option autoImplicit false

noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open Metric Filter Topology
open scoped ComplexOrder

theorem exists_vector_prod_dot_ne_zero {r : ℕ} {G : Type} [Fintype G] (w : G → Vec2 r ℂ) (hw : ∀ g, w g ≠ 0) :
    ∃ b : Vec2 r ℂ, ∏ g, b ⬝ᵥ w g ≠ 0 := by
  classical
  let Q : MvPolynomial (Fin r) ℂ := ∏ g, ∑ i, MvPolynomial.X i * MvPolynomial.C (w g i)
  have key : ∀ (g : G) (b : Vec2 r ℂ),
      MvPolynomial.eval b (∑ i, MvPolynomial.X i * MvPolynomial.C (w g i)) = b ⬝ᵥ w g := by
    intro g b
    simp [dotProduct]
  have hQe : ∀ b, MvPolynomial.eval b Q = ∏ g, b ⬝ᵥ w g := by
    intro b
    simp only [Q, map_prod, key]
  have hQ : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro g _ h
    have := congrArg (MvPolynomial.eval (star (w g))) h
    rw [key, map_zero] at this
    exact hw g (dotProduct_star_self_eq_zero.mp this)
  by_contra hcon
  push_neg at hcon
  apply hQ
  apply MvPolynomial.funext
  intro b
  rw [hQe, hcon b, map_zero]

theorem bounded_frac_span_generators2 : ProductLowerBound := by
  intro r G _ A hA
  classical
  by_cases hG : Fintype.card G = 0
  · refine ⟨{0}, 1, fun x => ?_⟩
    haveI : IsEmpty G := Fintype.card_eq_zero_iff.mp hG
    simp [hG]
  set P : Vec2 r ℂ → Vec2 r ℂ → ℂ := fun b x => ∏ g, b ⬝ᵥ A g *ᵥ x with hP
  have hPc : ∀ b, Continuous (P b) := by
    intro b
    simp only [hP]
    fun_prop
  have hNonvanish : ∀ x : Vec2 r ℂ, x ≠ 0 → ∃ b, P b x ≠ 0 := by
    intro x hx
    exact exists_vector_prod_dot_ne_zero (fun g => A g *ᵥ x) (fun g h => hx (Matrix.eq_zero_of_mulVec_eq_zero (hA g) h))
  have hSc : IsCompact (sphere (0 : Vec2 r ℂ) 1) := isCompact_sphere 0 1
  have hcov : sphere (0 : Vec2 r ℂ) 1 ⊆ ⋃ b, {x | P b x ≠ 0} := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨b, hb⟩ := hNonvanish x hx0
    exact Set.mem_iUnion.mpr ⟨b, hb⟩
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover (fun b => {x | P b x ≠ 0})
    (fun b => isOpen_ne_fun (hPc b) continuous_const) hcov
  set f : Vec2 r ℂ → ℝ := fun x => ∑ b ∈ t, ‖P b x‖ with hf
  have hfc : Continuous f := by
    simp only [hf]
    exact continuous_finset_sum _ fun b _ => (hPc b).norm
  have hfPos : ∀ u ∈ sphere (0 : Vec2 r ℂ) 1, 0 < f u := by
    intro u hu
    have := ht hu
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at this
    obtain ⟨b, hbt, hb⟩ := this
    calc (0 : ℝ) < ‖P b u‖ := norm_pos_iff.mpr hb
      _ ≤ f u := Finset.single_le_sum (f := fun b => ‖P b u‖) (fun _ _ => norm_nonneg _) hbt
  obtain ⟨m, hm, hmf⟩ : ∃ m : ℝ, 0 < m ∧ ∀ u ∈ sphere (0 : Vec2 r ℂ) 1, m ≤ f u := by
    rcases (sphere (0 : Vec2 r ℂ) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨u₀, hu0Mem, hu0Min⟩ := hSc.exists_isMinOn h hfc.continuousOn
      exact ⟨f u₀, hfPos u₀ hu0Mem, fun u hu => hu0Min hu⟩
  refine ⟨t, 1 / m, fun x => ?_⟩
  show ‖x‖ ^ Fintype.card G ≤ 1 / m * f x
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero, zero_pow hG]
    exact mul_nonneg (one_div_nonneg.mpr hm.le) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set c : ℂ := (‖x‖ : ℂ) with hcEq
  have hc : c ≠ 0 := by
    rw [hcEq]; exact_mod_cast hxn.ne'
  have hNormEq : ‖c‖ = ‖x‖ := by
    rw [hcEq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxn]
  set u := c⁻¹ • x with huEq
  have hu : u ∈ sphere (0 : Vec2 r ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, huEq, norm_smul, norm_inv, hNormEq, inv_mul_cancel₀ hxn.ne']
  have hxu : x = c • u := by
    rw [huEq, smul_inv_smul₀ hc]
  have hHomog : ∀ b, P b x = c ^ Fintype.card G * P b u := by
    intro b
    rw [hxu]
    simp only [hP, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ]
  have hfx : f x = ‖x‖ ^ Fintype.card G * f u := by
    simp only [hf, hHomog, norm_mul, norm_pow, hNormEq, Finset.mul_sum]
  rw [hfx]
  have h1 := hmf u hu
  have hk : 0 < ‖x‖ ^ Fintype.card G := pow_pos hxn _
  calc ‖x‖ ^ Fintype.card G = 1 / m * (‖x‖ ^ Fintype.card G * m) := by field_simp
    _ ≤ 1 / m * (‖x‖ ^ Fintype.card G * f u) := by gcongr

end PureShimura2.SubdataAndModularForms
