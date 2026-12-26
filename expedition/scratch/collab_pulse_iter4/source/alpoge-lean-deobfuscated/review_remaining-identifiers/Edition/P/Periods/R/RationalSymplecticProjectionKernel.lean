/- Reading edition
Uses nondegeneracy of the symplectic pairing to obtain a common lattice denominator and a
nonintegral rational kernel vector for a projection with proper rational image.
-/

import P.Periods.S.SymplecticProjectionsAndLatticeDenominators
import P.Periods.R.RationalSymplecticLatticesAndLabelActions

namespace PeriodLatticeRealization.ConcreteEstimates.VanishingSectionExists

open Transcendence.K Torsion5 Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {e : V (Fin g) →ₗ[ℝ] V (Fin g)}

theorem eq_zero_of_sym_eq_zero2 {z : V (Fin g)} (h : ∀ y, sym y z = 0) : z = 0 := by
  have e := h (z.2, -z.1)
  simp only [sym, neg_dotProduct, sub_neg_eq_add] at e
  have h₁ : 0 ≤ z.1 ⬝ᵥ z.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h₂ : 0 ≤ z.2 ⬝ᵥ z.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))

theorem eq_zero_of_pairing_eq_zero (he : IsSymplecticProjection Ω e) {x : V (Fin g)} (h : ∀ y, sym (e y) x = 0) : e x = 0 :=
  eq_zero_of_sym_eq_zero2 fun y => by rw [← he.adjoint]; exact h y

theorem exists_smul_not_mem_int_lattice {v : RatCharSpace (Fin g)} (hWitness : v ≠ 0) : ∃ s : ℚ, s • v ∉ intLattice (Fin g) := by
  by_contra! h
  apply hWitness
  have hRatZero : ∀ q : ℚ, (∀ s : ℚ, s * q ∈ AddSubgroup.zmultiples (1 : ℚ)) → q = 0 := fun q hq => by
    by_contra q₀
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (hq (2 * q)⁻¹)
    rw [zsmul_eq_mul, mul_one] at hz
    have : (z : ℚ) * 2 = 1 := by rw [hz]; field_simp
    have : z * 2 = 1 := by exact_mod_cast this
    omega
  ext i
  · exact hRatZero _ fun s => (h s).1 i trivial
  · exact hRatZero _ fun s => (h s).2 i trivial

theorem exists_rat_linear_of_rat_on_lattice (he : IsSymplecticProjection Ω e) {U : Submodule ℚ (RatCharSpace (Fin g))} (top : U ≠ ⊤)
    (hU : ∀ x, e x = x ↔ x ∈ Submodule.span ℝ (withTensor '' U)) :
    (∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (localShiftPoint l) = localShiftPoint l') ∧ ∃ u : RatCharSpace (Fin g), u ∉ intLattice (Fin g) ∧ e (withTensor u) = 0 := by
  classical
  have hFixU : ∀ u ∈ U, e (withTensor u) = withTensor u := fun u hu => (hU _).2 (Submodule.subset_span ⟨u, hu, rfl⟩)
  have hSymSpan : ∀ x, (∀ u ∈ U, sym (withTensor u) x = 0) → ∀ w ∈ Submodule.span ℝ (withTensor '' U), sym w x = 0 := by
    intro x hx w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, rfl⟩ := hw
      exact hx u hu
    | zero => simp [sym]
    | add a b _ _ ha hb => rw [PiIExponential.sym_add_left, ha, hb, add_zero]
    | smul t a _ ha => rw [PiIExponential.sym_smul_left, ha, mul_zero]
  have kill : ∀ x, (∀ u ∈ U, sym (withTensor u) x = 0) → e x = 0 := fun x hx =>
    eq_zero_of_pairing_eq_zero he fun y => hSymSpan x hx _ ((hU _).1 (he.idempotent y))
  let B : LinearMap.BilinForm ℚ (RatCharSpace (Fin g)) := LinearMap.mk₂ ℚ hyPolar ratSymp_add_left
    (fun c a b => by rw [ratSymp_smul_left, smul_eq_mul]) ratSymp_add_right (fun c a b => by rw [ratSymp_smul_right, smul_eq_mul])
  have hB : ∀ a b, B a b = hyPolar a b := fun _ _ => rfl
  have refl : B.IsRefl := fun a b hab => by rw [hB] at hab ⊢; rw [ratSymp_antisymm2, hab, neg_zero]
  have zero : ∀ v : RatCharSpace (Fin g), (∀ u ∈ U, hyPolar u v = 0) → e (withTensor v) = 0 := fun v hWitness =>
    kill _ fun u hu => by rw [sym_withTensor_eq_ratSymp, hWitness u hu, Rat.cast_zero]
  have hc : IsCompl U (B.orthogonal U) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx => Subtype.ext (withTensor_injective (by
        show withTensor (x : RatCharSpace (Fin g)) = withTensor 0
        rw [withTensor_zero, ← hFixU _ x.2]
        exact zero _ fun u hu => (hx ⟨u, hu⟩ : hyPolar u x = 0))))
  have dec : ∀ a, ∃ b, e (withTensor a) = withTensor b := fun a => by
    obtain ⟨u, hu, v, hWitness, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top : a ∈ U ⊔ B.orthogonal U)
    exact ⟨u, by rw [withTensor_add2, map_add, hFixU u hu, zero v fun w hw =>
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hWitness) w hw, add_zero]⟩
  have ne : B.orthogonal U ≠ ⊥ := fun h => top (by simpa [h] using hc.sup_eq_top)
  obtain ⟨v, hWitness, v₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨s, hs⟩ := exists_smul_not_mem_int_lattice v₀
  refine ⟨?_, s • v, hs, by rw [withTensor_smul, map_smul, zero v fun w hw =>
    (LinearMap.BilinForm.mem_orthogonal_iff.1 hWitness) w hw, smul_zero]⟩
  have hMultiple : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (localShiftPoint l) = localShiftPoint l' := fun l => by
    obtain ⟨b, hb⟩ := dec (ofIntPair2 l)
    obtain ⟨n, n₀, hn⟩ := exists_nsmul_mem_intLattice b
    obtain ⟨l', hl'⟩ := mem_intLattice_iff.1 hn
    exact ⟨n, n₀, l', by rw [← withTensor_ofIntPair, hb, ← Nat.cast_smul_eq_nsmul ℝ, ← withTensor_nsmul2, hl', withTensor_ofIntPair]⟩
  choose n hn m hm using hMultiple
  obtain ⟨S, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ S, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (S : Set _)) using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by rw [hk, mul_nsmul, hm, PiIExponential.latticePoint_zsmul, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [PiIExponential.latticePoint_zero]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [PiIExponential.latticePoint_add, PiIExponential.latticePoint_add, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [PiIExponential.latticePoint_zsmul, PiIExponential.latticePoint_zsmul, map_smul, smul_comm, hk]⟩

end PeriodLatticeRealization.ConcreteEstimates.VanishingSectionExists
