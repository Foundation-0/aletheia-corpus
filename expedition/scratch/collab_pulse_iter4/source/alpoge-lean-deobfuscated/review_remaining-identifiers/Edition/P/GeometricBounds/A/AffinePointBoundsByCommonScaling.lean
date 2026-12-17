/- Reading edition
Combines preservation of domination under common scaling with evaluation of products,
powers and invertible elements to derive bounds at affine points.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2

section
variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private theorem val_eq_apply_of_mem8 (φ : ComplexPoint R) {a : K} (ha : a ∈ R) :
    φ.val a = (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ := by
  simp [ComplexPoint.val, ha]

private theorem val_mul51 (φ : ComplexPoint R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  rw [val_eq_apply_of_mem8 φ (R.mul_mem ha hb), val_eq_apply_of_mem8 φ ha, val_eq_apply_of_mem8 φ hb]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private theorem val_pow6 (φ : ComplexPoint R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  induction e with
  | zero =>
    rw [pow_zero, pow_zero, val_eq_apply_of_mem8 φ R.one_mem]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ e ih => rw [pow_succ, val_mul51 φ (R.pow_mem ha e) ha, ih, pow_succ]

private theorem val_ne_zero_of_inv_mem2 (φ : ComplexPoint R) {a : K} (ha : a ∈ R) (ha' : a⁻¹ ∈ R) (h0 : a ≠ 0) : φ.val a ≠ 0 := by
  intro h
  have h1 := val_mul51 φ ha ha'
  rw [mul_inv_cancel₀ h0, h, zero_mul] at h1
  rw [val_eq_apply_of_mem8 φ R.one_mem] at h1
  exact one_ne_zero ((map_one (show R →ₐ[k] ℂ from φ)).symm.trans h1)

omit [Algebra k ℂ] in
private theorem dominates_mul_left {κ : Type} (g : κ → K) (f c : K) (h : Dominates2 k g f) :
    Dominates2 k (fun j => c * g j) (c * f) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  exact ⟨j, by rw [map_mul, map_mul]; gcongr⟩

end

theorem affine_point_bounds_reduction : AffinePointBoundsReduction := by
  intro hLemma hcp k K _ _ _ _ n ξ t Δ Z hZ ι _ g f hg hf hdom
  obtain ⟨-, hrange, hDeltaSpec, hPolySpec, hcpSpec⟩ := hcp k K n ξ t Δ Z hZ
  set R := primitiveAlgebra ξ t Δ
  set δ := MvPolynomial.aeval ξ Δ
  have hδ : δ ∈ R := by
    have h1 : δ ∈ Algebra.adjoin k (Set.range ξ) := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨Δ, rfl⟩
    exact Algebra.adjoin_mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _)) h1
  have hDeltaInvMem : δ⁻¹ ∈ R := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hEvExists : ∀ᶠ e : ℕ in Filter.atTop, (∃ S : Polynomial (MvPolynomial (Fin n) k), evalPolynomialAtParams ξ t S = δ ^ e * f) ∧
      ∀ i, ∃ S : Polynomial (MvPolynomial (Fin n) k), evalPolynomialAtParams ξ t S = δ ^ e * g i :=
    (hcpSpec f hf).and (Filter.eventually_all.2 fun i => hcpSpec (g i) (hg i))
  obtain ⟨e, ⟨F, hF⟩, hG⟩ := hEvExists.exists
  choose G hG using hG
  obtain ⟨B, hB⟩ := hLemma k K ι n ξ t Δ Z F G hZ (by
    simp only [hF, hG]
    exact dominates_mul_left g f _ hdom)
  refine ⟨B, fun φ => ?_⟩
  have hp : (φ.evalFamily ξ, φ.val t) ∈ Z.periodPoints2 := hrange ▸ ⟨φ, rfl⟩
  have hB' := hB _ hp
  have hDeltaPowMem : δ ^ e ∈ R := R.pow_mem hδ e
  rw [← (hPolySpec F).2 φ, hF, val_mul51 φ hDeltaPowMem hf, val_pow6 φ hδ] at hB'
  have hEvalGEq : (fun j => evalAt4 (complexifyPolynomial (G j)) (φ.evalFamily ξ, φ.val t)) = fun j => φ.val δ ^ e * φ.val (g j) := by
    funext j
    rw [← (hPolySpec (G j)).2 φ, hG, val_mul51 φ hDeltaPowMem (hg j), val_pow6 φ hδ]
  rw [hEvalGEq] at hB'
  have hNormDeltaSqPos : 0 < ‖φ.val δ ^ e‖ ^ 2 := by
    have := val_ne_zero_of_inv_mem2 φ hδ hDeltaInvMem hDeltaSpec
    exact pow_pos (norm_pos_iff.2 (pow_ne_zero _ this)) 2
  have hScaleEq : normSq2 (fun j => φ.val δ ^ e * φ.val (g j)) = ‖φ.val δ ^ e‖ ^ 2 * normSq2 (φ.evalFamily g) := by
    simp only [normSq2, ComplexPoint.evalFamily, norm_mul, mul_pow, Finset.mul_sum]
  rw [hScaleEq, norm_mul, mul_pow, mul_left_comm] at hB'
  exact le_of_mul_le_mul_left hB' hNormDeltaSqPos

end ArithmeticCore.MilnorWood2.ArithmeticModel
