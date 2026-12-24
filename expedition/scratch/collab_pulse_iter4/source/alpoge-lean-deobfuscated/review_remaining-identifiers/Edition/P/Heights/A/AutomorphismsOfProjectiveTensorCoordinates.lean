/- Reading edition
Shows how field automorphisms commute with tensor coordinates, monomials and fixed
matrices, and recovers proportionality of first factors from proportional nonzero tensors.
-/

import P.Heights.P.ProjectiveClosureAndHeightDescent
set_option autoImplicit false

namespace CanonicalHeights2.P.WittVectors3
open Matrix
variable {ι κ : Type} (δ : Q →+* Q) {x x' y y' z : ι → Q}
theorem proportional_symm5 (h : NonzeroScalarProportional x y) : NonzeroScalarProportional y x := by
  obtain ⟨c, a, e⟩ := h
  exact ⟨c⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem translateWitt (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional y z) : NonzeroScalarProportional x z := by
  obtain ⟨c, a, e⟩ := h
  obtain ⟨c', a', e'⟩ := h'
  exact ⟨c * c', mul_ne_zero a a', by rw [e, e', smul_smul]⟩
theorem proportional_map (h : NonzeroScalarProportional x y) : NonzeroScalarProportional (δ ∘ x) (δ ∘ y) := by
  obtain ⟨c, a, rfl⟩ := h
  exact ⟨δ c, (_root_.map_ne_zero δ).2 a, funext fun i => δ.map_mul c (y i)⟩
theorem mulVec_map_of_fixed [Fintype κ] (M : Matrix ι κ Q) (h : ∀ i j, δ (M i j) = M i j) (v : κ → Q) : M *ᵥ (δ ∘ v) = δ ∘ (M *ᵥ v) := funext fun i => by
  show ∑ j, M i j * δ (v j) = δ (∑ j, M i j * v j)
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [δ.map_mul, h]
theorem monomial_vector_map (e : ℕ) (x : ι → Q) : tensorPower e (δ ∘ x) = δ ∘ tensorPower e x := funext fun w => (_root_.map_prod δ (fun s => x (w s)) Finset.univ).symm
theorem tensor_map_ringHom (x : ι → Q) (y : κ → Q) : toTensor2 (δ ∘ x) (δ ∘ y) = δ ∘ toTensor2 x y := funext fun p => (δ.map_mul (x p.1) (y p.2)).symm
theorem proportional_biquadratic_eval [Fintype ι] (L : BiquadraticMatrix ι) (h : NonzeroScalarProportional x x') (h' : NonzeroScalarProportional y y') : NonzeroScalarProportional (extendedGroupLaw L x y) (extendedGroupLaw L x' y') := by
  obtain ⟨c, a, rfl⟩ := h
  obtain ⟨c', a', rfl⟩ := h'
  refine ⟨c * c * (c' * c'), mul_ne_zero (mul_ne_zero a a) (mul_ne_zero a' a'), Eq.trans (congrArg (L *ᵥ ·) (funext fun p => ?_)) (mulVec_smul L _ _)⟩
  simp only [toTensor2, tensorPower, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul]
  ring
theorem proportional_left_of_tensor (h : NonzeroScalarProportional (toTensor2 x y) (toTensor2 x' y')) (x0 : x ≠ 0) (hyNe2 : y ≠ 0) : NonzeroScalarProportional x x' := by
  obtain ⟨c, -, e⟩ := h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hyNe2
  have q : x = (c * y' j / y j) • x' := funext fun i => by
    have w : x i * y j = c * (x' i * y' j) := congrFun e (i, j)
    show x i = c * y' j / y j * x' i
    rw [div_mul_eq_mul_div, eq_div_iff hj, w]
    ring
  exact ⟨_, fun a => x0 (by rw [q, a, zero_smul]), q⟩
end CanonicalHeights2.P.WittVectors3

open CanonicalHeights2.P.WittVectors3 in
theorem CanonicalHeights2.P.is_galois_of_algebraic_alg_closed (hExistence7 : CanonicalHeights2.DefiningMatrixHeightBound) : CanonicalHeights2.GaloisActionOnDomainPoints := by
  intro ι T D _ _ _ k R β x ξ τ m γ hγ
  obtain ⟨L₀, G, q, -⟩ := hExistence7 ι T D k R β x ξ τ m
  obtain ⟨L, hL, hLx⟩ : ∃ L : CanonicalHeights2.BiquadraticMatrix ι, (∀ i j, L i j ∈ k) ∧ CanonicalHeights2.ProjectiveAdditionLaw x L := by
    obtain ⟨c, hcMem, hx⟩ := q.exact
    exact ⟨c • L₀, fun i j => k.mul_mem hcMem (q.hSupported6 i j), m.ext _ hx⟩
  have nz : ∀ (δ : Q →+* Q) a, δ ∘ x a ≠ 0 := fun δ a z => hLx.ne a (funext fun i => (_root_.map_eq_zero δ).1 (congrFun z i))
  have ex : ∀ δ : Q →+* Q, (∀ z ∈ k, δ z = z) → ∀ a, ∃ b, NonzeroScalarProportional (δ ∘ x a) (x b) := fun δ h a => (q.cut _ (nz δ a)).1 (by
    rw [monomial_vector_map, mulVec_map_of_fixed δ G fun i j => h _ (q.supported2 i j), (q.cut _ (hLx.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩]
    exact funext fun _ => δ.map_zero)
  choose ρ hρ using ex γ.toRingHom hγ
  choose σ hσ using ex γ.symm.toRingHom fun z a => γ.injective ((γ.apply_symm_apply z).trans (hγ z a).symm)
  have l : ∀ a, σ (ρ a) = a := fun a => m.inj _ _ (CanonicalHeights2.P.WittVectors3.translateWitt (proportional_symm5 (hσ _)) (by
    have := proportional_map γ.symm.toRingHom (proportional_symm5 (hρ a))
    rwa [show γ.symm.toRingHom ∘ γ.toRingHom ∘ x a = x a from funext fun i => γ.symm_apply_apply _] at this))
  have r : ∀ a, ρ (σ a) = a := fun a => m.inj _ _ (CanonicalHeights2.P.WittVectors3.translateWitt (proportional_symm5 (hρ _)) (by
    have := proportional_map γ.toRingHom (proportional_symm5 (hσ a))
    rwa [show γ.toRingHom ∘ γ.symm.toRingHom ∘ x a = x a from funext fun i => γ.apply_symm_apply _] at this))
  have ad : ∀ a b, ρ (a + b) = ρ a + ρ b := fun a b => m.inj _ _ (CanonicalHeights2.P.WittVectors3.translateWitt (proportional_symm5 (hρ _)) (proportional_left_of_tensor (y' := x (ρ a - ρ b)) (by
    have := proportional_biquadratic_eval L (hρ a) (hρ b)
    rw [extendedGroupLaw, monomial_vector_map, monomial_vector_map, tensor_map_ringHom, mulVec_map_of_fixed γ.toRingHom L fun i j => hγ _ (hL i j)] at this
    rw [tensor_map_ringHom]
    exact CanonicalHeights2.P.WittVectors3.translateWitt (proportional_symm5 (proportional_map _ (hLx.add a b))) (CanonicalHeights2.P.WittVectors3.translateWitt this (hLx.add _ _))) (nz γ.toRingHom (a + b)) (nz γ.toRingHom (a - b))))
  exact ⟨⟨⟨ρ, σ, l, r⟩, ad⟩, fun a => proportional_symm5 (hρ a)⟩
