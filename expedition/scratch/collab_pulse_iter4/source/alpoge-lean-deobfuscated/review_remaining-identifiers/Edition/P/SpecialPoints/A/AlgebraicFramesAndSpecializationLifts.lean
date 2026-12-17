/- Reading edition
Shows that polynomial relations and bounded algebraic frames persist under suitable
specializations, and lifts projected tuples while preserving finitely many nonvanishing
conditions.
-/

import P.SpecialPoints.G.GrowthMonotonicityLemmas
import P.SpecialPoints.M.MatrixReductionAndIntegralSizeCriteria
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.Z
open PureShimura2 PureShimura2.Z MvPolynomial
open Siegel2.F (AlgNumbers definingIdealOver)
variable {j t R s : ℕ} {F : ℕ → ℕ} {κ ι : Type} {η y : κ → ℂ} {I : Fin s → κ}
theorem ack_iterate_le_growth_iterate (g : MonotoneWithAckermannLowerBound F) (t : ℕ) {k : ℕ} (j R : ℕ) (h : k ≤ 9 * t := by omega) : A k (F^[j] R) ≤ F^[t + j] R :=
  (K.aLeM g h _).trans_eq (Function.iterate_add_apply F t j R).symm
theorem aeval_int_eq_zero_of_specialization (h : y ∈ combinedVector η) (Q : MvPolynomial κ ℤ) (e : aeval η Q = 0) : aeval y Q = 0 := by
  rw [← aeval_map_algebraMap ℚ] at e ⊢; exact aeval_rat_eq_zero_of_mem h _ e
theorem aeval_rename_option_elim {K S : Type} [CommRing S] [CommRing K] [Algebra S K] (x : κ → K) (c : κ) (Q : MvPolynomial (Option (Fin s)) S) :
    aeval x (rename (fun o : Option (Fin s) => o.elim c I) Q) = aeval (fun o : Option _ => o.elim (x c) (x ∘ I)) Q :=
  (aeval_rename _ _ _).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
theorem FrameReduction.right_independent_of_basis_change (h : FrameReduction R η I) : IntegralBasisChange η I := ⟨h.1, fun c => by_contra fun t => (h.2 c).elim fun Q q => q.2.2 (by
  rw [map_injective _ (algebraMap ℤ ℚ).injective_int ((algebraicIndependent_iff.1 (AlgebraicIndependent.option_iff.2 ⟨h.1, t⟩) _
    ((aeval_map_algebraMap ℚ _ Q).trans q.2.1)).trans (map_zero _).symm), map_zero, map_zero])⟩
theorem FrameReduction.of_dist_le2 (h : FrameReduction R η I) (e : definingIdealOver AlgNumbers y = definingIdealOver AlgNumbers η) : FrameReduction R y I := by
  have a : y ∈ combinedVector η := by rw [combinedVector, ← e]; exact self_mem_frameVariety
  have b : η ∈ combinedVector y := by rw [combinedVector, e]; exact self_mem_frameVariety
  exact ⟨algebraicIndependent_iff.2 fun Q q => algebraicIndependent_iff.1 h.1 Q (aeval_rat_eq_zero_of_mem (comp_mem_frameVariety I b) Q q), fun c => (h.2 c).imp fun Q q =>
    ⟨q.1, (aeval_rename_option_elim y c Q).symm.trans (aeval_int_eq_zero_of_specialization a _ ((aeval_rename_option_elim η c Q).trans q.2.1)),
      fun u => q.2.2 ((aeval_rename_option_elim η c _).symm.trans (aeval_int_eq_zero_of_specialization b _ ((aeval_rename_option_elim y c _).trans u)))⟩⟩
theorem independent_frame_size_le_card [Fintype κ] (h : AlgebraicIndependent ℚ (η ∘ I)) : s ≤ Fintype.card κ :=
  (Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective I (.of_comp h.injective))
theorem vanishing_ideal_eq_of_aut_fixing_alg (τ : ℂ ≃+* ℂ) (h : ∀ a ∈ AlgNumbers, τ a = a) : definingIdealOver AlgNumbers (τ ∘ η) = definingIdealOver AlgNumbers η := by
  have e : ∀ Q : MvPolynomial κ AlgNumbers, aeval (τ ∘ η) Q = τ (aeval η Q) := fun Q =>
    (comp_aeval_apply η ({ τ.toRingHom with commutes' := fun a => h a a.2 } : ℂ →ₐ[AlgNumbers] ℂ) Q).symm
  exact eq_of_mutual_frame_membership (mem_frameVariety_iff.2 fun Q q => by rw [e, q, map_zero]) (mem_frameVariety_iff.2 fun Q q => τ.injective (by rw [← e, q, map_zero]))
theorem indep_iff_indep_complex_coe {k : IntermediateField ℚ ℂ} {x : κ → k} : Siegel2.FrobeniusProjectiveFiltration.Indep x R ↔ Siegel2.FrobeniusProjectiveFiltration.Indep (fun c => (x c : ℂ)) R :=
  forall₂_congr fun f _ => imp_congr_left ((map_eq_zero_iff k.val.toRingHom.toIntAlgHom k.val.injective).symm.trans
    (by rw [comp_aeval_apply]; rfl))
theorem mem_algebraic_numbers_of_bound {z : ℂ} (h : flagWeightsSatisfy R z) : z ∈ AlgNumbers := h.elim fun P p =>
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩)
theorem bounded_polynomial_one (b : ScaleAtLeast65536 R) : productCoeff R (1 : MvPolynomial κ ℂ) :=
  AlgebraicHeight.boundedPoly_C (Int.cast_one (R := ℂ) ▸ AlgebraicHeight.of_int_cast_abs_le (by exact_mod_cast K.P.eq_zero_of_zsmul_eq_zero b) (K.P.eq_zero_of_zsmul_eq_zero b))
theorem FirstAuxIndex : A 1 R = ack 6 R := rfl
attribute [local irreducible] A
variable [Fintype κ] (q : PolynomialBezoutPreparation) (b : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) (h : FrameReduction R η I) {P : ι → MvPolynomial κ ℂ}
  (p : ∀ i, productCoeff R (P i) ∧ eval η (P i) ≠ 0)
include q b n h p
theorem FrameReduction.inv2 : FrameReduction (A 6 R) (Sum.elim η fun i => (eval η (P i))⁻¹) (Sum.inl ∘ I) := by
  classical
  exact ⟨h.1, Sum.rec (fun c => (h.2 c).mono (le_ack_iterate2 6 R)) fun i => A_apply_A 5 1 R ▸ q s κ η I _ (linear_log_le_sq b (le_ack_iterate2 1 R)) (n.trans (le_ack_iterate2 1 R))
    (h.mono (le_ack_iterate2 1 R)) _ (K.bounded_dependence_of_quotient b n (bounded_polynomial_one b) (p i).1 (p i).2 ((inv_mul_cancel₀ (p i).2).trans (map_one _).symm))⟩
theorem FrameReduction.ext [Fintype ι] (sp : FrameProjectionLifting) (n' : Fintype.card ι ≤ R) {ν : Type} [Fintype ν] (π : ν → κ)
    {I' : Fin s → ν} (e : π ∘ I' = I) {x : ν → ℂ} (m : x ∈ combinedVector (η ∘ π)) (g : Siegel2.FrobeniusProjectiveFiltration.Indep (x ∘ I') (A 7 R)) :
    ∃ y ∈ combinedVector η, y ∘ π = x ∧ ∀ i, eval y (P i) ≠ 0 := by
  obtain ⟨ξ, rfl, e2, pr⟩ : ∃ ξ : κ ⊕ ι → ℂ, ξ ∘ .inl = η ∧ (∀ i, ξ (.inr i) * eval η (P i) = 1) ∧ FrameReduction (A 6 R) ξ (.inl ∘ I) :=
    ⟨_, rfl, fun i => inv_mul_cancel₀ (p i).2, h.inv2 q b n p⟩
  subst e
  have c1 : Fintype.card (κ ⊕ ι) ≤ A 6 R := Fintype.card_sum.trans_le ((Nat.add_le_add n n').trans ((two_mul R).ge.trans
    ((Nat.mul_le_mul_right R (by omega)).trans ((K.nine_mul_le_ack_five R).trans ((ack_le_ack (by omega) le_rfl).trans (FirstAuxIndex.ge.trans (A_mono_left (by omega) R)))))))
  obtain ⟨y, a, c⟩ := sp s _ ξ _ _ (linear_log_le_sq b (le_ack_iterate2 6 R)) c1 pr ν (Sum.inl ∘ π) I' rfl x m (indep_anti g (A_succ 6 R).ge)
  have a' := comp_mem_frameVariety Sum.inl a
  refine ⟨y ∘ .inl, a', c, fun i u => ?_⟩
  obtain ⟨Q, hQ⟩ : P i ∈ Set.range (map (algebraMap AlgNumbers ℂ)) := mem_range_map_iff_coeffs_subset.2 fun z w =>
    (mem_coeffs_iff.1 w).elim fun m v => ⟨⟨_, mem_algebraic_numbers_of_bound ((p i).1.2 m)⟩, v.2.symm⟩
  have v : ∀ x : κ → ℂ, aeval x Q = eval x (P i) := fun x => by rw [← hQ, eval_map, aeval_def]
  have := mem_frameVariety_iff.1 a (X (.inr i) * rename .inl Q - 1) (by rw [map_sub, map_mul, aeval_rename, aeval_X, map_one, v, e2, sub_self])
  rw [map_sub, map_mul, aeval_rename, v, u, mul_zero, map_one, zero_sub] at this
  exact one_ne_zero (neg_eq_zero.1 this)
end PureShimuraBounds2.Z
