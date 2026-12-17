/- Reading edition
Shows coordinate nonvanishing and product conditions are definable with controlled
complexity, bounds coordinates of products and affine images, and derives the theta pair
invariance reduction from height and holomorphy hypotheses.
-/

import P.SpecialPoints.T.ThetaPairInvarianceLemmas
import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds
import P.SpecialPoints.P.ProjectiveClosureAndFixedPointCriteria
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.P.PolynomialMapBoundsAndPredicateTransfer
import P.PureShimura.C.CongruenceIndexAndProjectiveAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.ThetaPairInvariance
open PureShimura2 Matrix MvPolynomial PureShimuraBounds2.K
open Siegel2 (NonzeroScalarProportional)
open ModularFunctionBounds.GradedRelations (mem_coefficientSpace_iff2 grading_rep)
attribute [local irreducible] A
variable {F : ℕ → ℕ} {R a j : ℕ} {σ τ : Type}

theorem le_of_le_ack (g : MonotoneWithAckermannLowerBound F) (h : a ≤ A j R) (l : j ≤ 9 := by decide) : a ≤ F R := (Setup6.up h l).trans (g.le R)
theorem definable_coordinate_ne_zero {α : Type} [FiniteCoords ℂ α] (l : 1 ≤ R) (i) : coeffBound2 R fun x : α => FiniteCoords.e (K := ℂ) x i ≠ 0 := fun w x w' x' e h z =>
  h (P.rel (T := complexEquality) (P.co (P.identity_bound l) i) (P.constantLift (b := (0 : ℂ)) fun _ => AlgebraicHeight.bounded_zero3 l) w' x' w x (P.eqv_symm2 e) z)
theorem bounded_proj_coords_product (B : ScaleAtLeast65536 R) {x : σ → ℂ} {y : τ → ℂ} (h : HasBoundedProjectiveCoords R x) (h' : HasBoundedProjectiveCoords R y) : HasBoundedProjectiveCoords (A 1 R) fun i : σ × τ => x i.1 * y i.2 := by
  obtain ⟨x0, s, s0, h⟩ := h
  obtain ⟨witness, t, t0, h'⟩ := h'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨k, hk⟩ := Function.ne_iff.1 witness
  exact ⟨fun e => mul_ne_zero hi hk (congrFun e (i, k)), _, mul_ne_zero s0 t0, fun i => by
    rw [mul_mul_mul_comm]; exact weight_mono4 (AlgebraicHeight.bounded_mul6 (h _) (h' _) (P.eq_zero_of_zsmul_eq_zero B)) (AlgebraicHeight.iterate_le_A_one_of_large B)⟩
theorem bounded_coords_affine_map {n m : ℕ} (B : ScaleAtLeast65536 R) (l : n ≤ R) {α : Matrix (Fin m) (Fin n) ℚ} {y z} (a : ReducedFourVertexData R α) (h : hasBoundedCoords ℝ R y) (h' : hasBoundedCoords ℝ R z) :
    hasBoundedCoords ℝ (A 1 (A 1 (A 1 R))) (realMatrix α *ᵥ y + z) := fun i => by
  have u : flagWeightsSatisfy (A 1 (A 1 R)) (∑ k, (α i.1 k : ℝ) * y k) := weight_mono4 (AlgebraicHeight.bounded_sum4 ((Finset.card_fin n).le.trans (Setup6.standardProductBasis l)) fun k _ =>
    weight_mono4 (AlgebraicHeight.bounded_mul6 (P.height_bound_map (Rat.castHom ℝ) (a i.1 k)) (h (k, ())) (P.eq_zero_of_zsmul_eq_zero B)) (AlgebraicHeight.iterate_le_A_one_of_large B)) (AlgebraicHeight.iterate_le_A_one_of_large (Setup6.hundred_le_lam B))
  have v : flagWeightsSatisfy (A 1 (A 1 R)) (z i.1) := weight_mono4 (h' i) (Setup6.standardProductBasis (Setup6.standardProductBasis le_rfl))
  exact weight_mono4 (AlgebraicHeight.bounded_add4 u v (P.eq_zero_of_zsmul_eq_zero (Setup6.hundred_le_lam (Setup6.hundred_le_lam B)))) (AlgebraicHeight.iterate_le_A_one_of_large (Setup6.hundred_le_lam (Setup6.hundred_le_lam B)))
section
variable [Fintype σ] [Fintype τ]
theorem lexKey_pi : lexKey ℂ (σ → ℂ) = Fintype.card σ := by
  unfold lexKey
  exact (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem lexKey_prod : lexKey ℂ ((σ → ℂ) × (τ → ℂ)) = Fintype.card σ + Fintype.card τ := by
  unfold lexKey
  exact (Fintype.card_congr (β := σ × Unit ⊕ τ × Unit) (Equiv.refl _)).trans (by simp)
theorem definable_product_condition (B : ScaleAtLeast65536 R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l' : Fintype.card (σ × τ) ≤ R) {C : (σ → ℂ) → Prop}
    {Z : (σ × τ → ℂ) → Prop} (c : coeffBound2 R C) (z : coeffBound2 R Z) :
    coeffBound2 (A 1 (A 1 R)) fun p : (σ → ℂ) × (τ → ℂ) => C p.1 ∧ (∃ i, p.2 i ≠ 0) ∧ Z fun i => p.1 i.1 * p.2 i.2 := by
  have n := lexKey_prod.le.trans l
  have hFstCompat : ArithmeticCompatibleForms ℂ R fun p : (σ → ℂ) × (τ → ℂ) => p.1 := fun i => P.identity_bound (K := ℂ) (α := (σ → ℂ) × (τ → ℂ)) (P.eq_zero_of_zsmul_eq_zero B) (Sum.inl i)
  have hProdCompat : ArithmeticCompatibleForms ℂ (A 1 R) fun (p : (σ → ℂ) × (τ → ℂ)) (i : σ × τ) => p.1 i.1 * p.2 i.2 := fun i => by
    refine ⟨X (Sum.inl (i.1.1, ())) * X (Sum.inr (i.1.2, ())), AlgebraicHeight.permutation_expansion_mono (AlgebraicHeight.boundedPoly_mul n (AlgebraicHeight.poly_bound_X (P.eq_zero_of_zsmul_eq_zero B) _) (AlgebraicHeight.poly_bound_X (P.eq_zero_of_zsmul_eq_zero B) _)
      (P.eq_zero_of_zsmul_eq_zero B)) (AlgebraicHeight.iterate_le_A_one_of_large B), fun p => ?_⟩
    rw [ev, map_mul, eval_X, eval_X]
    rfl
  have d1 := complex_invariant_mono (P.predicate_comp n (lexKey_pi.le.trans ((Nat.le_add_right _ _).trans l)) (P.eq_zero_of_zsmul_eq_zero B) hFstCompat c) (Setup6.standardProductBasis (j := 1) (AlgebraicHeight.iterate_le_A_one_of_large B))
  have d2 := complex_invariant_mono (P.predicate_comp (Setup6.standardProductBasis n) (Setup6.standardProductBasis (lexKey_pi.le.trans l')) (P.eq_zero_of_zsmul_eq_zero (Setup6.hundred_le_lam B)) hProdCompat (complex_invariant_mono z (Setup6.standardProductBasis le_rfl))) (AlgebraicHeight.iterate_le_A_one_of_large (Setup6.hundred_le_lam B))
  exact fun w p w' p' e h => ⟨d1 w p w' p' e h.1, h.2.1.imp fun i => definable_coordinate_ne_zero (α := (σ → ℂ) × (τ → ℂ)) (P.eq_zero_of_zsmul_eq_zero (Setup6.hundred_le_lam (Setup6.hundred_le_lam B)))
    (Sum.inr (i, ()) : σ × Unit ⊕ τ × Unit) w p w' p' e,
    d2 w p w' p' e h.2.2⟩
end

theorem cone2 (hCover31 : CompactProjectiveRealization) (frameZeroSet : BoundedProjectiveClosure) (F : ℕ → ℕ) (g : MonotoneWithAckermannLowerBound F) : ProjectiveThetaImageInvariance F := fun D R Q B hB M w r θ l s bs v => by
  obtain ⟨⟨𝒯, b, one⟩, w0, hAtZero3, -, full⟩ := bs
  have hSpecialB : ScaleAtLeast65536 B := le_trans Q.sd.1 hB
  have n1 : D.n ≤ B := Q.sd.2.1.1.trans hB
  have L := subgroup_bound_mono (grading_rep (D := D) l.1 l.2.1) (le_of_le_ack g (Setup6.scale2 (j := 1) hSpecialB (Setup6.standardProductBasis l.2.2) (Setup6.scale2 (j := 0) hSpecialB (Setup6.standardProductBasis n1) (Setup6.constantLift hSpecialB (by decide)))))
  have u := le_apply_of_ground_relation g
  have hBLeFF : B ≤ F (F B) := (u _).trans (u _)
  have hFFFLe : F (F (F B)) ≤ F (F (F (F (F B)))) := (u _).trans (u _)
  have hSpecialFFB : ScaleAtLeast65536 (F (F B)) := le_trans hSpecialB hBLeFF
  have e1 : W.domainComplexDimension D ≤ F (F B) := (Nat.div_le_self _ _).trans ((rank_le_width _).trans (n1.trans hBLeFF))
  have e2 : w ≤ F (F B) := le_trans (by omega) hBLeFF
  have map_four_eq_zero : F (F B) * (w + 1) ^ W.domainComplexDimension D * (W.domainComplexDimension D + 1) ^ W.domainComplexDimension D ≤ A (3 + 1) (F (F B)) :=
    Setup6.segmentProfile hSpecialFFB (Setup6.segmentProfile (j := 2) hSpecialFFB (Setup6.standardProductBasis le_rfl) (Setup6.scale2 (j := 1) hSpecialFFB (Setup6.ad (j := 0) hSpecialFFB (Setup6.standardProductBasis e2) (Setup6.constantLift hSpecialFFB (by decide))) (Setup6.standardProductBasis e1)))
      (Setup6.scale2 (j := 2) hSpecialFFB (Setup6.ad (j := 1) hSpecialFFB (Setup6.standardProductBasis e1) (Setup6.constantLift hSpecialFFB (by decide))) (Setup6.standardProductBasis e1))
  have Z := complex_invariant_mono (frameZeroSet D (D.level2 M) w (Fin r) θ (F (F B)) _ (F (F (F (F (F B))))) {y | fiberTranslationCentralizer D (F (F (F (F B)))) y} (fun y h => h.1.1)
    (le_trans hSpecialFFB ((u _).trans hFFFLe)) ((Fintype.card_fin r).le.trans (le_trans (by omega) (hBLeFF.trans ((u _).trans hFFFLe))))
    ((le_of_le_ack g map_four_eq_zero).trans hFFFLe) le_rfl (fun i => mem_coefficientSpace_iff2.2 (hAtZero3 i)) (fun k n f => Q.dim (F B) (hB.le.trans (u _)) _ k n f L)
    (hCover31 D M w (Fin r) θ l.1 l.2.1 w0 ⟨hAtZero3, fun k f h => by
      obtain ⟨P, p, e⟩ := full k f h
      exact (hb p).imp fun C c y m => e y m ▸ c _⟩).2.1
    (fun y h => v _ (hBLeFF.trans ((u _).trans (u _))) y h) fun j hj f sf h => Q.growthBound_scale (F (F (F B))) (hB.le.trans (hBLeFF.trans (u _))) _ _
      (le_of_le_ack g (Setup6.segmentProfile hSpecialFFB (Setup6.standardProductBasis e2) (hj.trans map_four_eq_zero))) f (subgroup_bound_mono L ((u _).trans (u _))) sf h) ((le_of_le_ack g le_rfl).trans (ground_iterate_mono_index g (j := 6) (k := 9) (by decide) B))
  rintro _ p _ p' e ⟨y, m, c, c0, rfl⟩
  obtain ⟨T, a, z⟩ := b.model.ratIndicator y m
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
  rw [Finset.prod_singleton] at z
  have n : p' t ≠ 0 := definable_coordinate_ne_zero (α := Fin r → ℂ) ((P.eq_zero_of_zsmul_eq_zero hSpecialB).trans (ground_iterate_mono_index g (j := 0) (k := 9) (by decide) B)) ((t, ()) : Fin r × Unit) _ _ _ _ e (mul_ne_zero c0 z)
  exact b.model.image p' (fun h => n (congrFun h t)) ⟨_, a, by rwa [Finset.prod_singleton]⟩
    (Z _ _ _ _ e fun j P q h => (MixedShimura2.toFiltration_smul2 q _ _).trans (mul_eq_zero_of_right _ (h y m)))

theorem theta_pair_invariance_reduction (lv : PureShimura2.F.CanonicalHeights2) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (nu : HasLocalProductExpansion.NumericalBounds) (cl : SchemeClassFromZeroBound) (F : ℕ → ℕ) (g : MonotoneWithAckermannLowerBound F) : ThetaPairInvarianceReduction F :=
  fun ld cn D D' α z M' R sd hCore l' sα sz mp M w w' r r' θ θ' Q l s bs bs' v v' => by
  obtain ⟨Γ, q, k, hGammaSpec, q0, hqBound, G⟩ := ld D D' α z M' R sd hCore l' sα sz mp
  have C := cn D R Q R le_rfl M w r θ l (by omega) bs v
  obtain ⟨⟨𝒯, b, -⟩, w0, hAtZero3, -, full⟩ := bs
  obtain ⟨⟨hBasisMem, b', -⟩, -, hBasisSpec, -, -⟩ := bs'
  have hGrading := grading_rep (D := D) l.1 l.2.1
  have hRelIndexNe : Γ.relIndex (D.level2 M) ≠ 0 := fun e => hGammaSpec.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right hGrading.1 e)
  have m1 := (Subgroup.relIndex_le_of_le_right hGrading.1 hGammaSpec.2.1.ne').trans hGammaSpec.2.2
  have u := le_apply_of_ground_relation g
  have hRLeF := u R
  have hRLeF3 : R ≤ F (F (F R)) := hRLeF.trans ((u _).trans (u _))
  have hF3LeF6 : F (F (F R)) ≤ F (F (F (F (F (F R))))) := (u _).trans ((u _).trans (u _))
  have hRLeIter : R ≤ F^[9] R := ground_iterate_mono_index g (j := 0) (by decide) R
  have B : ScaleAtLeast65536 (F R) := le_trans sd.1 hRLeF
  have hLeA : ∀ {a j}, a ≤ F R → a ≤ A j (F R) := Setup6.standardProductBasis
  have L : SubdataAndModularForms.GradingRep D (Γ ⊓ D.level2 M) (F (F R)) := ⟨inf_le_left.trans hGammaSpec.1, Nat.pos_of_ne_zero (Subgroup.relIndex_inf_ne_zero hGammaSpec.2.1.ne' hGrading.2.1.ne'),
    Subgroup.relIndex_inf_le.trans (le_of_le_ack g (Setup6.segmentProfile (j := 2) B (hLeA hGammaSpec.2.2) (hGrading.2.2.trans (Setup6.scale2 (j := 1) B (hLeA (l.2.2.trans hRLeF))
      (Setup6.scale2 (j := 0) B (hLeA (sd.2.1.1.trans hRLeF)) (Setup6.constantLift B (by decide)))))))⟩
  obtain ⟨d, hd, map_four_eq_zero⟩ : ∃ d, 1 + (k * w' * Γ.relIndex (D.level2 M) + w * (Γ.relIndex (D.level2 M) * q)) ≤ d ∧ d ≤ A (3 + 1) (F R) :=
    ⟨_, le_rfl, Setup6.ad B (Setup6.constantLift B (by decide)) (Setup6.ad (j := 2) B (Setup6.segmentProfile (j := 1) B (Setup6.segmentProfile (j := 0) B (hLeA (by omega)) (hLeA (by omega))) (hLeA m1))
      (Setup6.segmentProfile (j := 1) B (hLeA (by omega)) (Setup6.segmentProfile (j := 0) B (hLeA m1) (hLeA (by omega)))))⟩
  have rr : Fintype.card (Fin r × Fin r') ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact le_of_le_ack g (Setup6.segmentProfile (j := 0) sd.1 (Setup6.standardProductBasis (by omega)) (Setup6.standardProductBasis (by omega)))
  have Z := complex_invariant_mono (cl _ (Fin r × Fin r') {y | fiberTranslationCentralizer D (F (F (F R))) y} (fun y i => θ y i.1 * θ' (realMatrix α *ᵥ y + z) i.2) d
    (F (F (F (F (F (F R)))))) (le_trans sd.1 (hRLeF3.trans hF3LeF6)) (rr.trans ((u _).trans ((u _).trans hF3LeF6))) ((le_of_le_ack g map_four_eq_zero).trans ((u _).trans hF3LeF6))
    fun y h => (bounded_proj_coords_product (le_trans sd.1 (hRLeF3.trans ((u _).trans (u _)))) ((v _ hRLeF3 y h).mono (u _)) (v' _ (hRLeF3.trans (u _)) _
      ⟨⟨mp.mem y h.1.1, shiftDerivation_add_eq_bot mp.lie mp.lieCenter h.1.2⟩, bounded_coords_mono (bounded_coords_affine_map (le_trans sd.1 hRLeF3) (sd.2.1.1.trans hRLeF3) (rational_matrix_bound_mono sα hRLeF3) h.2 (bounded_coords_mono sz hRLeF3))
        (le_of_le_ack g (j := 1 + (1 + 1)) (by rw [Setup6.A_comp_eq_add, Setup6.A_comp_eq_add]))⟩)).mono (le_of_le_ack g le_rfl))
    ((le_of_le_ack g le_rfl).trans (ground_iterate_mono_index g (j := 7) (k := 9) (by decide) R))
  have E := complex_invariant_mono (definable_product_condition (le_trans sd.1 hRLeIter) (by rw [Fintype.card_fin, Fintype.card_fin]; omega)
    (rr.trans (ground_iterate_mono_index g (j := 1) (by decide) R)) C Z)
    ((le_of_le_ack g Setup6.A_comp_eq_add.le).trans ((Function.iterate_succ_apply' F 9 R).ge.trans (ground_iterate_mono_index g (k := 99) (by decide) R)))
  rintro _ p _ ⟨p₁, p₂⟩ e ⟨y, m, c, c', c0, c1, rfl⟩
  obtain ⟨⟨x, hx, t, t0, rfl : p₁ = _⟩, n, h⟩ := E _ _ _ _ e ⟨⟨y, m, c, c0, rfl⟩,
    Function.ne_iff.1 (smul_ne_zero c1 (b'.model.ne _ (mp.mem y m))), fun j hj P hP h => by
      obtain ⟨G, -, g1, g2⟩ := G {y} (by simpa using m)
      have s := product_eval_mem_of_homogeneous (S := invariantFormsSubmodule (Γ ⊓ D.level2 M) (w * (j * q) + k * (w' * j))) (a := θ) (b := fun y => θ' (realMatrix α *ᵥ y + z))
        (g := fun x => G x ^ (w' * j)) (fun P₁ P₂ h₁ h₂ =>
          have a := homogeneous_eval_comp hAtZero3 h₁ rfl
          have a' := mem_coefficientSpace_iff2.1 (g2 (w' * j) _ (homogeneous_eval_comp hBasisSpec h₂ (by ring)))
          ⟨mul_mem (s := HasLocalProductExpansion.hFinMod D) a.1 a'.1, fun γ u y v => (congrArg₂ (· * ·) (a.2 γ u.2 y v) (a'.2 γ u.1 y v)).trans
            ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩) (hP.pow q)
      have hjLe := hj.trans map_four_eq_zero
      have := Q.growthBound_scale (F (F R)) (hRLeF.trans (u _)) _ _ (le_of_le_ack g (Setup6.ad (j := 6) B (Setup6.segmentProfile (j := 5) B (hLeA (by omega)) (Setup6.segmentProfile B hjLe (hLeA (by omega))))
        (Setup6.segmentProfile (j := 5) B (hLeA (by omega)) (Setup6.segmentProfile B (hLeA (by omega)) hjLe)))) _ L (mem_coefficientSpace_iff2.2 s)
        (fun x a => by simp only [map_pow, h x a, zero_pow q0.ne', mul_zero]) y m
      rw [mul_eq_zero, map_pow, or_iff_right (pow_ne_zero _ (g1 y (Finset.mem_singleton_self y)))] at this
      exact (congrArg (eval · P) (funext fun i => mul_mul_mul_comm _ _ _ _)).trans
        ((MixedShimura2.toFiltration_smul2 hP (c * c') _).trans (mul_eq_zero_of_right _ ((pow_eq_zero_iff q0.ne').1 this)))⟩
  obtain ⟨γ, hγ, s', s0, rfl⟩ := eq_of_comp_equiv_symm_eq lv ho nu (t := fun y => θ' (realMatrix α *ᵥ y + z)) (k := k * w') hRelIndexNe w0 q0
    (fun y m => b'.model.ne _ (mp.mem y m)) full (fun Ξ a => (G Ξ a).elim fun G h => ⟨fun y => G y ^ w', fun y m =>
      pow_ne_zero _ (h.2.1 y m), fun P p => mem_coefficientSpace_iff2.1 (h.2.2 w' _ (homogeneous_eval_comp hBasisSpec p (mul_comm _ _)))⟩) hx
    (smul_ne_zero t0 (b.model.ne x hx)) (u := p₂) (Function.ne_iff.2 n) fun P p a => h _ hd P p fun y m => a y m.1.1
  obtain ⟨ρ, hRhoMem, hRhoEq⟩ := (b.sep x hx _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms lv hγ hx)).2 ⟨γ, hγ, rfl⟩
  exact ⟨_, HasLocalProductExpansion.arithmeticAction_mem_of_terms lv hγ hx, _, s', mul_ne_zero t0 (inv_ne_zero hRhoMem), s0, by rw [hRhoEq, mul_smul, inv_smul_smul₀ hRhoMem]⟩
end PureShimuraBounds2.ThetaCoordinateBounds.ThetaPairInvariance
