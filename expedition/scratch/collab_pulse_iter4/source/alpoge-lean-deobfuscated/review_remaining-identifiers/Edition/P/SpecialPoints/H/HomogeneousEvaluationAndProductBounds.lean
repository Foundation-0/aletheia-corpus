/- Reading edition
Shows that homogeneous evaluation multiplies the grading index by the polynomial degree
and bounds predicate complexity after substitution of coordinate products.
-/

import P.SpecialSubvarieties.H.HBranchStatementInterfaces
import P.SpecialPoints.D.DefinableProjectiveThetaConditions
import P.SpecialPoints.I.IntegralMatrixBoundsForPeriodValues
import P.SpecialSubvarieties.F.FactorialLevelDivisibility

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.HomogeneousEvaluationBounds
open PureShimura2 Matrix PureShimura2.L MvPolynomial PureShimuraBounds2.K PureShimuraBounds2.Setup6 PureShimuraBounds2.Ackermann2 PureShimuraBounds2.ThetaCoordinateBounds.ThetaPairInvariance
open Siegel2 (MatrixFamily SymplecticIndex LayeredIndex NonzeroScalarProportional intToRat toR intMatrixToReal2 thetaConstantAtLevel siegelProof)
open ThetaCoordinateBounds (HasBoundedProjectiveCoords fiberTranslationCentralizer complex_invariant_mono)
open ModularFunctionBounds.GradedRelations (mem_coefficientSpace_iff2 grading_rep)
attribute [local irreducible] PureShimuraBounds2.A
variable {g R : ℕ} {D : Datum2}
theorem hScaledBound (relation_consequence_of_bounds : MinimalSubspaceSpanBound) {ρ π} (s : LinearGroup.IsSiegelModel (g := g) D ρ π) (exists_model_with_given_periods : ScaleAtLeast65536 R) (nR : D.n ≤ R) (scaleMatReal : g ≤ R) (h1 : ∀ i, ReducedFourVertexData R (ρ (Pi.single i 1)))
    {τ} (m : τ ∈ siegelProof g) (c : fiberTranslationCentralizer D R (π τ)) : InputCodeIndex τ (A 30 R) := by
  obtain ⟨⟨hy, cm⟩, al⟩ := c
  choose K k1_2 using fun i => (s.2.2.1 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [matrixCentralizer, e]⟩
  have k2 : ∀ i p q, |K i p q| ≤ R := fun i p q => by simpa [k1_2, intToRat] using (den_and_abs_num_le_of_height_bound (h1 i p q)).2
  have : R ≤ R := le_rfl
  have : A 9 R ≤ A 9 R := le_rfl
  have : A 12 R ≤ A 12 R := le_rfl
  have : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le nR
  have : Fintype.card (SymplecticIndex g) ≤ A 1 R := by rw [Fintype.card_sum, Fintype.card_fin]; exact Setup6.ad exists_model_with_given_periods (standardProductBasis scaleMatReal) (standardProductBasis scaleMatReal)
  let U : Set (MatrixFamily g ℤ) := {M | (∃ x ∈ D.partner (π τ), intToRat M = ρ x) ∧ ∀ p q, |M p q| ≤ A 12 R}
  have hUComm : ∀ M ∈ U, ∀ M' ∈ U, M * M' = M' * M := by
    rintro M ⟨⟨x, u, e⟩, -⟩ M' ⟨⟨x', u', e'⟩, -⟩
    refine Siegel2.ThetaAndLieBounds.T.intToRat_injective ?_
    rw [Siegel2.ThetaAndLieBounds.T.rat_matrix_mul, Siegel2.ThetaAndLieBounds.T.rat_matrix_mul, e, e', ← sub_eq_zero, ← s.2.2.2.1, mem_centralizer_iff2.1 (LinearGroup.CoordinateAgreement.shift_derivation_eq_bot_iff.1 cm u') x u, map_zero]
  have sp : Siegel2.hcLe2 τ ∈ Submodule.span ℝ ((fun M : MatrixFamily g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) := by
    generalize e : Submodule.span ℝ ((fun M : MatrixFamily g ℤ => M.map (Int.cast : ℤ → ℝ)) '' U) = W
    rw [s.2.2.2.2.2 τ m]
    refine W.smul_mem _ ((realSpan_le_iff (W := W.comap (Fintype.linearCombination ℝ fun i => toR (ρ (Pi.single i 1))))).2 (fun x u => ?_)
      (admissible_minimal_subspace hy).2.2)
    have := LinearGroup.HeightBoundedSubspaces.indicator2 (W := (W.restrictScalars ℚ).comap (Fintype.linearCombination ℚ fun i => toR (ρ (Pi.single i 1))))
      (relation_consequence_of_bounds D R _ exists_model_with_given_periods nR al cm) (fun a u l => e ▸ Submodule.subset_span ⟨of fun p q => ∑ i, a i * K i p q, ⟨⟨_, u, by
        rw [pi_eq_sum_univ' (matrixCentralizer a), map_sum]
        ext p q
        simp only [map_smul, k1_2]
        simp [intToRat, matrixCentralizer, Matrix.sum_apply]⟩, fun p q => (abs_sum_le_card_mul_bound fun i => abs_mul_le_nat_product (l i) (k2 i p q)).trans (Int.ofNat_le.2 (by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply segmentProfile exists_model_with_given_periods | apply scale2 exists_model_with_given_periods))⟩,
          Matrix.ext fun p q => by simp [Fintype.linearCombination_apply, Matrix.sum_apply, k1_2, matrixCentralizer, toR, intToRat, Rat.smul_def]⟩) u
    rw [Submodule.mem_comap, Fintype.linearCombination_apply]
    simp only [countable_algebraicClosure_rat, Rat.cast_smul_eq_qsmul]
    exact this
  have j : ∀ p q, |J (Fin g) ℤ p q| ≤ (1 : ℕ) := by
    rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  exact ⟨m, U, fun M u => ⟨hUComm M u, (Commute.span_left (by
    rintro _ ⟨M', u', rfl⟩
    exact (Siegel2.ThetaAndLieBounds.T.intMatrixToReal_mul3 _ _).symm.trans ((congrArg intMatrixToReal2 (hUComm M' u' M u)).trans (Siegel2.ThetaAndLieBounds.T.intMatrixToReal_mul3 _ _))) _ sp).eq, (neg_le_abs _).trans
      ((abs_sum_le_card_mul_bound fun p => abs_matrix_mul_entry_le_card_mul (abs_matrix_mul_entry_le_card_mul (abs_matrix_mul_entry_le_card_mul j (N := Mᵀ) fun p q => u.2 q p) j) u.2 p p).trans (Int.ofNat_le.2 (by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply segmentProfile exists_model_with_given_periods | apply scale2 exists_model_with_given_periods)))⟩, sp⟩
theorem homogeneous_eval_mem_mul_grade {κ : Type} {Λ k j} {s : Vec2 D.n ℝ → κ → ℂ} (h : ∀ i, (s · i) ∈ invariantFormsSubmodule Λ k) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    (fun y => eval (s y) P) ∈ invariantFormsSubmodule Λ (k * j) := ⟨HasLocalProductExpansion.eval_poly_mem_holomorphic_growth (fun i => (h i).1) P, fun γ u y v =>
  (congrArg (eval · P) (funext fun i => (h i).2 γ u y v)).trans ((MixedShimura2.toFiltration_smul2 p _ (s y)).trans (by rw [pow_mul]))⟩
theorem complexity_of_coordinate_product_map {σ τ : Type} [Fintype σ] [Fintype τ] {m : ℕ} (B : ScaleAtLeast65536 R) (l : Fintype.card σ + Fintype.card τ ≤ R) (l₁ : m ≤ R)
    (l' : Fintype.card (τ × (Fin m → σ)) ≤ R) {Z : (τ × (Fin m → σ) → ℂ) → Prop} (z : coeffBound2 R Z) :
    coeffBound2 (A 1 (A 1 (A 1 R))) fun p : (σ → ℂ) × (τ → ℂ) => Z fun i => p.2 i.1 * ∏ l, p.1 (i.2 l) := by
  have n := lexKey_prod.le.trans l
  have q : ArithmeticCompatibleForms ℂ (A 1 (A 1 R)) fun (p : (σ → ℂ) × (τ → ℂ)) (i : τ × (Fin m → σ)) => p.2 i.1 * ∏ l, p.1 (i.2 l) := fun i => by
    refine ⟨X (Sum.inr (i.1.1, ())) * ∏ l, X (Sum.inl (i.1.2 l, ())), AlgebraicHeight.permutation_expansion_mono (AlgebraicHeight.boundedPoly_mul (standardProductBasis n) (AlgebraicHeight.poly_bound_X (P.eq_zero_of_zsmul_eq_zero (hundred_le_lam B)) _)
      (AlgebraicHeight.permutation_expansion_mono (AlgebraicHeight.boundedPoly_prod n ((Finset.card_fin m).trans_le l₁) fun _ _ => AlgebraicHeight.poly_bound_X (P.eq_zero_of_zsmul_eq_zero B) _) (AlgebraicHeight.iterate_le_A_one_of_large B)) (P.eq_zero_of_zsmul_eq_zero (hundred_le_lam B)))
        (AlgebraicHeight.iterate_le_A_one_of_large (hundred_le_lam B)), fun p => ?_⟩
    simp only [ev, map_mul, map_prod, eval_X]
    rfl
  exact complex_invariant_mono (P.predicate_comp (standardProductBasis (standardProductBasis n)) (standardProductBasis (standardProductBasis (lexKey_pi.le.trans l'))) (P.eq_zero_of_zsmul_eq_zero (hundred_le_lam (hundred_le_lam B))) q (complex_invariant_mono z (standardProductBasis (standardProductBasis le_rfl)))) (AlgebraicHeight.iterate_le_A_one_of_large (hundred_le_lam (hundred_le_lam B)))
theorem exists_mul_and_card_le {F : ℕ → ℕ} (hGrowth38 : MonotoneWithAckermannLowerBound F) (exists_model_with_given_periods : ScaleAtLeast65536 R) {σ : Type} [Fintype σ] {k i w r m : ℕ} (_ : k ≤ R) (_ : i ≤ R) (_ : w ≤ R)
    (c : Fintype.card σ ≤ R) (_ : r ≤ R) (_ : m ≤ R) : ∃ d, 1 + (k * i + w * (i * 1)) = d ∧ d ≤ F R ∧ (w + k) * d ≤ F R ∧
      Fintype.card σ + Fintype.card (Fin r) ≤ F R ∧ Fintype.card (Fin r × (Fin m → σ)) ≤ F R := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  generalize Fintype.card σ = c at *
  refine ⟨_, rfl, le_trans ?_ (hGrowth38.le R), le_trans ?_ (hGrowth38.le R), le_trans ?_ (hGrowth38.le R), le_trans ?_ (hGrowth38.le R)⟩ <;>
  repeat' first | exact standardProductBasis ‹_› | exact constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply Setup6.ad exists_model_with_given_periods | apply segmentProfile exists_model_with_given_periods | apply scale2 exists_model_with_given_periods
theorem combined_bound_of_structural_inputs (go : ZilberPink3.UniformThetaBoundsAndRelations) (lv : PureShimura2.F.CanonicalHeights2) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (nu : HasLocalProductExpansion.NumericalBounds) (cl : ThetaCoordinateBounds.SchemeClassFromZeroBound) : ShimuraComponentBounds.H.nearbyFixedPointAssembly := by
  intro siegel_height_statement_assembly _ _ relation_consequence_of_bounds _ hRelation hHeight F S hGrowth38 nm hPaired val g D ρ π s M R hEight hScale scaleMatReal sd h1
  obtain ⟨⟨hGo, -⟩, hT⟩ := (go g M (hEight.mono (by decide) le_rfl)).pure
  have hRM : logT M R := ⟨hEight.1, hEight.dvd_of_le (by norm_num) (GrowthBounds.le_E_of_le 8 (by omega)), hGo.le.1.trans hScale⟩
  obtain ⟨Λ, k, m, H, t, hLambda, km, ht, H0, hBounds⟩ := siegel_height_statement_assembly g D ρ π s M _ R hGo.grading_rep hRM.2.1 sd.1 scaleMatReal hRM.2.2 sd.2.1.1
  obtain ⟨rr, ⟨w, hW, ⟨𝒯, b, -⟩, hRr, hRr2, -, full⟩, -⟩ := nm.nm D M R sd hRM
  obtain ⟨e, e1, hE⟩ := hRelation g M _ hGo hT
  replace val : ThetaCoordinateBounds.Val F D R ((S.C D).θ M) := val D M R sd hRM
  generalize (S.C D).θ M = θ at *
  have Q := (hPaired D R sd).1
  have hLe := (grading_rep (D := D) hRM.1 hRM.2.1).1
  have hRelIndexNe : Λ.relIndex (D.level2 M) ≠ 0 := fun e => hLambda.2.1.ne' (Subgroup.relIndex_eq_zero_of_le_right hLe e)
  have u := le_apply_of_ground_relation hGrowth38
  have hRelIndex := le_of_le_ack hGrowth38 ((Subgroup.relIndex_le_of_le_right hLe hLambda.2.1.ne').trans hLambda.2.2)
  have k1_2 := le_of_le_ack hGrowth38 (le_self_add.trans km)
  have m1 := le_of_le_ack hGrowth38 (le_add_self.trans km)
  have c1 : Fintype.card (LayeredIndex g M) ≤ F R := (show _ = M ^ (2 * g) by simp [two_mul]).trans_le (hGo.le.2.trans (hScale.trans (u R)))
  obtain ⟨d, hd, hD1, hD2, c2, hFinite⟩ := exists_mul_and_card_le hGrowth38 (sd.1.trans (u R)) k1_2 hRelIndex hW c1 rr m1
  have hF4 : F (F R) ≤ F^[4] R := (u _).trans (u _)
  have u0 : R ≤ F (F R) := (u _).trans (u _)
  have exists_model_with_given_periods : ScaleAtLeast65536 (F^[4] R) := sd.1.trans (u0.trans hF4)
  have n0 : ∀ y ∈ D.X, (fun I : Fin m → LayeredIndex g M => H y * ∏ l, thetaConstantAtLevel M (t y) (I l)) ≠ 0 := fun y o z => by
    obtain ⟨j, P, hPPos, p, n, -⟩ := hBounds.boundedCoannihilator y o
    exact n (by simpa [z, hPPos.ne'] using MixedShimura2.toFiltration_smul2 p 0 0)
  have f1 : ∀ i : _ × (Fin m → LayeredIndex g M), (fun y => θ y i.1 * (H y * ∏ l, thetaConstantAtLevel M (t y) (i.2 l))) ∈ invariantFormsSubmodule Λ (w + k) := fun i =>
    ⟨mul_mem (s := HasLocalProductExpansion.hFinMod D) (hRr2 _).1 (hBounds.coordForm.2.2.2.2 _).1, fun γ o y v => (congrArg₂ (· * ·) ((hRr2 _).2 γ (hBounds.coordForm.2.2.2.1.1 o) y v)
      ((hBounds.coordForm.2.2.2.2 _).2 γ o y v)).trans ((mul_mul_mul_comm _ _ _ _).trans (congrArg (· * _) (pow_add _ _ _).symm))⟩
  refine ⟨_, complex_invariant_mono (complexity_of_coordinate_product_map (hundred_le_lam (hundred_le_lam exists_model_with_given_periods)) (standardProductBasis (standardProductBasis (c2.trans hF4))) (standardProductBasis (standardProductBasis (m1.trans ((u _).trans hF4)))) (standardProductBasis (standardProductBasis (hFinite.trans hF4)))
    (cl _ _ {y | fiberTranslationCentralizer D (F (F (F R))) y} (fun y i => θ y i.1 * (H y * ∏ l, thetaConstantAtLevel M (t y) (i.2 l))) d (A 37 (F^[4] R)) (hundred_le_lam exists_model_with_given_periods) (standardProductBasis (hFinite.trans hF4))
      (standardProductBasis (hD1.trans hF4)) fun y c => ?_)) (outputMatrix hGrowth38 (i := 4) (j := 41) (by rw [A_comp_eq_add, A_comp_eq_add, A_comp_eq_add, A_comp_eq_add])), ?_⟩
  · refine A_comp_eq_add (j := 1) (k := 36) ▸ bounded_proj_coords_product (hundred_le_lam exists_model_with_given_periods) ((val _ (u0.trans (u _)) y c).mono (standardProductBasis le_rfl)) ⟨n0 y c.1.1, ?_⟩
    obtain ⟨τ, o, rfl⟩ := s.2.2.2.2.1.2.2 c.1.1
    have z := u0.trans hF4
    obtain ⟨K, k1_2, k2, -, a, a0, hA⟩ := hE _ _ (hScaledBound relation_consequence_of_bounds s exists_model_with_given_periods (sd.2.1.1.trans z) (scaleMatReal.trans z) (fun i => matrix_height_bound_mono2 (h1 i) z) o (c.mono (u _)))
    have v := scale2 (j := 31) exists_model_with_given_periods (Setup6.ad (j := 30) (b := 2) exists_model_with_given_periods le_rfl (constantLift exists_model_with_given_periods (by decide))) (up (e1.trans (ThetaCoordinateBounds.ack_monotone 30 (hScale.trans z))))
    refine ⟨a ^ m / H (π τ), div_ne_zero (pow_ne_zero _ a0) (H0 _ c.1.1), fun I => ?_⟩
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ c.1.1), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    exact AlgebraicHeight.alg_bound_mono (AlgebraicHeight.bounded_prod3 ((Finset.card_fin m).trans_le (standardProductBasis (standardProductBasis (m1.trans ((u _).trans hF4))))) fun l _ => hHeight _ K _ (hundred_le_lam exists_model_with_given_periods) k1_2.2.1
      (k2.trans v) (hA (I l)).1 (W.CramerKernelSpan.mono (hA _).2 (by exact_mod_cast v))) ((AlgebraicHeight.iterate_le_A_one_of_large (hundred_le_lam (hundred_le_lam exists_model_with_given_periods))).trans_eq (by rw [A_comp_eq_add, A_comp_eq_add]))
  rintro τ o y p _ _ ⟨a, a0, rfl⟩ ⟨c, c0, rfl⟩
  have x := s.2.2.2.2.1.1 o
  have a1 := div_ne_zero (pow_ne_zero m a0) (H0 _ x)
  have v : ∀ I : Fin m → LayeredIndex g M, ∏ l, (a • thetaConstantAtLevel M τ) (I l) = a ^ m / H (π τ) * (H (π τ) * ∏ l, thetaConstantAtLevel M (t (π τ)) (I l)) := fun I => by
    rw [← mul_assoc, div_mul_cancel₀ _ (H0 _ x), ht τ o, ← Fin.prod_const, ← Finset.prod_mul_distrib]; rfl
  simp only [v]
  refine ⟨fun h => ?_, fun ⟨γ, i, _, q, e⟩ j l P hP z => ?_⟩
  · obtain ⟨γ, i, r, hrZeroCond, e⟩ := eq_of_comp_equiv_symm_eq lv ho nu hRelIndexNe hRr one_pos n0 full (fun _ _ => ⟨1, fun _ _ => one_ne_zero, fun P q => by
      simpa using homogeneous_eval_mem_mul_grade hBounds.coordForm.2.2.2.2 q⟩) p (smul_ne_zero c0 (b.model.ne y p)) (smul_ne_zero a1 (n0 _ x))
        fun P q z => h _ hd.le P q fun y c => z y c.1.1
    obtain ⟨δ, j, _, rfl, e'⟩ := hBounds.sep _ x _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms lv i p) ⟨r⁻¹ * _, mul_ne_zero (inv_ne_zero hrZeroCond) a1, by
      rw [mul_smul, e, inv_smul_smul₀ hrZeroCond]⟩
    obtain ⟨r, hrZeroCond, e⟩ := (b.sep y p _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms lv i p)).2 ⟨γ, i, rfl⟩
    obtain ⟨r', r1, e''⟩ := (b.sep _ x _ (HasLocalProductExpansion.arithmeticAction_mem_of_terms lv i p)).2 ⟨δ, j, e'⟩
    exact ((b.sep _ x y p).1 ⟨r⁻¹ * r', mul_ne_zero (inv_ne_zero hrZeroCond) r1, by rw [mul_smul, ← e'', e, inv_smul_smul₀ hrZeroCond]⟩).imp
      fun γ i => ⟨i.1, _, rfl, i.2⟩
  obtain ⟨r, -, e⟩ := (b.sep _ x y p).2 ⟨γ, i, q ▸ e⟩
  refine (congrArg (eval · P) (funext fun i => ?_)).trans ((MixedShimura2.toFiltration_smul2 hP (c * r * (a ^ m / H (π τ))) _).trans (mul_eq_zero_of_right _
    (Q.growthBound_scale _ u0 Λ _ ((Nat.mul_le_mul_left _ l).trans hD2) _ (ThetaCoordinateBounds.subgroup_bound_mono hLambda ((le_of_le_ack hGrowth38 le_rfl).trans (u _))) (mem_coefficientSpace_iff2.2 (homogeneous_eval_mem_mul_grade f1 hP)) z _ x)))
  simp only [e, Pi.smul_apply, smul_eq_mul]
  ring
end PureShimuraBounds2.HomogeneousEvaluationBounds
