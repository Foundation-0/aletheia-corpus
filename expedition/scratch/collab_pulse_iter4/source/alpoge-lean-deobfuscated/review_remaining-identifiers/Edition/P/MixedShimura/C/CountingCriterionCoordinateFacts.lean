/- Reading edition
Proves analyticity of period coordinate maps and truncated theta values, unit valuation
facts, and properties of points in a counting set, including integrality of scaled
truncated values.
-/

import P.MixedShimura.V.ValuationBoundForTruncatedPowerSpans
import P.Siegel.C.CongruenceAndFinalAssembly
import P.Siegel.V.ValuationsAndThetaTransformations
import P.Siegel.V.ValuationTransferForGeneratedField
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}

theorem pos_of_level_witness (h : Lw g M) : 0 < M := let ⟨_, _, h, _⟩ := h.2.1 g (.inl rfl); h.grading_rep.1
theorem weighted_sum_submatrix_eq_cond (j : Bool) (A B : CoordinateFamily (g + r)) : (reindexedBlockDiagonal A B).submatrix (finiteIndex j) (finiteIndex j) = cond j B A := by
  ext a b; cases j <;> simp [reindexedBlockDiagonal, finiteIndex]
theorem covariant_matrix_analytic (j : Bool) (v : Point3 (augmentedCoordinates g r)) :
    AnalyticAt ℂ (fun v : Point3 (augmentedCoordinates g r) => (fun a b => principalSymmetricBlock j v a b : Fin (g + r) → Fin (g + r) → ℂ)) v := by
  refine AnalyticAt.pi fun a => AnalyticAt.pi fun b => ?_
  simp only [principalSymmetricBlock, sym, submatrix_apply, of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : AnalyticUniformization.archimedeanSum (augmentedCoordinates g r) => ℂ) _).analyticAt v
theorem rank_structure_analytic (b1 : hBOne) (j : Bool) {v : Point3 (augmentedCoordinates g r)} (h : principalSymmetricBlock j v ∈ siegelBlockMatrices g r) (y : SymplecticIndex (g + r) → ℚ) :
    AnalyticAt ℂ (fun v => rankStructure (principalSymmetricBlock j v) y) v :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => rankStructure (Matrix.of T') y)
    (f := fun v a b => principalSymmetricBlock j v a b) (((b1 g r).1 _ h).2.2.1 y) (covariant_matrix_analytic j v)
theorem truncated_power_analytic (b1 : hBOne) (j : Bool) {v : Point3 (augmentedCoordinates g r)} (h : principalSymmetricBlock j v ∈ siegelBlockMatrices g r) {c₀ : LayeredIndex g M}
    (h0 : MixedShimura2.co M (principalSymmetricBlock j v) (none, c₀) ≠ 0) (L : ℕ) (a : AuxVar2 (g + r)) : AnalyticAt ℂ (fun v => hom_isSaturated_mono L c₀ (principalSymmetricBlock j v) a) v :=
  (rank_structure_analytic b1 j h _).div (rank_structure_analytic b1 j h _) h0
theorem sum_abs_upper_tail_le {L : ℕ} {a : AuxVar2 (g + r)} (h : BoundedWittIndex L a) : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r := by
  obtain ⟨b, ⟨o, μ, h1, h2⟩, h3⟩ := h
  have : ∀ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L := fun j => by
    have v : pairIndicator o j = 0 ∨ pairIndicator o j = 1 := by
      cases o with
      | none => exact .inl rfl
      | some p => simp only [pairIndicator, Option.elim]; split_ifs <;> simp
    have e := h2 j
    rw [h3, abs_mul]
    rcases v with v | v <;> rw [v] at e
    · rw [show b _ = 0 by exact_mod_cast e.trans (mul_zero _)]; simp
    · rw [show b _ = μ by exact_mod_cast e.trans (mul_one _)]; norm_num; exact h1
  simpa [mul_comm] using Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => this j
theorem isTagged_map_mono {F F' : Type} [Field F] [Field F'] {A : Subring F} (φ : A →+* F') {I : RefinementWitness g r M m} {C X : ℕ}
    {ξ : Fin m → F} (hξ : ∀ i, ξ i ∈ A) {t : CaseIndex g r M} (h : Is I C X ξ t) : Is I C X (fun i => val φ (ξ i)) t := by
  have pr : ∀ (s : Finset (PreservesUpper g r M)) (f : PreservesUpper g r M → Fin m) i, ξ i * ∏ c ∈ s, ξ (f c) = 1 →
      val φ (ξ i) * ∏ c ∈ s, val φ (ξ (f c)) = 1 := fun s f i e => by
    rw [← FrobeniusProjectiveFiltration.val_prod φ s fun c _ => hξ (f c), ← FrobeniusProjectiveFiltration.val_mul52 φ (hξ _) (prod_mem fun c _ => hξ _), e, FrobeniusProjectiveFiltration.val_one2]
  rcases t with ⟨U, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨h1, pr _ _ _ h2, pr _ _ _ h3, by simp only [h4, FrobeniusProjectiveFiltration.val_sub19 φ (hξ _) (hξ _)], fun c => by
      simp only [← FrobeniusProjectiveFiltration.val_sub19 φ (hξ _) (hξ _), ← FrobeniusProjectiveFiltration.val_mul52 φ (hξ _) (hξ _), h5]⟩
  · obtain ⟨h1, h2, h3, h4, h5, hConditionalEq, h7, hFinalCondition⟩ := h
    exact ⟨h1, h2, h3, by simp only [h4], fun c => by simp only [h5], fun c hc => by simp only [hConditionalEq c hc, FrobeniusProjectiveFiltration.val_zero2],
      fun c hc => ⟨by simp only [← FrobeniusProjectiveFiltration.valuation_pow2 φ (hξ _), ← FrobeniusProjectiveFiltration.val_mul52 φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1],
        by simp only [← FrobeniusProjectiveFiltration.val_mul52 φ (hξ _) (hξ _), (h7 c hc).2, FrobeniusProjectiveFiltration.val_one2]⟩, hFinalCondition⟩
theorem valuation_eq_one_of_prod_unit {O : ValuationSubring ℂ} {ι : Type} {s : Finset ι} {f : ι → ℂ} {x : ℂ} (hx : O.valuation x ≤ 1)
    (hf : ∀ i, O.valuation (f i) ≤ 1) (e : x * ∏ i ∈ s, f i = 1) {i : ι} (hi : i ∈ s) : O.valuation (f i) = 1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ hi, mul_left_comm] at e
  refine Siegel2.uniformHeightOrSubspace.R.valuation_eq_one_of_mul_eq_one6 (hf i) ?_ e
  rw [map_mul, map_prod]
  exact mul_le_one' hx (Finset.prod_le_one' fun _ _ => hf _)

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : RefinementWitness g r M m} {c₀ : LayeredIndex g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {poly9 : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (SubFamily (augmentedCoordinates g r))}
  {ρ : Bool → Γ →* SubFamily (g + r)} {p : TM g r n m} {C' X Z N : ℕ} {t : CaseIndex g r M} {S : Fin m → ℂ} {ev : integralClosureSubring T →+* ℂ}
theorem counting_criterion_coordinates (C : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) (j : Bool) (hp : p ∈ 𝒮) : principalSymmetricBlock j p.2.1 ∈ siegelBlockMatrices g r ∧
    MixedShimura2.co M (principalSymmetricBlock j p.2.1) (none, c₀) ≠ 0 ∧
      ∀ k, p.2.2 (cond j (I.u' k) (I.u k)) = F.embed2 (MixedShimura2.co M) (none, c₀) (principalSymmetricBlock j p.2.1) k := by
  obtain ⟨a1, a2, a3, hFourthProperty, -, hLastProperty⟩ := (C.periodPoints2 p hp).1
  cases j
  exacts [⟨a1, a3, fun c => (hLastProperty c).1⟩, ⟨a2, hFourthProperty, fun c => (hLastProperty c).2⟩]
theorem covariant_matrix_action_eq (hUniformization8 : AnalyticUniformization.ActionCocycleIdentities) (hAux49 : ProductCompatibilityStatement) (C : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) (γ : Γ) (hp : p ∈ 𝒮) (j : Bool) :
    principalSymmetricBlock j (actFiber γ.1 p.2).1 = act2 (ρ j γ).1 (principalSymmetricBlock j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (hAux49 g r g r).2.1 _ _ ((C.intCast_mulVec_eq.grp γ).2.2 false) ((C.intCast_mulVec_eq.grp γ).2.2 true)
  have h1 := ((hUniformization8 _ p.2.1).2 γ.1 ((C.intCast_mulVec_eq.cast_val_of_dvd.mem p hp).2 _ γ.2)).2.1
  have h2 := h _ (counting_criterion_coordinates C false hp).1 _ (counting_criterion_coordinates C true hp).1
  rw [← (C.intCast_mulVec_eq.matrixBlock p hp).2, e, ← (C.intCast_mulVec_eq.grp γ).1, ← h1] at h2
  change (sym (act5 γ.1 p.2.1)).submatrix _ _ = _
  rw [h2, weighted_sum_submatrix_eq_cond]; cases j <;> rfl
theorem action_mul_apply (hUniformization8 : AnalyticUniformization.ActionCocycleIdentities) (C : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) (x a : Γ) (hp : p ∈ 𝒮) :
    actFiber (x * a).1 p.2 = actFiber x.1 (actFiber a.1 p.2) :=
  Prod.ext ((((hUniformization8 _ p.2.1).2 a.1 ((C.intCast_mulVec_eq.cast_val_of_dvd.mem p hp).2 _ a.2)).2.2.2 x.1).2) rfl
theorem counting_point_base_ne_zero (C : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) (hp : p ∈ 𝒮) : p.1 none ≠ 0 := fun e =>
  (C.intCast_mulVec_eq.cast_val_of_dvd.mem p hp).1 (by simp [complexify2, shiftedRenamedPoly, e])
theorem counting_rho_low_block_congr (C : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) (j : Bool) (γ : Γ) : CongruentMod 4 (castBlock (ρ j γ).1) 1 := fun a b =>
  dvd_trans (by norm_num) ((C.st j γ).2 a b)
theorem coordinate_mem_integral_closure (D : Datum2 I C' t S X Z T ξ ev N) (i : Fin m) : ξ i ∈ integralClosureSubring T := mem_closure_of_nat_mul_mem D.mod.pos (D.mod.hs i).1
theorem counting_point_properties (D : Datum2 I C' t S X Z T ξ ev N) (C : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) (hp : p ∈ 𝒮) : Is I C' X p.2.2 t ∧
    (∀ i, p.2.2 i ∈ integralClosureSubring p.1) ∧ ∀ Q : MvPolynomial (Fin m) ℤ, T 0 = ξ I.z * MvPolynomial.aeval ξ Q →
      p.1 none = p.2.2 I.z * MvPolynomial.aeval p.2.2 Q := by
  obtain ⟨-, φ, a, b⟩ := C.periodPoints2 p hp
  have b' : p.2.2 = _ := funext b
  refine ⟨b' ▸ isTagged_map_mono φ (coordinate_mem_integral_closure D) D.ty, fun i => ?_, fun Q hQ => ?_⟩
  · rw [a, b i]
    exact FrobeniusProjectiveFiltration.mem_rational_hull_iff.2 fun O h h' => FrobeniusProjectiveFiltration.mem_rational_hull_iff.1 (Siegel2.uniformHeightOrSubspace.R.ringHom_mem_integralClosure φ (coordinate_mem_integral_closure D i)) O
      (fun k => by simpa only [reindex_finSuccEquiv_apply] using h (finSuccEquiv n k)) h'
  · have := reindex_finSuccEquiv_apply (fun i => val φ (T i)) 0
    rw [finSuccEquiv_zero, ← a] at this
    rw [this, hQ, FrobeniusProjectiveFiltration.val_mul52 φ (coordinate_mem_integral_closure D _) (FrobeniusProjectiveFiltration.aeval_mem _ (coordinate_mem_integral_closure D) Q), FrobeniusProjectiveFiltration.val_aeval6 φ (coordinate_mem_integral_closure D), b']
theorem exists_exponent_integral_truncated (hi : TruncatedSpanValuationBound) (lw : Lw g M) (D : Datum2 I C' t S X Z T ξ ev N) (C : countingCurveCriterion I c₀ T ξ c Y poly9 𝒮 Γ ρ) : ∃ e₀ : ℕ → ℕ,
    ∀ p ∈ 𝒮, ∀ (j : Bool) (L k E : ℕ) (a : AuxVar2 (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k →
      (t.isLeft ∨ e₀ k ≤ E) → p.1 none ^ E * hom_isSaturated_mono L c₀ (principalSymmetricBlock j p.2.1) a ∈ integralClosureSubring p.1 := by
  obtain ⟨e, hi⟩ := hi
  refine ⟨fun k => X * (e * (k ^ 2 + 1)), fun p hp j L k E a hL ha hE => FrobeniusProjectiveFiltration.mem_rational_hull_iff.2 fun O h1 h2 => ?_⟩
  obtain ⟨ty, hCoordIntegral, hCoordCondition⟩ := counting_point_properties D C hp
  obtain ⟨p1, p2, hPointCondition⟩ := counting_criterion_coordinates C j hp
  have mem : ∀ i, p.2.2 i ∈ O := fun i => FrobeniusProjectiveFiltration.mem_rational_hull_iff.1 (hCoordIntegral i) O h1 h2
  have le : ∀ i, O.valuation (p.2.2 i) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (mem i)
  have hValNoneLeOne : O.valuation (p.1 none) ≤ 1 := (O.valuation_le_one_iff _).2 (h1 _)
  have v2 : O.valuation 2 = 1 := Siegel2.uniformHeightOrSubspace.R.valuation_eq_one_of_mul_eq_one6 (b := 2⁻¹) ((O.valuation_le_one_iff _).2 (by simpa using h2 2))
    ((O.valuation_le_one_iff _).2 (by simpa using h2 2⁻¹)) (by norm_num)
  have key := fun B hB hU => hi g r M c₀ lw.1 (pos_of_level_witness lw) _ p1 O B p2 v2 hB (fun c => hPointCondition c ▸ mem _) hU L k a hL ha
  rw [← O.valuation_le_one_iff, map_mul, map_pow]
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, o, c₁⟩
  · refine mul_le_one' (pow_le_one' hValNoneLeOne _) ((key 1 le_rfl ⟨U, ty.1, fun c hc => ?_⟩).trans_eq (one_pow _))
    rw [one_mul, ← hPointCondition]
    cases j
    exacts [(valuation_eq_one_of_prod_unit (le _) (fun _ => le _) ty.2.1 hc).ge, (valuation_eq_one_of_prod_unit (le _) (fun _ => le _) ty.2.2.1 hc).ge]
  · obtain ⟨-, hOneLeFirstIndex, hThreeLeTwoPowFirstIndex, -, hOneLeCo, -, hKMulCoLeAux, ⟨U, u1, hUBound⟩, -⟩ := ty
    obtain ⟨Q, -, hQ⟩ := D.div
    have hValNonePowPos : 0 < O.valuation (p.1 none) ^ X := pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (counting_point_base_ne_zero C hp))) _
    have wz : O.valuation (p.1 none) ≤ O.valuation (p.2.2 I.z) := by
      rw [hCoordCondition Q hQ, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (FrobeniusProjectiveFiltration.aeval_mem O mem Q))
    have := key _ ((one_le_inv₀ hValNonePowPos).2 (pow_le_one' hValNoneLeOne X)) ⟨U, u1, fun c hc => by
      have hc' := hKMulCoLeAux c (Finset.disjoint_left.1 hUBound hc)
      have e1 : p.2.2 (cond j (I.u' c) (I.u c)) = p.2.2 (I.u c) := by cases j; exacts [rfl, hOneLeCo c]
      have e2 := congrArg O.valuation hc'.1
      rw [map_pow, map_mul, map_pow, Siegel2.uniformHeightOrSubspace.R.valuation_eq_one_of_mul_eq_one6 (le _) (le _) hc'.2, mul_one] at e2
      rw [le_inv_mul_iff₀ hValNonePowPos, mul_one, ← hPointCondition, e1]
      calc _ ≤ O.valuation (p.2.2 I.z) ^ X := pow_le_pow_left' wz X
        _ ≤ O.valuation (p.2.2 I.z) ^ o c := pow_le_pow_right_of_le_one' (le _) (hThreeLeTwoPowFirstIndex c)
        _ ≤ _ := e2 ▸ (pow_le_pow_right_of_le_one' (le _) hOneLeFirstIndex).trans_eq (pow_one _)⟩
    refine (mul_le_mul' (pow_le_pow_right_of_le_one' hValNoneLeOne (hE.resolve_left (by simp))) this).trans_eq ?_
    rw [pow_mul, ← mul_pow, mul_inv_cancel₀ hValNonePowPos.ne', one_pow]
end
end MixedShimura2.Special2.OrbitCountingAndSpecialization
