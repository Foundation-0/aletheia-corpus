/- Reading edition
Combines several previously established intermediate statements, together with curve and
place hypotheses, to derive two further top-level statements of the formalized argument.
-/

import P.MixedShimura.E.ExplicitConstantsForAuxiliaryLemmas
import P.MixedShimura.G.GeometricBaseChangeAtPlaces
import P.MixedShimura.C.CoordinateRecoveryAtValuations
set_option autoImplicit false
noncomputable section

section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
open NumberField
open Siegel2.uniformHeightOrSubspace.AnalyticRigidity (encodedChartWitness)
set_option maxHeartbeats 600000 in
theorem statement_from_place_inputs (hBase49 : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (h0 : GlobalSections2) : NumberFieldPlaceStatement → LocalPlaceRelationStatement → GaloisThetaActionStatement → GaloisTransportOfNormalizer → Siegel2.uniformHeightOrSubspace.CartanConjugacy → WeightedTensor → isBoundedMeasurable2 → ConjugatePlaceStatement := by
  intro hC h1 hThetaGalois isActiveSlot hBound wt hM g M lw r R₀ hB₀ hg₀ hr₀ hrPos6 hTower4
  have M0 := pos_of_level_witness lw
  classical
  obtain ⟨m, I, hMEq3, hI⟩ := refinement_witness_explicit_size g r M
  have hRBound12 := ZilberPink3.R.card_paired_coord_index_le hB₀ hg₀ hr₀ hrPos6
  have hRBound2_2 := ZilberPink3.R.card_layered_index_le hB₀ hg₀ hrPos6
  have hMLe6 : m ≤ GrowthBounds.E 2 R₀ := (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hB₀ ?_) (by norm_num); rw [hMEq3]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide))
  clear hMEq3
  obtain ⟨C, c, hCBound13, hCPos10, hC⟩ := hC g r M m lw _ (hB₀.E 2) (GrowthBounds.le_E_of_le 2 hg₀) (GrowthBounds.le_E_of_le 2 hr₀) (GrowthBounds.le_E_of_le 2 hrPos6) hMLe6
    (hTower4.mono (GrowthBounds.le_E _ _))
  rw [GrowthBounds.E_comp] at hCBound13 hCPos10 hC
  obtain ⟨N₀, hN0Bound, diag⟩ := explicit_threshold_small_admissible hBase49 l g r
  obtain ⟨c', 𝒯, hRelation3, -⟩ := lw.2.1 g (.inl rfl)
  have blockSumEmbedding := hM g r M c' 𝒯 hRelation3
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (LayeredIndex g M × Finset (PreservesUpper g r M) × PreservesUpper g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (PreservesUpper g r M) = q := ⟨_, rfl⟩
  have hDimBound4 : n ≤ GrowthBounds.E 2 R₀ := (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hB₀ ?_) (by norm_num); rw [← hn, Fintype.card_prod, Fintype.card_prod, Fintype.card_finset]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide))
  rw [hq] at hRBound12
  obtain ⟨boundPoly, hParamEq4, hBoundSpec⟩ := ((((GrowthBounds.PolyBoundedBy.const 2).mul GrowthBounds.PolyBoundedBy.id2).mul (GrowthBounds.PolyBoundedBy.const (n * (m * (q + 6))))).add (GrowthBounds.PolyBoundedBy.const 2)).ex
  have hParamLe2 : boundPoly ≤ GrowthBounds.E 70 R₀ := (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 2) hB₀ ?_) (by norm_num); rw [hParamEq4]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide))
  obtain ⟨e, heBound8, he⟩ := GrowthBounds.PolyBoundedBy.ex <| (GrowthBounds.PolyBoundedBy.const (M + 1 + N₀)).add ((GrowthBounds.PolyBoundedBy.const (n + 1)).mul
    (((((GrowthBounds.PolyBoundedBy.const 2).mul GrowthBounds.PolyBoundedBy.id2).mul (GrowthBounds.PolyBoundedBy.const (n * (m * (q + 6))))).add (GrowthBounds.PolyBoundedBy.const 2)).pow c))
  refine ⟨2 * e, (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 68) hB₀ ?_) (by norm_num); rw [heBound8, hN0Bound]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)),
    fun A A2 => ?_⟩
  clear heBound8 hN0Bound hParamEq4 hRBound12 hRBound2_2 hMLe6 hCBound13 hCPos10 hDimBound4
  obtain ⟨a, hAMem5, a2, a1, top⟩ := ceil_pow_bound_explicit A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have w0 : (0 : ℝ) ≤ (P : ℝ) ^ c := pow_nonneg (Nat.cast_nonneg _) _
  have hWidthBound : (0 : ℝ) ≤ n * (P : ℝ) ^ c := mul_nonneg (Nat.cast_nonneg _) w0
  have hMNonneg24 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hN0Nonneg : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, hBSpec, hC⟩ := hC P (by omega)
  refine ⟨B, hAMem5 ▸ GrowthBounds.up (ZilberPink3.R.shift (hB₀.E 70) (GrowthBounds.E_mono_index (by norm_num) _) hParamLe2
    ((hP.symm.trans_le (hBoundSpec a a2)).trans Nat.lt_two_pow_self.le) hBSpec), fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
  clear hBSpec hParamLe2 hBoundSpec
  have hBound65 := ht_nonneg y
  have t0 : 0 ≤ ht y / A := by positivity
  have emp : T' ∈ orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T) → LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧
      (maximalThetaAtPlace M T' O ∧ ¬ DiagonalTorsion M ⊥ T' O) ∧ (T' ∉ orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T) ∨ DiagonalTorsion M 𝔲 T' O)) (ht y / A + A ^ (2 * e)) :=
    fun h => local_weight_of_never (by positivity) fun O ⟨_, p, q⟩ => q.elim (· h) fun ⟨χ, x, _, t⟩ =>
      p.2 ⟨χ, x, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [pairIndicatorQuadraticValue], t⟩
  by_cases eq : coordinateRatio (MixedShimura2.co M T') = coordinateRatio (MixedShimura2.co M T)
  · obtain ⟨x, hx⟩ := (blockSumEmbedding.off T hy.1).2 none
    obtain ⟨γ, g1, g2⟩ := blockSumEmbedding.sep T hy.1 T' hy'.1 (proportional_of_coordinate_ratios_eq (fun z => hx (congrFun z _)) eq)
    exact ⟨.inr (g2 ▸ diag 𝔲 γ _ (fixes_low_of_mem_level_group l g1) (by linarith) T hy.1), .inl (emp ⟨γ, g1, T, mem_own_lie_domain _ hy.1, g2⟩)⟩
  by_cases out : ∃ t, SegmentOutputs (M := M) 𝔲 (P ^ c) B T T' (.inl t)
  · obtain ⟨t, o⟩ := out
    obtain ⟨nb, 𝔫, n1, -, hIdealCondition, hIdealBound, γ, g1, T₁, g2, hGammaSpec⟩ := segment_outputs_mono o (by linarith : (P : ℝ) ^ c ≤ A ^ (2 * e))
    refine ⟨.inr nb, or_iff_not_imp_left.2 fun h => ⟨𝔫, n1, hIdealBound, fun s => h (emp ?_), hIdealCondition⟩⟩
    have := translate_mem_special_of_mem hBase49 l (fixes_low_of_mem_level_group l g1) 𝔲 hy'.1 (s g2)
    rw [← hGammaSpec] at this
    exact ⟨γ⁻¹, inv_mem g1, _, ⟨arithmeticAction_mem_of_terms hBase49 l (fixes_low_of_mem_level_group l g1) hy'.1, by simpa using neg_mem this.2⟩,
      (arithmetic_action_inv_apply2 hBase49 l (fixes_low_of_mem_level_group l g1) hy'.1).symm⟩
  obtain ⟨H, hb, hH⟩ := exists_height_scale_bound y
  have alg : ∀ x : k, IsAlgebraic ℚ (x : ℂ) := fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  have hOneLeZ2 : Special2.seq2 M ^ (8 * M ^ 2) = 1 := Siegel2.uniformHeightOrSubspace.R.exp_pow_eq_one M0
  have hDenomNeZero : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ i, LaurentPoly k (hSizeBound8 y y' i) ((m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) := by
    rintro ⟨c₀, U, c₁⟩
    by_cases ex : ∃ O, hSizeBound8 y y' (c₀, U, c₁) O
    swap
    · exact local_weight_of_never (by positivity) (not_exists.1 ex)
    obtain ⟨O₁, v₁, tr, ne, -, un₁, -, σ₁, i₁, s₁⟩ := ex
    obtain ⟨u, hu₁⟩ : ∃ u : PreservesUpper g r M → k, ∀ x, y (x, none, c₀) = u x := ⟨_, fun _ => rfl⟩
    obtain ⟨u', hu₂⟩ : ∃ u' : PreservesUpper g r M → k, ∀ x, y' (x, none, c₀) = u' x := ⟨_, fun _ => rfl⟩
    have hEval35 : ∀ x, (u x : ℂ) = F.embed2 (MixedShimura2.co M) (none, c₀) T x := fun x => hu₁ x ▸ hy.2.2 _
    have hUAltCastEq : ∀ x, (u' x : ℂ) = F.embed2 (MixedShimura2.co M) (none, c₀) T' x := fun x => hu₂ x ▸ hy'.2.2 _
    have bu : ∀ x, DegreeAndLogHeightBound H (u x) 1 := fun x => hu₁ x ▸ hb _
    replace s₁ : ∀ x, σ₁ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s₁ _
    have hUAltBound : ∀ x, DegreeAndLogHeightBound H (u' x) 1 := fun x => ⟨(bu x).1, (log_height_eq_of_automorphism h0 σ₁ (s₁ x)).trans_le (bu x).2⟩
    simp only [hu₁, hu₂] at ne un₁
    have hUAltNeZero : ∀ x ∈ U, u' x ≠ 0 := fun x h z => by simpa [z] using un₁ x h
    have u0 : ∀ x ∈ U, u x ≠ 0 := fun x h z => hUAltNeZero x h (by simpa [z] using (s₁ x).symm)
    obtain ⟨x₀, hx₀⟩ := tr.2 none
    have d : MixedShimura2.co M T (none, c₀) ≠ 0 := fun z => u0 _ hx₀ (Subtype.ext ((hEval35 _).trans (by rw [F.embed2, z, div_zero]; rfl)))
    have d' : MixedShimura2.co M T' (none, c₀) ≠ 0 := fun z =>
      hUAltNeZero _ hx₀ (Subtype.ext ((hUAltCastEq _).trans (by rw [F.embed2, z, div_zero]; rfl)))
    have z0 : u c₁ - u' c₁ ≠ 0 := sub_ne_zero.2 ne
    obtain ⟨ξ, yz, hYSpec8, hYData, hYAux, hYProp6, hYzEq, hyBound4, -, hYApprox⟩ := hI k (u c₁ - u' c₁) ⟨_, hy.2.1⟩ (∏ x ∈ U, u x)⁻¹
      (∏ x ∈ U, u' x)⁻¹ u u' (fun x => (u x - u' x) / (u c₁ - u' c₁)) fun _ => 0
    have hat : FieldInequalityAt I c₀ T T' fun i => ξ i :=
      ⟨hy.1, hy'.1, d, d', by simp only [hYSpec8], fun x => ⟨by simp only [hYProp6, hEval35], by simp only [hYzEq, hUAltCastEq]⟩⟩
    have his : Is I C P ξ (.inl (U, c₁)) := by
      refine ⟨tr, ?_, ?_, by rw [yz, hYProp6, hYzEq], fun x => by rw [yz, hYProp6, hYzEq, hyBound4, mul_div_cancel₀ _ z0]⟩
      · simp only [hYData, hYProp6]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 u0)
      · simp only [hYAux, hYzEq]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 hUAltNeZero)
    have hXiIs : Is I C P (fun i => (ξ i : ℂ)) (.inl (U, c₁)) :=
      ⟨tr, by simpa using congrArg (algebraMap k ℂ) his.2.1, by simpa using congrArg (algebraMap k ℂ) his.2.2.1,
        congrArg (algebraMap k ℂ) his.2.2.2.1, fun x => congrArg (algebraMap k ℂ) (his.2.2.2.2 x)⟩
    have hValuationEightMSqOne : O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) = 1 := by
      obtain ⟨j, hj⟩ : 8 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
      have le : ∀ x : ℕ, O₁.valuation (x : ℂ) ≤ 1 := fun x => (O₁.valuation_le_one_iff _).2 (natCast_mem O₁ x)
      refine le_antisymm (le _) ?_
      have : O₁.valuation ((M : ℂ) ^ 3) = O₁.valuation ((8 * M ^ 2 : ℕ) : ℂ) * O₁.valuation (j : ℂ) := by
        rw [← map_mul, pow_succ' _ 2]; congr 1; nth_rewrite 1 [hj]; push_cast; ring
      rw [map_pow, v₁, one_pow] at this
      exact this.trans_le (mul_le_of_le_one_right' (le j))
    obtain ⟨μ, mk, -⟩ := hThetaGalois g r M lw σ₁ c₀ T hy.1 T' hy'.1 d (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.galois_fixes_unit_roots i₁ hValuationEightMSqOne hOneLeZ2) fun x => by rw [← hEval35, ← hUAltCastEq, s₁]
    have hCardULe : U.card ≤ q + 6 := (hq ▸ Finset.card_le_univ U).trans (Nat.le_add_right _ _)
    refine valuation_bound_mono2 ((hC I c₀ _ T T' 𝔲 k ξ hat his (by rwa [yz]) hu (isActiveSlot g r σ₁ T T' μ 𝔲 mk hu).1).resolve_left
      fun o => out ⟨_, o⟩) ?_ (add_le_add_left (div_le_div_of_nonneg_right (hH m (q + 6) ξ (hYApprox (DegreeAndLogHeightBound H · (q + 6))
        (((bu _).sub2 (hUAltBound _)).mono (by omega)) ((bu c₁).of_logHeight_eq_zero (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.logHeight_root_of_unity_eq_zero hDenomNeZero (Subtype.ext hOneLeZ2)) _)
        (((bu c₁).abelianProd U bu).inv2.mono hCardULe) (((bu c₁).abelianProd U hUAltBound).inv2.mono hCardULe) (fun x => (bu x).mono (by omega))
        (fun x => (hUAltBound x).mono (by omega)) (fun x => (((bu x).sub2 (hUAltBound x)).isBetweenAt_of_affine ((bu _).sub2 (hUAltBound _))).mono (by omega))
        fun _ => (bu c₁).of_logHeight_eq_zero Height.logHeight₁_zero _)) (Nat.cast_nonneg _)) _)
    rintro O ⟨hValM2, -, -, m', hOCondition, hMax2, σ, hSigmaSpec, s⟩
    simp only [hu₁, hu₂] at m' hOCondition hMax2
    replace s : ∀ x, σ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s _
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => mem_of_inertia_image_mem hSigmaSpec (alg _) (s x ▸ m' x)
    have lt : ∀ x, O.valuation ((u x : ℂ) - u' x) < 1 := fun x => by
      rw [Valuation.map_sub_swap, ← s]; exact hSigmaSpec _ (alg _) (mem x)
    have un : ∀ x ∈ U, O.valuation (u x : ℂ) = 1 := fun x h => by
      rw [← sub_add_cancel (u x : ℂ) (u' x), Valuation.map_add_eq_of_lt_right _ (by rw [hOCondition x h]; exact lt x), hOCondition x h]
    have hXiMemO : ∀ i, (ξ i : ℂ) ∈ O := by
      refine hYApprox (fun x => (x : ℂ) ∈ O) (sub_mem (mem _) (m' _))
        ((O.valuation_le_one_iff _).1 (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.val_eval2_eq_zero O hDenomNeZero hOneLeZ2).le) ?_ ?_ mem m' (fun x => ?_) fun _ => zero_mem O
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one un]
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one hOCondition]
      · rw [← O.valuation_le_one_iff]; simpa using div_le_one_of_le₀ (hMax2 x) zero_le
    refine ⟨hXiMemO, by rw [yz]; exact lt c₁, fun O' e p j pp hjLe6 _ vp => ?_⟩
    obtain ⟨σ', hSigmaAltSpec, hσ'⟩ := hBound k O O' σ e.symm hSigmaSpec
    refine h1 g r M m lw I c₀ _ T T' _ C P 𝔲 (p ^ j) O' σ' hat hXiIs (fun i => alg _) hu
      (pp.odd_of_ne_two (by omega)).pow (by rw [map_mul, valuation_cast_eq_one_of_comap_eq e hValM2, Nat.cast_pow, map_pow, vp, one_pow, one_mul])
      (fun i => ?_) hSigmaAltSpec fun x => ?_
    · have : ξ i ∈ O.comap (algebraMap k ℂ) := hXiMemO i
      rwa [← e] at this
    · simp only [hYProp6, hYzEq]
      exact (hσ' _ (u x).2 (s x ▸ (u' x).2)).trans (s x)
  have main : LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧ maximalThetaAtPlace M T' O ∧ ¬ DiagonalTorsion M ⊥ T' O)
      (ht y / A + A ^ (2 * e)) := by
    refine valuation_bound_mono2 ((wt k).1 _ Finset.univ (fun o : Option _ => o.elim (fun O => O.valuation (M : ℂ) < 1) (hSizeBound8 y y'))
      (fun o => o.elim (Real.log M) fun _ => (m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) _ ?_ fun O _ h => ?_)
      (fun _ h => h) ?_
    · rintro (_ | i) -
      exacts [(wt k).2.1 M M0, cls i]
    · rcases ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt with v | v
      · obtain ⟨i, hi⟩ := exists_geometric_base_change_index M0 hy hy' ((blockSumEmbedding.off T' hy'.1).2 none) eq v h.1 h.2.1 h.2.2
        exact ⟨some i, Finset.mem_univ _, hi⟩
      · exact ⟨none, Finset.mem_univ _, v⟩
    · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      have := scaled_weight_fraction_le (n := n) (w := m * (q + 6)) (P := P) hBound65 A2 a1 (by omega)
      have := Real.log_le_self hMNonneg24
      linarith
  exact ⟨.inl main, .inl (valuation_bound_mono2 main (fun _ h => ⟨h.1, h.2.1⟩) le_rfl)⟩
end MixedShimura2.Special2.OrbitCountingAndSpecialization
end
section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
open NumberField
open Siegel2.uniformHeightOrSubspace.AnalyticRigidity (encodedChartWitness)
set_option maxHeartbeats 600000 in
theorem statement_from_place_and_minors (hBase49 : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (hM : isBoundedMeasurable2) : NumberFieldPlaceStatement → TameRamificationLevelStatement → WeightedTensor → hBOne → MaximalThetaPlaceStatement := by
  intro hC h2 wt hMBound g M lw r R₀ hB₀ hg₀ hr₀ hrPos6 hTower4
  classical
  have M0 := pos_of_level_witness lw
  obtain ⟨m, I, hMEq3, hI⟩ := refinement_witness_explicit_size g r M
  have hRBound12 := ZilberPink3.R.card_paired_coord_index_le hB₀ hg₀ hr₀ hrPos6
  have hRBound2_2 := ZilberPink3.R.card_layered_index_le hB₀ hg₀ hrPos6
  have hMLe6 : m ≤ GrowthBounds.E 2 R₀ := (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 1) hB₀ ?_) (by norm_num); rw [hMEq3]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide))
  clear hMEq3
  obtain ⟨C, c, hCBound13, hCPos10, hC⟩ := hC g r M m lw _ (hB₀.E 2) (GrowthBounds.le_E_of_le 2 hg₀) (GrowthBounds.le_E_of_le 2 hr₀) (GrowthBounds.le_E_of_le 2 hrPos6) hMLe6
    (hTower4.mono (GrowthBounds.le_E _ _))
  rw [GrowthBounds.E_comp] at hCBound13 hCPos10 hC
  obtain ⟨rootVal, n0, n1⟩ := exists_weight_encoding_dot_self r
  obtain ⟨c', 𝒯, hRelation3, hT⟩ := lw.2.1 g (.inl rfl)
  have blockSumEmbedding := hM g r M c' 𝒯 hRelation3
  obtain ⟨q₀, hq₀⟩ : ∃ q, Fintype.card (LayeredIndex g M) = q := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (PreservesUpper g r M) = q := ⟨_, rfl⟩
  have twoMulBound := (GrowthBounds.PolyBoundedBy.const 2).mul GrowthBounds.PolyBoundedBy.id2
  have scaledBound := (GrowthBounds.PolyBoundedBy.const (C + 1)).mul twoMulBound
  have pE := twoMulBound.add ((scaledBound.mul twoMulBound).mul (GrowthBounds.PolyBoundedBy.const r))
  have powBound := (GrowthBounds.PolyBoundedBy.const q₀).mul ((GrowthBounds.PolyBoundedBy.const q₀).mul (pE.pow q))
  have productBound := (((GrowthBounds.PolyBoundedBy.const 2).mul pE).add (GrowthBounds.PolyBoundedBy.const 1)).mul ((GrowthBounds.PolyBoundedBy.const 1).add (scaledBound.mul (GrowthBounds.PolyBoundedBy.const r)))
  have sumBound := ((twoMulBound.mul (powBound.mul ((GrowthBounds.PolyBoundedBy.const m).mul productBound))).add pE).add (GrowthBounds.PolyBoundedBy.const 2)
  rw [hq] at hRBound12
  rw [hq₀] at hRBound2_2
  obtain ⟨e, heBound8, he⟩ := GrowthBounds.PolyBoundedBy.ex <| (GrowthBounds.PolyBoundedBy.const (M + 1)).add ((powBound.add (GrowthBounds.PolyBoundedBy.const 1)).mul (sumBound.pow c))
  refine ⟨2 * e, (by refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 68) hB₀ ?_) (by norm_num); rw [heBound8]; repeat' first | exact GrowthBounds.Le.pairSub (GrowthBounds.up (by with_reducible assumption) (by norm_num)) | exact GrowthBounds.Le.pairSub (GrowthBounds.le_E_of_le _ (by with_reducible assumption)) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.max) | (apply GrowthBounds.Le.of_nat2; decide)),
    fun A A2 T k _ y hy => or_iff_not_imp_right.2 fun nd => ?_⟩
  clear heBound8 twoMulBound scaledBound pE powBound productBound sumBound hRBound12 hRBound2_2 hMLe6 hCBound13 hCPos10
  obtain ⟨a, a2, a1, top⟩ := exists_nat_pow_compare_bound A2
  replace top := top e _ (he a a2)
  obtain ⟨⟨U₀, u1, hProdNeZero⟩, hOffBound⟩ := blockSumEmbedding.off T hy.1
  have hLocalBound := fun O p => exists_coordinate_recovery (A := 2 * a) (O := O) (p := p) M0 hy ((hT _).1 u1) (Finset.prod_ne_zero_iff.1 hProdNeZero) n0
    (fun o => (n1 o).2) C (by omega)
  beta_reduce at top
  generalize 2 * a + (C + 1) * (2 * a) * (2 * a) * r = E at top hLocalBound
  generalize (C + 1) * (2 * a) = N₀ at top hLocalBound
  obtain ⟨n, hn⟩ : ∃ n, q₀ * (q₀ * E ^ q) = n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, (2 * E + 1) * (1 + N₀ * r) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * W)) + E + 2 = P := ⟨_, rfl⟩
  rw [hn, hW, hP] at top
  push_cast at top
  have w0 : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have hWidthBound : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have hMNonneg24 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  obtain ⟨B, -, hC⟩ := hC P (by omega)
  have hBound65 := ht_nonneg y
  obtain ⟨H, hb, hH⟩ := exists_height_scale_bound y
  have hOneLeZ2 : Special2.seq2 M ^ (8 * M ^ 2) = 1 := Siegel2.uniformHeightOrSubspace.R.exp_pow_eq_one M0
  have hDenomNeZero : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ (c₀ c₁ : LayeredIndex g M) (o : PreservesUpper g r M → ℕ), (∀ x, o x ≤ E) →
      LaurentPoly k (hVolumeBound (fun x => y (x, none, c₀)) rootVal C N₀ c₁ o) ((m * W : ℕ) * (ht y + 1) / P + P ^ c) := by
    intro c₀ c₁ o hOrder
    by_cases ex : ∃ O, hVolumeBound (fun x => y (x, none, c₀)) rootVal C N₀ c₁ o O
    swap
    · exact local_weight_of_never (by positivity) (not_exists.1 ex)
    obtain ⟨-, -, z0, hNum, ⟨b, hb₀⟩, cl, -⟩ := ex
    obtain ⟨z, hz⟩ : ∃ z, y ((none, c₁), none, c₀) = z := ⟨_, rfl⟩
    simp only [hz] at z0
    have intToComplex : (z : ℂ) ≠ 0 := fun e => z0 (Subtype.ext e)
    have d : MixedShimura2.co M T (none, c₀) ≠ 0 := fun e => intToComplex (by rw [← hz, hy.2.2, coordinateRatio, e, div_zero])
    have hS : (log z * N₀ / (Real.pi * Complex.I)) • (1 : CoordinateFamily r) ∈ baseChangeSubmodule ℂ (symmetricSpan r) := Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, Submodule.subset_span isSymm_one, Matrix.map_one _ Rat.cast_zero Rat.cast_one⟩)
    have sh := co_add_grid_corner l hMBound M span_closed_under_operations hy.1 hS
    have w₁ := (((l.hMatrixInput g r).2.2 T hy.1).2.2.2.2.2 _ span_closed_under_operations).2.2.2.ge ⟨_, hS, rfl⟩
    generalize T + idempotent_combination_mul g _ = T₁ at sh w₁
    replace sh : ∀ x, MixedShimura2.co M T₁ x = MixedShimura2.co M T x * z ^ (N₀ * rootVal x.1) := fun x => by
      have e : indexedQuadraticForm2 1 x.1 = rootVal x.1 := by
        have := congrArg (Rat.cast : ℚ → ℂ) (n1 x.1).1
        rw [indexedQuadraticForm2, one_mulVec]
        simpa [dotProduct] using this.symm
      have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [sh, indexed_quadratic_form_smul, e, Siegel2.ex]
      nth_rewrite 2 [← exp_log intToComplex]
      rw [← exp_nat_mul]
      congr 2; push_cast; field_simp
    have d₁ : MixedShimura2.co M T₁ (none, c₀) = MixedShimura2.co M T (none, c₀) := by rw [sh, n0]; simp
    have p₁ : specializationData4 M T₁ k fun i => y i * z ^ (N₀ * rootVal i.1.1) / z ^ (N₀ * rootVal i.2.1) := ⟨w₁.1, hy.2.1, fun i => by
      rw [coordinateRatio, sh, sh, ← div_mul_div_comm, ← mul_div_assoc]
      simp [hy.2.2, coordinateRatio]⟩
    obtain ⟨u, hu⟩ : ∃ u : PreservesUpper g r M → k, ∀ x, y (x, none, c₀) * z ^ (N₀ * rootVal x.1) = u x := ⟨_, fun _ => rfl⟩
    have hUEqZ : u (none, c₁) = z := by rw [← hu, hz, n0]; simp
    have u0 : ∀ x, u x = 0 ↔ y (x, none, c₀) = 0 := fun x => by rw [← hu, mul_eq_zero, or_iff_left (pow_ne_zero _ z0)]
    have hNeZeroOfCo : ∀ x, MixedShimura2.co M T x ≠ 0 → u x ≠ 0 := fun x h e => div_ne_zero h d
      ((hy.2.2 (x, none, c₀)).symm.trans (by rw [(u0 x).1 e]; rfl))
    have hEval35 : ∀ x, (u x : ℂ) = F.embed2 (MixedShimura2.co M) (none, c₀) T₁ x := fun x => by
      rw [F.embed2, d₁, sh, mul_div_right_comm, ← hu]
      simp [hy.2.2, coordinateRatio]
    have bu : ∀ x, DegreeAndLogHeightBound H (u x) (1 + N₀ * r) := fun x => hu x ▸ ((hb _).mul ((hz ▸ hb _ : DegreeAndLogHeightBound H z 1).pow _)).mono
      (by rw [mul_one]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (n1 _).2.1) 1)
    have hHeightBound : ∀ x, DegreeAndLogHeightBound H (u x) W := fun x => (bu x).mono (hW ▸ Nat.le_mul_of_pos_left _ (by omega))
    have hQuotHeight : ∀ x, DegreeAndLogHeightBound H (u x ^ o (none, c₁) / z ^ o x) W := fun x =>
      (((bu x).pow _).isBetweenAt_of_affine ((hUEqZ ▸ bu _ : DegreeAndLogHeightBound H z _).pow _)).mono (by
        rw [← add_mul, ← hW]; exact Nat.mul_le_mul_right _ (by have := hOrder x; have := hOrder (none, c₁); omega))
    obtain ⟨ξ, yz, hYSpec8, -, -, hYProp6, hYzEq, hyBound4, hInterp, hYApprox⟩ := hI k z ⟨_, hy.2.1⟩ 0 0 u u
      (fun x => u x ^ o (none, c₁) / z ^ o x) fun x => (u x ^ o (none, c₁) / z ^ o x)⁻¹
    have hat : FieldInequalityAt I c₀ T₁ T₁ fun i => ξ i := ⟨w₁.1, w₁.1, d₁ ▸ d, d₁ ▸ d, by simp only [hYSpec8],
      fun x => ⟨by simp only [hYProp6, hEval35], by simp only [hYzEq, hEval35]⟩⟩
    have his : Is I C P ξ (.inr (Finset.univ.filter fun x => u x = 0, o, c₁)) := by
      refine ⟨by simpa [hUEqZ] using z0, hNum, fun x => (hOrder x).trans (by omega), by rw [yz, hYProp6, hUEqZ], fun x => by rw [hYProp6, hYzEq],
        fun x h => by simpa [hYProp6] using h, fun x h => ⟨by rw [hYProp6, yz, hyBound4, mul_div_cancel₀ _ (pow_ne_zero _ z0)], ?_⟩,
        ⟨Finset.univ.filter fun x => ¬ u x = 0, ⟨⟨U₀, (hT _).1 u1, fun x h => Finset.mem_filter.2
          ⟨Finset.mem_univ _, hNeZeroOfCo _ (Finset.prod_ne_zero_iff.1 hProdNeZero x h)⟩⟩, fun o => (hOffBound o).imp fun x h =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hNeZeroOfCo _ h⟩⟩, (Finset.disjoint_filter_filter_not _ _ _).symm⟩,
        ⟨b, fun x h => (hb₀ x h).imp_left fun e => Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩⟩, N₀,
        fun x h => (n1 x.1).1 ▸ cl x fun e => h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (u0 _).2 e⟩)⟩
      rw [hyBound4, hInterp]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using h)) (pow_ne_zero _ z0))
    have hLogHeightZero := (hHeightBound (none, c₁)).of_logHeight_eq_zero (y := 0) Height.logHeight₁_zero W
    refine valuation_bound_mono2 ((hC I c₀ _ T₁ T₁ (symmetricSpan r) k ξ hat his (by rwa [yz]) span_closed_under_operations rfl).resolve_left
      fun o => nd (is_special_of_mem_mono hBase49 l hy.1 w₁ o (by linarith))) ?_ (add_le_add_left (div_le_div_of_nonneg_right
        (hH m W ξ (hYApprox (DegreeAndLogHeightBound H · W) (hUEqZ ▸ hHeightBound _) (hLogHeightZero.of_logHeight_eq_zero (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.logHeight_root_of_unity_eq_zero hDenomNeZero (Subtype.ext hOneLeZ2)) _) hLogHeightZero hLogHeightZero hHeightBound hHeightBound hQuotHeight
          fun x => (hQuotHeight x).inv2)) (Nat.cast_nonneg _)) _)
    rintro O ⟨hValM2, -, -, -, -, π, hPiNeZero, hValLt9, hMax2, ord⟩
    simp only [hz, hu, ne_eq, ← u0] at ord
    have hValPiNeZero : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun e => hPiNeZero (Subtype.ext e)
    have hValZEq : O.valuation (z : ℂ) = O.valuation (π : ℂ) ^ o (none, c₁) := hUEqZ ▸ ord _ (hUEqZ ▸ z0)
    have mem : ∀ x, (u x : ℂ) ∈ O := fun x => by
      by_cases e : u x = 0
      · rw [e]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, ord x e]; exact pow_le_one' hValLt9.le _
    have un : ∀ x, u x ^ o (none, c₁) / z ^ o x = 0 ∨ O.valuation ((u x ^ o (none, c₁) / z ^ o x : k) : ℂ) = 1 := fun x => by
      by_cases e : u x = 0
      · left; rw [e, zero_pow hNum.ne', zero_div]
      · right
        simp only [IntermediateField.coe_div, SubmonoidClass.coe_pow, map_div₀, map_pow]
        rw [ord x e, hValZEq, ← pow_mul, ← pow_mul, mul_comm]
        exact div_self (pow_ne_zero _ hValPiNeZero)
    refine ⟨hYApprox (fun x => (x : ℂ) ∈ O) (hUEqZ ▸ mem _) ((O.valuation_le_one_iff _).1 (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.val_eval2_eq_zero O hDenomNeZero hOneLeZ2).le)
      (zero_mem O) (zero_mem O) mem mem (fun x => ?_) fun x => ?_, by rw [yz, hValZEq]; exact pow_lt_one' hValLt9 hNum.ne',
      fun O' e p j pp hjLe6 _ vp => ?_⟩
    · rcases un x with e | e
      · rw [e]; exact zero_mem O
      · exact (O.valuation_le_one_iff _).1 e.le
    · rcases un x with e | e
      · rw [e, _root_.inv_zero]; exact zero_mem O
      · rw [← O.valuation_le_one_iff, IntermediateField.coe_inv, map_inv₀, e, _root_.inv_one]
    have s := target_matches e
    obtain ⟨N, s', hAdjointPairs, hkAddTwo, hLower, hWeightedMulLe⟩ := h2 g r M lw c₀ T₁ k _ (symmetricSpan r) p j (o (none, c₁)) O' z π p₁ (d₁ ▸ d) span_closed_under_operations pp (by omega)
      (by rw [map_mul, valuation_cast_eq_one_of_comap_eq e hValM2, vp, one_mul]) π.2 (fun e => hPiNeZero (Subtype.ext e)) ((s.lt_one_iff_lt_one (x := π)).1 hValLt9)
      (fun x hx h => (s ⟨x, hx⟩ π).1 (hMax2 ⟨x, hx⟩ ((s.lt_one_iff_lt_one (x := ⟨x, hx⟩)).2 h)))
      (by simpa using (s.eq_iff (r := z) (s := π ^ o (none, c₁))).1 (by simpa using hValZEq))
      fun h => by have := Nat.le_of_dvd hNum h; have := hOrder (none, c₁); omega
    rw [yz]
    exact ⟨N, s', hAdjointPairs, hkAddTwo, hLower, fun a η D i _ => hWeightedMulLe a η D i⟩
  have f1 := local_weight_exists_union wt (fun i O => y i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y i : ℂ) ≤ O.valuation (π : ℂ) ^ (2 * a))
    (fun i => Height.logHeight₁ (y i) / Module.finrank ℚ k / (2 * a : ℕ)) (k := k) fun i => by
      by_cases hyPos : y i = 0
      · exact local_weight_of_never (div_nonneg (div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          fun O h => h.1 hyPos
      · exact valuation_bound_mono2 ((wt k).2.2.1 (y i) (2 * a) hyPos (by omega)) (fun O h => h.2) le_rfl
  have f2 := local_weight_exists_union wt _ _ fun c₀ => local_weight_exists_union wt _ _ fun c₁ => local_weight_exists_union wt _ _ fun o : PreservesUpper g r M → Fin E =>
    cls c₀ c₁ (fun x => o x) fun x => (o x).2.le
  rw [← Finset.sum_div, ← Finset.sum_div, ← ht] at f1
  rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, hq₀, Fintype.card_fun,
    Fintype.card_fin, hq, smul_smul, smul_smul, mul_assoc q₀, hn, nsmul_eq_mul] at f2
  refine valuation_bound_mono2 (valuation_bound_add_of_prime_cover wt ((wt k).2.1 M M0) (valuation_bound_add_of_prime_cover wt f1 f2 fun _ _ h => h) fun O ⟨p, pp, vp⟩ h => ?_) (fun _ h => h) ?_
  · refine ((O.valuation_le_one_iff _).2 (natCast_mem O M)).lt_or_eq.imp_right fun v => or_iff_not_imp_left.2 fun hn => ?_
    exact hLocalBound O p pp vp v h fun i hyPos π hValLt9 => not_le.1 fun le => hn ⟨i, hyPos, π, hValLt9, le⟩
  · have := scaled_weight_fraction_le (n := n) (w := m * W) (P := P) hBound65 A2 a1 (by omega)
    have := Real.log_le_self hMNonneg24
    have : ht y / (2 * a : ℕ) ≤ ht y / A / 2 := by
      rw [div_div]; exact div_le_div_of_nonneg_left hBound65 (by positivity) (by push_cast; linarith)
    linarith
end MixedShimura2.Special2.OrbitCountingAndSpecialization
end
