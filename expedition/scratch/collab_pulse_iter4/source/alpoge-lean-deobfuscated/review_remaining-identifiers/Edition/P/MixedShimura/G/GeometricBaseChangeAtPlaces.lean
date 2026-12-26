/- Reading edition
Introduces a place-wise condition comparing two coordinate systems through an inertia
automorphism, and shows that distinct coordinate roots at a suitable valuation produce an
index satisfying it.
-/

import P.MixedShimura.H.HeightWeightsAndSpecialTranslates
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
open NumberField
open Siegel2.uniformHeightOrSubspace.AnalyticRigidity (encodedChartWitness)

theorem mem_of_inertia_image_mem {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) {x : ℂ} (hx : IsAlgebraic ℚ x) (m : σ x ∈ O) :
    x ∈ O := by
  by_contra n
  have x0 : x ≠ 0 := fun e => n (e ▸ zero_mem O)
  have a := O.mem_nonunits_iff.1 (O.inv_mem_nonunits_iff.2 (.inr n))
  have b := O.valuation.map_add_lt (h _ hx.inv ((O.valuation_le_one_iff _).1 a.le)) a
  rw [sub_add_cancel, map_inv₀, ← O.mem_nonunits_iff, O.inv_mem_nonunits_iff] at b
  exact b.elim ((map_ne_zero σ).2 x0) (· m)
def hSizeBound8 {k : ComplexSubfield} (y y' : PreservesUpper g r M × PreservesUpper g r M → k) (i : LayeredIndex g M × Finset (PreservesUpper g r M) × PreservesUpper g r M) (O : ValuationSubring ℂ) :
    Prop := O.valuation (M : ℂ) = 1 ∧ isCoveringSet i.2.1 ∧ y (i.2.2, none, i.1) ≠ y' (i.2.2, none, i.1) ∧
  (∀ c, (y' (c, none, i.1) : ℂ) ∈ O) ∧ (∀ c ∈ i.2.1, O.valuation (y' (c, none, i.1) : ℂ) = 1) ∧
  (∀ c, O.valuation ((y (c, none, i.1) : ℂ) - y' (c, none, i.1)) ≤
    O.valuation ((y (i.2.2, none, i.1) : ℂ) - y' (i.2.2, none, i.1))) ∧ ∃ σ, IsInertiaOnAlgebraic O σ ∧ ∀ j, σ (y j) = y' j
theorem exists_geometric_base_change_index (M0 : 0 < M) {T T' : CoordinateFamily (g + r)} {k : ComplexSubfield} {y y' : PreservesUpper g r M × PreservesUpper g r M → k} (hy : specializationData4 M T k y)
    (hy' : specializationData4 M T' k y') (off : ∃ c, MixedShimura2.co M T' (none, c) ≠ 0) (ne : coordinateRatio (MixedShimura2.co M T') ≠ coordinateRatio (MixedShimura2.co M T))
    {O : ValuationSubring ℂ} (hValM2 : O.valuation (M : ℂ) = 1) (mv : isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O)
    (hRegular37 : maximalThetaAtPlace M T' O) (hNotDegenerate : ¬ DiagonalTorsion M ⊥ T' O) : ∃ i, hSizeBound8 y y' i O := by
  classical
  haveI : Nonempty (LayeredIndex g M) := ⟨fun _ => ⟨0, M0⟩⟩
  choose c hc using fun o => Finite.exists_max fun c => O.valuation (MixedShimura2.co M T' (o, c))
  have d0 : O.valuation (MixedShimura2.co M T' (none, c none)) ≠ 0 := fun e => by
    obtain ⟨c', h⟩ := off
    exact h ((map_eq_zero _).1 (le_zero_iff.1 (e ▸ hc none c')))
  have top : ∀ o, O.valuation (MixedShimura2.co M T' (o, c o)) = O.valuation (MixedShimura2.co M T' (none, c none)) := by
    rintro (_ | p)
    · rfl
    by_contra n
    refine hNotDegenerate ⟨Pi.single p 1, c, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [pairIndicatorQuadraticValue], hc, ?_⟩
    rwa [Finset.prod_eq_single p (fun q _ hq => by rw [Pi.single_eq_of_ne hq, zpow_zero]) (by simp), Pi.single_eq_same,
      zpow_one, map_div₀, Ne, div_eq_one_iff_eq d0]
  have v : ∀ x, O.valuation (y' (x, none, c none) : ℂ) =
      O.valuation (MixedShimura2.co M T' x) / O.valuation (MixedShimura2.co M T' (none, c none)) := fun x => by rw [hy'.2.2, coordinateRatio, map_div₀]
  obtain ⟨σ, s1, s2⟩ := mv
  have hSigmaYEq : ∀ j, σ (y j) = y' j := fun j => by rw [hy.2.2, hy'.2.2, s2]
  obtain ⟨c₁, hMax2⟩ := Finite.exists_max fun x => O.valuation ((y (x, none, c none) : ℂ) - y' (x, none, c none))
  obtain ⟨U₀, u1, hUnitValuationSpec⟩ := Siegel2.uniformHeightOrSubspace.AnalyticRigidity.exists_char_set_of_cover M0 (fun x => O.valuation (y' ((none, x), none, c none) : ℂ) = 1) fun b =>
    (hRegular37 b).imp fun x h => ⟨h.1, by rw [v, le_antisymm (hc none x) (h.2 _), div_self d0]⟩
  refine ⟨(c none, Finset.univ.filter fun x => O.valuation (y' (x, none, c none) : ℂ) = 1, c₁), hValM2,
    ⟨⟨U₀, u1, fun x h => Finset.mem_filter.2 ⟨Finset.mem_univ _, hUnitValuationSpec x h⟩⟩,
      fun o => ⟨c o, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [v, top, div_self d0]⟩⟩⟩, fun e => ne ?_,
    fun x => (O.valuation_le_one_iff _).1 ?_, fun x h => (Finset.mem_filter.1 h).2, hMax2, σ, s1, hSigmaYEq⟩
  · have eq : ∀ x, MixedShimura2.co M T x / MixedShimura2.co M T (none, c none) = MixedShimura2.co M T' x / MixedShimura2.co M T' (none, c none) := fun x => by
      have := hMax2 x
      rw [show y (c₁, none, c none) = _ from e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero, hy.2.2,
        hy'.2.2] at this
      exact this
    have d' := (map_ne_zero _).1 d0
    have d : MixedShimura2.co M T (none, c none) ≠ 0 := fun z => by
      have := eq (none, c none)
      rw [z, div_zero, div_self d'] at this
      exact zero_ne_one this
    funext j
    rw [coordinateRatio, coordinateRatio, ← div_div_div_cancel_right₀ d', ← eq, ← eq, div_div_div_cancel_right₀ d]
  · rw [v]; exact div_le_one_of_le₀ ((hc x.1 x.2).trans_eq (top _)) zero_le

set_option maxHeartbeats 600000 in
theorem statement_of_curve_inputs (hBase49 : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (h0 : GlobalSections2) : NonsplitPlaceCountAssembly := by
  intro lw hC h1 hFrobeniusCondition hFrobeniusAux hSigmaTransport wt hM _ g
  refine EventuallyOnPositiveMultiples.mono (lw g) fun M M0 lw r => ?_
  classical
  obtain ⟨m, I, hI⟩ := exists_refinement_witness_index g r M
  obtain ⟨C, c, hC⟩ := hC g r M m lw
  obtain ⟨N₀, diag⟩ := exists_threshold_small_admissible hBase49 l g r
  obtain ⟨c', 𝒯, hFamilySpec, -⟩ := lw.2.1 g (.inl rfl)
  have hFamilyBound := hM g r M c' 𝒯 hFamilySpec
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (LayeredIndex g M × Finset (PreservesUpper g r M) × PreservesUpper g r M) = n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (PreservesUpper g r M) = q := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := (encodedChartWitness.const (M + 1 + N₀)).add ((encodedChartWitness.const (n + 1)).mul
    (((((encodedChartWitness.const 2).mul encodedChartWitness.id2).mul (encodedChartWitness.const (n * (m * (q + 6))))).add (encodedChartWitness.const 2)).pow c))
  refine ⟨2 * e, fun A A2 => ?_⟩
  obtain ⟨a, a2, a1, top⟩ := exists_nat_pow_compare_bound A2
  replace top := top e _ (he a a2)
  obtain ⟨P, hP⟩ : ∃ P, 2 * a * (n * (m * (q + 6))) + 2 = P := ⟨_, rfl⟩
  simp only [hP] at top
  push_cast at top
  have hPPowNonneg : (0 : ℝ) ≤ (P : ℝ) ^ c := by positivity
  have hNMulPPowNonneg : (0 : ℝ) ≤ n * (P : ℝ) ^ c := by positivity
  have hMNonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hBaseNNonneg : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  obtain ⟨B, hC⟩ := hC P (by omega)
  refine ⟨B, fun 𝔲 T T' k _ y y' hu hy hy' => ?_⟩
  have hHeightNonneg := ht_nonneg y
  have t0 : 0 ≤ ht y / A := by positivity
  have emp : T' ∈ orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T) → LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧
      (maximalThetaAtPlace M T' O ∧ ¬ DiagonalTorsion M ⊥ T' O) ∧ (T' ∉ orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T) ∨ DiagonalTorsion M 𝔲 T' O)) (ht y / A + A ^ (2 * e)) :=
    fun h => local_weight_of_never (by positivity) fun O ⟨_, p, q⟩ => q.elim (· h) fun ⟨χ, x, _, t⟩ =>
      p.2 ⟨χ, x, fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; simp [pairIndicatorQuadraticValue], t⟩
  by_cases eq : coordinateRatio (MixedShimura2.co M T') = coordinateRatio (MixedShimura2.co M T)
  · obtain ⟨x, hx⟩ := (hFamilyBound.off T hy.1).2 none
    obtain ⟨γ, g1, g2⟩ := hFamilyBound.sep T hy.1 T' hy'.1 (proportional_of_coordinate_ratios_eq (fun z => hx (congrFun z _)) eq)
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
  have hPowEightMSqEqOne : Special2.seq2 M ^ (8 * M ^ 2) = 1 := Siegel2.uniformHeightOrSubspace.R.exp_pow_eq_one M0
  have hEightMSqNeZero : 8 * M ^ 2 ≠ 0 := by positivity
  have cls : ∀ i, LaurentPoly k (hSizeBound8 y y' i) ((m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) := by
    rintro ⟨c₀, U, c₁⟩
    by_cases ex : ∃ O, hSizeBound8 y y' (c₀, U, c₁) O
    swap
    · exact local_weight_of_never (by positivity) (not_exists.1 ex)
    obtain ⟨O₁, v₁, tr, ne, -, un₁, -, σ₁, i₁, s₁⟩ := ex
    obtain ⟨u, hu₁⟩ : ∃ u : PreservesUpper g r M → k, ∀ x, y (x, none, c₀) = u x := ⟨_, fun _ => rfl⟩
    obtain ⟨u', hu₂⟩ : ∃ u' : PreservesUpper g r M → k, ∀ x, y' (x, none, c₀) = u' x := ⟨_, fun _ => rfl⟩
    have hUCastEq : ∀ x, (u x : ℂ) = F.embed2 (MixedShimura2.co M) (none, c₀) T x := fun x => hu₁ x ▸ hy.2.2 _
    have hUAltCastEq : ∀ x, (u' x : ℂ) = F.embed2 (MixedShimura2.co M) (none, c₀) T' x := fun x => hu₂ x ▸ hy'.2.2 _
    have bu : ∀ x, DegreeAndLogHeightBound H (u x) 1 := fun x => hu₁ x ▸ hb _
    replace s₁ : ∀ x, σ₁ (u x) = u' x := fun x => hu₁ x ▸ hu₂ x ▸ s₁ _
    have hUAltBound : ∀ x, DegreeAndLogHeightBound H (u' x) 1 := fun x => ⟨(bu x).1, (log_height_eq_of_automorphism h0 σ₁ (s₁ x)).trans_le (bu x).2⟩
    simp only [hu₁, hu₂] at ne un₁
    have hUAltNeZero : ∀ x ∈ U, u' x ≠ 0 := fun x h z => by simpa [z] using un₁ x h
    have u0 : ∀ x ∈ U, u x ≠ 0 := fun x h z => hUAltNeZero x h (by simpa [z] using (s₁ x).symm)
    obtain ⟨x₀, hx₀⟩ := tr.2 none
    have d : MixedShimura2.co M T (none, c₀) ≠ 0 := fun z => u0 _ hx₀ (Subtype.ext ((hUCastEq _).trans (by rw [F.embed2, z, div_zero]; rfl)))
    have d' : MixedShimura2.co M T' (none, c₀) ≠ 0 := fun z =>
      hUAltNeZero _ hx₀ (Subtype.ext ((hUAltCastEq _).trans (by rw [F.embed2, z, div_zero]; rfl)))
    have z0 : u c₁ - u' c₁ ≠ 0 := sub_ne_zero.2 ne
    obtain ⟨ξ, yz, hYSpec, hYData, hYAux, hYEq, hYzEq, hYBound, -, hXiClosure⟩ := hI k (u c₁ - u' c₁) ⟨_, hy.2.1⟩ (∏ x ∈ U, u x)⁻¹
      (∏ x ∈ U, u' x)⁻¹ u u' (fun x => (u x - u' x) / (u c₁ - u' c₁)) fun _ => 0
    have hat : FieldInequalityAt I c₀ T T' fun i => ξ i :=
      ⟨hy.1, hy'.1, d, d', by simp only [hYSpec], fun x => ⟨by simp only [hYEq, hUCastEq], by simp only [hYzEq, hUAltCastEq]⟩⟩
    have his : Is I C P ξ (.inl (U, c₁)) := by
      refine ⟨tr, ?_, ?_, by rw [yz, hYEq, hYzEq], fun x => by rw [yz, hYEq, hYzEq, hYBound, mul_div_cancel₀ _ z0]⟩
      · simp only [hYData, hYEq]; exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 u0)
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
    obtain ⟨μ, mk, -⟩ := hFrobeniusCondition g r M lw σ₁ c₀ T hy.1 T' hy'.1 d (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.galois_fixes_unit_roots i₁ hValuationEightMSqOne hPowEightMSqEqOne) fun x => by rw [← hUCastEq, ← hUAltCastEq, s₁]
    have hCardULe : U.card ≤ q + 6 := (hq ▸ Finset.card_le_univ U).trans (Nat.le_add_right _ _)
    refine valuation_bound_mono2 ((hC I c₀ _ T T' 𝔲 k ξ hat his (by rwa [yz]) hu (hFrobeniusAux g r σ₁ T T' μ 𝔲 mk hu).1).resolve_left
      fun o => out ⟨_, o⟩) ?_ (add_le_add_left (div_le_div_of_nonneg_right (hH m (q + 6) ξ (hXiClosure (DegreeAndLogHeightBound H · (q + 6))
        (((bu _).sub2 (hUAltBound _)).mono (by omega)) ((bu c₁).of_logHeight_eq_zero (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.logHeight_root_of_unity_eq_zero hEightMSqNeZero (Subtype.ext hPowEightMSqEqOne)) _)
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
      refine hXiClosure (fun x => (x : ℂ) ∈ O) (sub_mem (mem _) (m' _))
        ((O.valuation_le_one_iff _).1 (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.val_eval2_eq_zero O hEightMSqNeZero hPowEightMSqEqOne).le) ?_ ?_ mem m' (fun x => ?_) fun _ => zero_mem O
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one un]
      · rw [← O.valuation_le_one_iff]; simp [Finset.prod_eq_one hOCondition]
      · rw [← O.valuation_le_one_iff]; simpa using div_le_one_of_le₀ (hMax2 x) zero_le
    refine ⟨hXiMemO, by rw [yz]; exact lt c₁, fun O' e p j pp hIndexCondition _ vp => ?_⟩
    obtain ⟨σ', hSigmaAltSpec, hσ'⟩ := hSigmaTransport k O O' σ e.symm hSigmaSpec
    refine h1 g r M m lw I c₀ _ T T' _ C P 𝔲 (p ^ j) O' σ' hat hXiIs (fun i => alg _) hu
      (pp.odd_of_ne_two (by omega)).pow (by rw [map_mul, valuation_cast_eq_one_of_comap_eq e hValM2, Nat.cast_pow, map_pow, vp, one_pow, one_mul])
      (fun i => ?_) hSigmaAltSpec fun x => ?_
    · have : ξ i ∈ O.comap (algebraMap k ℂ) := hXiMemO i
      rwa [← e] at this
    · simp only [hYEq, hYzEq]
      exact (hσ' _ (u x).2 (s x ▸ (u' x).2)).trans (s x)
  have main : LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧ maximalThetaAtPlace M T' O ∧ ¬ DiagonalTorsion M ⊥ T' O)
      (ht y / A + A ^ (2 * e)) := by
    refine valuation_bound_mono2 ((wt k).1 _ Finset.univ (fun o : Option _ => o.elim (fun O => O.valuation (M : ℂ) < 1) (hSizeBound8 y y'))
      (fun o => o.elim (Real.log M) fun _ => (m * (q + 6) : ℕ) * (ht y + 1) / P + P ^ c) _ ?_ fun O _ h => ?_)
      (fun _ h => h) ?_
    · rintro (_ | i) -
      exacts [(wt k).2.1 M M0, cls i]
    · rcases ((O.valuation_le_one_iff _).2 (natCast_mem O M)).eq_or_lt with v | v
      · obtain ⟨i, hi⟩ := exists_geometric_base_change_index M0 hy hy' ((hFamilyBound.off T' hy'.1).2 none) eq v h.1 h.2.1 h.2.2
        exact ⟨some i, Finset.mem_univ _, hi⟩
      · exact ⟨none, Finset.mem_univ _, v⟩
    · simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul]
      have := scaled_weight_fraction_le (n := n) (w := m * (q + 6)) (P := P) hHeightNonneg A2 a1 (by omega)
      have := Real.log_le_self hMNonneg
      linarith
  exact ⟨.inl main, .inl (valuation_bound_mono2 main (fun _ h => ⟨h.1, h.2.1⟩) le_rfl)⟩
end MixedShimura2.Special2.OrbitCountingAndSpecialization
