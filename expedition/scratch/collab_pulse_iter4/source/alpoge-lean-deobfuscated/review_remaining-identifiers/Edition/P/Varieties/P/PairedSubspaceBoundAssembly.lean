/- Reading edition
Defines a bounded tuple with control of both the Jacobian and the
change of coordinates. Uses effective data and reduction of forms to
derive a discriminant bound and a controlled approximation theorem.
-/

import P.Varieties.D.DerivationFrameProgramStatements
import P.Varieties.A.AdaptedFrameIntegralityStatements
import P.Varieties.G.GoodReductionStepDecomposition
import P.Varieties.T.TransformedFormHeightAssemblies
import P.Varieties.L.LabelSymmetryFromGeometricInputs
import P.Varieties.G.GeometricAssemblyOfSymmetryData
import P.Varieties.E.EffectiveCaseFromCounting
import P.Varieties.E.EffectiveToSmoothTransfer

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta ProjectiveVarieties2.E ProjectiveVarieties2.E.TransferLemmas3
open Filter hiding map

namespace ProjectiveVarieties2.K.PairedSubspaceBounds

def ExistsLowDegreePoint (D : SystemData3) (k E : ℕ) : Prop := 0 < D.a ∧ True → D.UniformBoundStatement4 k → HasIntegralGoodData (rangeWithZero D.y) (D.N - (D.n + 1)) D.e (determinantForm D.G) →
  ∃ p ≤ k, ∃ τ : Fin p → ℂ, HasBoundedJacobianData E k D.y τ ∧ HasBoundedCoordinateChange k (determinantForm D.G) D.y τ

def DiscriminantUniformBound : Prop := ForAllNumberFieldForms fun _ c _ N n d _ _ K _ _ F => True → ∀ M : ℕ, 0 < M →
  (IsAdapted M fun O => GoodReduction3 (N - (n + 1)) d O F) → HasBoundedFieldModel (c * finrank ℚ K) (rowSchedule c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

theorem uniform_bound_of_effective_data (o : DirectionsIncluded) (e : ArithmeticToolkit) (goodTransfer : GoodDataTransferAndReduction) : EffectiveDataCriterion → E.IntegralJacobianEncoding → FieldModelFromSymmetry → JacobianParameterHeightBound → UniformlyBounded2 ExistsLowDegreePoint → DiscriminantUniformBound := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, hCmSpec⟩ ⟨E, pE, boundFn, h3, hGenerators⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.addClosure _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.addClosure _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have hSigmaComp : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have hBoundComp : Computable fun u => cm u * (1 + 1) + ((boundFn u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.addClosure _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, hBoundComp.comp hSigmaComp, fun σ s N n d a b K _ _ F sz a0 g hBase67 M M0 hDiscrOne => ?_⟩
  obtain ⟨H, H0, hH⟩ := TransferLemmas3.hundred_le_lam o.sizeHeightComparison F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH hDiscrOne
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, hGSpec, hGDegLe, ap, gc'⟩ := exists_complex_good_system_of_map o goodTransfer gi g φ y gc
  obtain ⟨k, hkBound, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (hGDegLe j).trans (by omega)⟩
  obtain ⟨p, hpSpec, τ', hTauMem, mv⟩ := P ⟨a0, hBase67⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, hTauEq⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 hTauMem
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := hGenerators u k p _ _ K y τ (by omega) hpSpec (Nat.mul_pos M0 d.factorial_pos) hTauEq fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hOneLeMDiscr : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact hasBoundedFieldModel_mono (Nat.mul_le_mul_right _ (by omega)) ((e.heightBound19 (cm u) _ _ _ 1 _ 1 r1 hOneLeMDiscr).2.2.2.2.2.2.1 (one_mul _).ge).1
    (hCmSpec u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (hOneLeMDiscr.trans (e.heightBound19 _ 0 _ 0 0 _ 1 r1 hOneLeMDiscr).1) (hGSpec ▸ mv) fun i =>
      size_mono30 ((Real.exp_le_exp.2 (ht i)).trans (TransferLemmas3.up e.heightBound19 (boundFn u) r1 M0 D1 (u := u) (by omega))) (o.sizeHeightComparison K _).1)


theorem decomposition2 : DirectionsIncluded → ArithmeticToolkit → GoodModelImpliesReduction → DiscriminantUniformBound → ReducedFormExists → E.FormSizeBoundOverBase fun _ _ _ => True := by
  rintro - e ⟨c₁, k₁, h₁⟩ ⟨c₂, k₂, h₂⟩ ⟨c₃, k₃, h₃⟩
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.addClosure _ _).2 a b).1
  have mu : ∀ {f : ℕ → ℕ}, Computable f → Computable fun σ => f σ * (1 + 1) := fun a => ((e.addClosure _ _).2 a (.const _)).2.1
  have ke := ad (ad (mu k₂) (ad (ad k₁ k₁) (.const 1))) (.const 1)
  refine ⟨_, ad (ad (mu (k₃.comp (ad .id k₂))) (ad (ad ke ke) (.const 1))) (.const 1), fun σ s N n d a b K _ _ F l a0 g hBase67 M M0 o => ?_⟩
  obtain ⟨p, f⟩ := h₁ σ s N n d a b K F l a0 g
  have r : 1 ≤ finrank ℚ K := finrank_pos
  have D : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have X : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast M0) D
  have X' : (1 : ℝ) ≤ (M * c₁ σ : ℕ) * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos M0 p) D
  have st : ∀ (c c' : ℕ) (H : ℝ), 1 ≤ H → H ≤ rowSchedule c' (finrank ℚ K) (M * |(discr K : ℝ)|) →
      rowSchedule c (finrank ℚ K) (M * |(discr K : ℝ)| * H) ≤ rowSchedule (c * (1 + 1) + (c' + c' + 1) + 1) (finrank ℚ K) (M * |(discr K : ℝ)|) := fun c c' H H1 h => by
    have t := (e.heightBound19 c' c' _ 0 0 _ 0 r X).1
    exact ((e.heightBound19 c c _ _ 0 _ _ r (one_le_mul_of_one_le_of_one_le X H1)).2.2.1 le_rfl le_rfl ((mul_le_mul t h (by linarith) (by linarith)).trans
      (e.heightBound19 c' c' _ 0 0 _ 0 r X).2.2.2.1)).trans ((e.heightBound19 c _ _ _ 1 _ 0 r X).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨L, i₁, i₂, i₃, u, hL, hu⟩ := h₂ σ s N n d a b K F l a0 g hBase67 (M * c₁ σ) (Nat.mul_pos M0 p) fun O v => by
    rw [Nat.cast_mul, map_mul] at v
    have m := (O.valuation_le_one_iff _).2 (natCast_mem O M)
    have m' := (O.valuation_le_one_iff _).2 (natCast_mem O (c₁ σ))
    exact f O (m'.antisymm (v.ge.trans (mul_le_of_le_one_left' m))) (o O (m.antisymm (v.ge.trans (mul_le_of_le_one_right' m'))))
  have H1 := X'.trans (e.heightBound19 (c₂ σ) 0 _ 0 0 _ 0 r X').1
  obtain ⟨w, hw⟩ := h₃ (σ + c₂ σ) s N n d a b K F (l.trans (Nat.le_add_right _ _)) a0 g M _ M0 H1 o
    ⟨L, i₁, i₂, i₃, u, hL.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), hu⟩
  refine ⟨w, fun α => ⟨(hw α).1, fun ι => ((hw α).2 ι).trans (st _ _ _ H1 ?_)⟩⟩
  rw [Nat.cast_mul, mul_right_comm]
  exact st _ _ _ (by exact_mod_cast p) (e.heightBound19 0 0 _ 0 _ _ 0 r X).2.1

open Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi in
theorem uniform_lowDegreePoint (f : DefinabilityToolkit) (ge : GeometricPointDefinable) (go : CanonicalDataDefinable) (hLabelSymmetry : LabelSymmetryDefinable) : UniformOverData ExistsLowDegreePoint :=
  WeightedFormula.exists_bounded_certificate_of_good f.toGaloisBasis ge go hLabelSymmetry (fun _ => True) (fun _ _ h => isFormula_congr (hLogNorm3 f.toGaloisBasis h h) fun _ => by simp)
    (fun _ _ E k y τ => HasBoundedJacobianData E k y τ) fun Γ _ E b p y τ hT => f.extensionSearchResults Γ _ (sort_fin2 f.toGaloisBasis hT) E b p y τ

theorem all (o : DirectionsIncluded) (e : ArithmeticToolkit) (gi : EffectiveDataCriterion) (goodTransfer : GoodDataTransferAndReduction) (fg : ArithmeticInputs) (fib : logTensorOfPotentialGoodReduction) (frameIntegral : RationalFrameIntegrality) :
    E.HasEventualBound ExistsLowDegreePoint := by
  intro D
  rcases D.b.eq_zero_or_pos with hBase67 | hBase67
  · exact (complete_of_geometric_inputs o e gi goodTransfer fg D).imp fun _ h E a => h E ⟨a.1, hBase67⟩
  by_cases h : ∀ e, GoodHomogeneousSystem D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ True) ∧ HasIntegralGoodData (rangeWithZero D.y) (D.N - (D.n + 1)) D.e (determinantForm D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, hzSpec, top, hDegBound, interp, mod⟩ := ModelConstruction.dropUnit o gi goodTransfer D h c.2
  obtain ⟨p, m', τ, π, g, hIsFormula, hCover, ga, hFiber⟩ := fib _ _ _ _ _ _ K F {Set.range z} c.1.1 hBase67 interp (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨m, f, hExt, fr⟩ := frameIntegral K p m' _ τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) hIsFormula hCover hFiber
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((fg.2.2.2 _ K p m z τ f top hIsFormula hExt fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (ModelConstruction.move_agreeOn o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [hzSpec, hDegBound]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

theorem effective_height_results (k : ArithmeticComputability2) (cm : ComputableMonotoneMajorant) (cn : E.BoundedHeightIdealCount) (up : W.degreeUpgradeWithGoodReduction) (la : W.SmoothnessLaws) (hNonarch3 : F.GoodReductionAwayFromS)
    (sz : E.BoundedHeightGenerators fun _ _ _ => True) : HeightResults.ControlledApproximation := by
  obtain ⟨c, hc, h⟩ := EffectiveCaseBounds.exists_computable_supported_bound cn sz
  obtain ⟨U, hU, h'⟩ := W.NumberFieldFacts.exists_computable_supported_bound up
  obtain ⟨g, x, m, l⟩ := cm (fun σ => c σ + (2 * σ * σ + 4)) ((k _ _).2 hc ((k _ _).2 ((k _ _).2
    ((k _ _).2 (Computable.const 2) Computable.id).2.1 Computable.id).2.1 (Computable.const 4)).1).1
  exact ⟨fun σ => g (σ + U σ) + U σ, ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1, fun a b a0 =>
    F.smooth_case_of_good_reduction la hNonarch3 (h' a b _ _ (h a b (fun N d _ => N + d + a + b) _ a0 fun N d r => ⟨le_rfl, trivial, le_rfl⟩)
      fun N d r r1 => ⟨N + d + a + b, by omega, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
        Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩)⟩

theorem weightedPerturbation_of_inputs (o : DirectionsIncluded) (e : ArithmeticToolkit) (f : DefinabilityToolkit) (q : E.EffectiveFormIngredients) (hIrred8 : Irred2) (hProjective : ProjectiveVarieties2.StabilizerJordanDecomposition) (hEffective : IntegralSpanCharacterization)
    (fg : ArithmeticInputs) (fib : logTensorOfPotentialGoodReduction) (frameIntegral : RationalFrameIntegrality) (ch : JacobianParameterHeightBound) (up : W.degreeUpgradeWithGoodReduction) (la : W.SmoothnessLaws) (hNonarch3 : F.GoodReductionAwayFromS) :
    HeightResults.ControlledApproximation :=
  have hConductorInput := q.conductorInput o e
  have hConductorAux := q.conductorAux o e
  have hConductor := q.conductor o e hConductorInput hConductorAux
  have hLevel := q.level o e hConductor
  have hLevelAux3 := q.isSmooth_iff_imported o e
  have hArithmeticData := q.recursionInput o e
  have hArithmeticAux := q.recursionAux o e
  have hEffectiveData := q.recursiveConclusion o e hIrred8 hLevel hLevelAux3 hArithmeticData hArithmeticAux
  have hConductorData := q.jacobianInput o e hConductorInput
  have hGoodTransfer := q.extensionInput o e
  have hHeightAux8 := q.descentInput o e
  have hHeightData := q.recursionSupplement o e
  have hPhaseInput := q.searchInput f
  have hPhaseData := q.searchAux f
  have hPhaseAux := q.searchStep f hPhaseData
  have hPhaseReduction := q.jointSearchInput f hPhaseInput hPhaseData
  have hPhaseComparison := q.jointSearchAux f hPhaseInput hPhaseData
  have hRationalPhase := q.combineSearch f hPhaseInput hPhaseData hPhaseAux hPhaseReduction hPhaseComparison
  have hPhaseBound := q.searchStepInput f hPhaseInput hPhaseData hPhaseAux
  have hPhaseEstimate := q.searchPair f hPhaseInput hPhaseData
  have hOrderInput := q.searchStepAux f hPhaseInput hPhaseData hPhaseAux
  have hSearch := q.search f
  have hSearchAux := q.initialSearchResult f hPhaseInput hPhaseData hPhaseAux
  have hPhaseResult := q.recursiveSearchResult f hPhaseInput hPhaseData hRationalPhase hPhaseEstimate
  have hInitialComplete := q.initialComplete o e
  have hRecursiveComplete := q.recursiveComplete o e hEffectiveData hHeightData
  have hInitialResult := hSearch _ hSearchAux hInitialComplete
  have hRecursiveResult := hSearch _ hPhaseResult hRecursiveComplete
  have hGridInput := q.gridInput o e
  have hGridAux := q.gridAux o e hGridInput
  have hQProp := q.exists_bounded_coeffs_det_ne_zero o e
  have hJacobianEncoding := q.integralJacobianEncoding o e hConductorData hGridAux hQProp
  have hFieldModelFromSymmetry := q.polynomialHeightBound2 o e
  have hComparisonInput := q.comparisonInput2 o e hProjective
  have hComparisonBound := q.comparisonBound o e hEffective hComparisonInput
  have hInitialDescent := q.initialDescent o e hInitialResult
  have hRecursiveDescent := q.recursiveDescent o e hEffectiveData hRecursiveResult
  have hCombinedDescent := q.combineDescent o e hHeightAux8 hRecursiveDescent
  have hDescentAux2 := q.descentAux o e
  have hDescentConclusion := q.descentConclusion o e hInitialDescent hCombinedDescent hDescentAux2
  have hFormBoundInput := q.formBoundInput o e
  have hBoundOfFormSize := q.boundOfFormSize o e hFormBoundInput
  have hHeightInput3 := q.effectiveHeightInput o e
  effective_height_results e.addClosure (q.valuationInput o e) hHeightInput3 up la hNonarch3 (hBoundOfFormSize _ (fun _ _ => monotone_const) (decomposition2 o e hComparisonBound
    (uniform_bound_of_effective_data o e hGoodTransfer hEffectiveData hJacobianEncoding hFieldModelFromSymmetry ch (hSearch _ (uniform_lowDegreePoint f hRationalPhase hPhaseBound hOrderInput)
      (all o e hEffectiveData hGoodTransfer fg fib frameIntegral))) hDescentConclusion))

end ProjectiveVarieties2.K.PairedSubspaceBounds
