/- Reading edition
Combines generic lifts, subgroup decomposition, integral approximation and height
estimates to obtain cosets contained in a polynomial zero locus with bounded
representative height and extension degree.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.B.BoundedChartArithmetic
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Consequences.G.GenericLiftsPreservingNonvanishing
public import P.Consequences.B.BoundedRationalFunctionSpecialisation
public import P.Consequences.E.ExceptionalPlacesForIntegralCoordinates
public import P.Consequences.D.DegreeBoundForAdjoiningFiniteFamilies
public import P.Consequences.S.SpecialisationOfCosetContainment
public import P.Consequences.D.DerivationCriterionForBoundedRelations
public import P.Consequences.K.KernelDescentForDifferentialData
public import P.Consequences.C.CoordinateHeightsOverNumberFields
public import P.Consequences.N.NestedHeightEstimateReduction
public import P.Consequences.S.SpecialisationWithAlgebraicConstants

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta

namespace CosetListReduction

private theorem data_and_laws_of_size_mono2 {S : ProductCompatibility} {g g' : ℕ} {θ : S.k} (h : g ≤ g') (hS : S.DataAndLawsOfSize g θ) :
    S.DataAndLawsOfSize g' θ := by
  obtain ⟨inst, ⟨h1, ⟨μ, hμ, hMuSpec, hMuAux⟩, hι, hr, hM, hg, hρ, hc⟩, hL⟩ := hS
  refine ⟨inst, ⟨h1, ⟨μ, hμ, hMuSpec.mono h, hMuAux⟩, hι.trans h, hr.trans h, hM.trans h, hg.trans h,
    fun i => ?_, fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨p, hp, hp'⟩ := hρ i
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hc a b l
    exact ⟨p, hp.mono h, hp'⟩
  · obtain ⟨p, hp, hp'⟩ := hL j l
    exact ⟨p, hp.mono h, hp'⟩

private theorem exceptional_mono {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (he : e ≤ e')
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, h0, hb, hH⟩ := ht
  exact ⟨H, h0, hb.mono he, hH⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {e e' : ℕ} {w : τ → K} {t : K} (he : e ≤ e')
    (ht : QuotOfSize2 e w t) : QuotOfSize2 e' w t := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := ht
  exact ⟨a, b, ha.mono he, hb.mono he, h0, hab⟩

private theorem eval2_eq_zero_of_specialises {K L κ : Type} [CommRing K] [CommRing L] {t : κ → K} {c : K} {t' : κ → L}
    {c' : L} (h : Specialises2 (fun i : Option κ => i.elim c t) fun i => i.elim c' t')
    (R : Polynomial (MvPolynomial κ ℤ)) (hR : R.eval₂ (aeval t).toRingHom c = 0) :
    R.eval₂ (aeval t').toRingHom c' = 0 := by
  let reindex2 : MvPolynomial κ ℤ →+* MvPolynomial (Option κ) ℤ := (rename some).toRingHom
  have key : ∀ {M : Type} [CommRing M] (s : κ → M) (d : M),
      aeval (fun i : Option κ => i.elim d s) (R.eval₂ reindex2 (X none)) =
        R.eval₂ (aeval s).toRingHom d := by
    intro M _ s d
    have e1 : (aeval (fun i : Option κ => i.elim d s)).toRingHom.comp reindex2 =
        (aeval s).toRingHom := RingHom.ext fun p => by
      show aeval _ (rename some p) = aeval s p
      rw [aeval_rename]
      rfl
    calc aeval (fun i : Option κ => i.elim d s) (R.eval₂ reindex2 (X none))
        = (aeval (fun i : Option κ => i.elim d s)).toRingHom (R.eval₂ reindex2 (X none)) := rfl
      _ = R.eval₂ ((aeval (fun i : Option κ => i.elim d s)).toRingHom.comp reindex2)
            ((aeval (fun i : Option κ => i.elim d s)).toRingHom (X none)) := Polynomial.hom_eval₂ _ _ _ _
      _ = R.eval₂ (aeval s).toRingHom d := by
        rw [e1]
        simp
  have h' := h _ (by rw [key]; exact hR)
  rwa [key] at h'

private theorem aeval_eq_zero_of_subalgebra_map {E Ω n : Type} [Field E] [Field Ω] [Algebra E Ω] (A : Subalgebra E Ω)
    (φ : A →ₐ[E] E) (t : n → Ω) (ht : ∀ i, t i ∈ A) (q : MvPolynomial n E) (hq : aeval t q = 0) :
    aeval (fun i => φ ⟨t i, ht i⟩) q = 0 := by
  have h2 : A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval t q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) A.val) q
  have h1 : aeval (fun i => (⟨t i, ht i⟩ : A)) q = 0 := Subtype.val_injective (by
    change A.val (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = A.val 0
    rw [h2, hq, map_zero])
  have h3 : φ (aeval (fun i => (⟨t i, ht i⟩ : A)) q) = aeval (fun i => φ ⟨t i, ht i⟩) q :=
    DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨t i, ht i⟩ : A)) φ) q
  rw [← h3, h1, map_zero]

set_option maxHeartbeats 1000000 in
theorem exists_bounded_coset_representative {G G' G'' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (hJ' : IteratedLift 1 G' G'') (hT : QuantitativeInputs G)
    (hGenericLift : BoundedGenericLift G G') (hUnivPoint : BoundedUniversalPoint G) (hDiffBasis : BoundedDifferentialBasis G) (hSubgroupDecomp : BoundedSubgroupDecomposition G)
    (hIntApprox : BoundedIntegralApproximation G) (hLocalBounds2 : ValuativeChartBound G) (hSpecHeight : SpecialisedCoordinateHeightBound G) (S : ProductCompatibility) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) (K : Type) [Field K] [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K)
    (hgen : S.ω.IsGenericPoint2 o₁ ζ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (hσ : Homogeneous2 σ)
    (hSized3 : ∀ i, Sized2 g θ (σ i)) (F : Type) [Field F] [NumberField F] [Algebra S.k F] [Algebra F S.E]
    [IsScalarTower S.k F S.E] [IsAlgClosure F S.E] (z : Fin (S.r + 1) → F) (P : S.G.RationalPoint2 S.E)
    (hP : P.Has2 fun l => algebraMap F S.E (z l)) (hSigma20 : P.On2 σ) :
    ∃ (H : AddSubgroup (S.G.RationalPoint2 S.E)) (Q : S.G.RationalPoint2 S.E) (F' : IntermediateField F S.E) (_ : NumberField F')
      (y : Fin (S.r + 1) → F'), S.G.SizedSubgroup2 (G'' g) H ∧ Q.Has2 (fun l => (y l : S.E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).On2 σ) ∧ finrank F F' ≤ G'' g ∧
        logHeight y ≤ G'' g * S.ω.boundaryCount2 z + growthValue G'' g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  have hG : Good G := hIndexJ.1
  obtain ⟨hlt, -, -, hGProp, hsum, -⟩ := growth_closure_properties_hold G hG
  obtain ⟨o, hΛ, ho⟩ := hP.has_open_chart
  have hzoNe : z o ≠ 0 := fun h => ho (by simp [h])
  set x : Fin (S.r + 1) → S.E := fun l => algebraMap F S.E (z l / z o) with hxDef
  have hPx : P.Has2 x := by
    convert hP.smul (inv_ne_zero ho) using 1
    funext l
    simp [x, div_eq_inv_mul]
  have hx : S.ω.InChart2 o x := ⟨hΛ, by simp [x, hzoNe], fun i => hPx.satisfies_equations S.homogeneous i⟩
  have hAevalSigmaZero : ∀ i, aeval x (σ i) = 0 := (hPx.isOn_iff_of_chart_coordinates hσ).1 hSigma20
  obtain ⟨m, Ω, _, _, _, _, _, ξ, T, hgm, hIterMBound, hξ, hAevalXiZero, hbasis, hLinIndep, hspec, hPreserveNonvanish⟩ :=
    exists_bounded_chart_lift hG hGenericLift S hS hSized3 hx hAevalSigmaZero le_rfl
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  obtain ⟨point, hHasXi⟩ : ∃ point : S.G.RationalPoint2 Ω, point.Has2 ξ :=
    importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hSP : S.PointOfSize m point o ξ T := ⟨hξ, hHasXi, hbasis.1, hLinIndep⟩
  have hDataSizeM : S.DataAndLawsOfSize m θ := data_and_laws_of_size_mono2 hgm hS
  have hDataSizeG : S.DataAndLawsOfSize (G m) θ := data_and_laws_of_size_mono2 (hlt m).le hDataSizeM
  obtain ⟨C, ⟨Γ⟩⟩ := hDiffBasis S m θ hDataSizeM Ω point o ξ T hSP hbasis
  haveI : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨segmentOutputExists, η, H, δ, o', b, T', hη, hSegProp, hTBound8, hSegBound, hδ, hSegDelta, hstab, hOutput2⟩ :=
    hSubgroupDecomp S (G m) θ hDataSizeG Ω C point o ξ Γ
  obtain ⟨K₀, _, _, _, _, Z, basePoint, zetaZero, T₀, hFibreInterp, hZNondeg⟩ := hUnivPoint S m θ hDataSizeM K o₁ ζ hgen
  obtain ⟨N, n, indexO, y, hNBound, hy, hint⟩ := hIntApprox S (G m) θ hDataSizeG K₀ Z basePoint zetaZero T₀ hFibreInterp hZNondeg Ω C point o ξ Γ
  have hN : 0 < N := by
    obtain ⟨j, -⟩ := hint ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    exact j.pos
  obtain ⟨hAuxSpec, hDiffSpec, hDifferentialSpec⟩ := differential_data_of_compatible_values S C Γ hN n indexO y (fun j => (hy j).1) (fun j => (hy j).2.2.2.2)
  have h13 : G m ≤ G^[3] m := hGProp 1 3 m m (by norm_num) le_rfl
  have h23 : G (G m) ≤ G^[3] m := hGProp 2 3 m m (by norm_num) le_rfl
  have hSizeLeG3 : Γ.a + N + Γ.p ≤ G^[3] m := by
    have h1 : Γ.a + Γ.p ≤ G^[2] m := (by have := Γ.card; omega : Γ.a + Γ.p ≤ G m).trans
      (hGProp 1 2 m m (by norm_num) le_rfl)
    have h3 : Γ.a + Γ.p + N ≤ G^[3] m := (hsum 2 m (Γ.a + Γ.p) N h1 hNBound).1
    omega
  have hu : AlgebraicIndependent ℚ Γ.u :=
    AlgebraicIndependent.of_comp (algebraMap C Ω).toRatAlgHom
      (Γ.basis.1.comp Sum.inl Sum.inl_injective)
  obtain ⟨hh, hhDegree, hhNonvanish, hhBound⟩ := hSpecHeight S (G^[3] m) θ (data_and_laws_of_size_mono2 (hgm.trans ((hlt m).le.trans h13)) hS) C Γ.a N Γ.p Γ.u n indexO
    (fun i => y i.1 i.2) (fun i => Γ.lam i.1 i.2) _ hN hSizeLeG3 hu
    (fun i => ((hy i.1).2.2.2.1 i.2).1.mono h23) (fun i => exceptional_mono h13 (Γ.lamSpec i.1 i.2).1)
    (fun j => ⟨(hy j).1, ((hy j).2.1).trans h23, (hy j).2.2.1, fun D i => hAuxSpec j D i⟩) hDiffSpec
  have hr1 : S.r + 1 ≤ m := by
    obtain ⟨_, hSpec80, -⟩ := hS
    exact hSpec80.2.2.2.1.trans hgm
  have hG1Le4 : G m ≤ G^[4] m := hGProp 1 4 m m (by norm_num) le_rfl
  have hG2Le4 : G (G m) ≤ G^[4] m := hGProp 2 4 m m (by norm_num) le_rfl
  have hOneLeG2 : 1 ≤ G^[2] m := (Nat.zero_lt_of_lt (hlt m)).trans_le (hGProp 1 2 m m (by norm_num) le_rfl)
  let v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  let EB : IndependentParameterField := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := Γ.basis.1 }
  let pointMap : Option (Fin N) × Fin (S.r + 1) → Ω := fun q => q.1.elim (ξ q.2) fun j => algebraMap C Ω (y j q.2)
  have hCardLe : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[4] m := by
    have hT : Γ.T.card ≤ S.r + 1 := by simpa using Γ.T.card_le_univ
    have := Γ.card
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have hCardLe43 : Fintype.card (Option (Fin N) × Fin (S.r + 1)) ≤ G^[4] m := by
    have hN1 : N + 1 ≤ G^[3] m := (hsum 2 m N 1 hNBound hOneLeG2).1
    have hRLe : S.r + 1 ≤ G^[3] m := hr1.trans ((hlt m).le.trans h13)
    have := (hsum 3 m (N + 1) (S.r + 1) hN1 hRLe).2.1
    simpa [Fintype.card_prod, Fintype.card_option] using this
  have hXiVec : EB.StructuralData (G^[4] m) pointMap := by
    refine ⟨hCardLe, hCardLe43, fun q => ?_⟩
    rcases q with ⟨_ | j, l⟩
    · exact (Γ.size l).mono hG1Le4
    · exact (alg_of_size_algebra_map_sum_left _ ((hy j).2.2.2.1 l).1).mono hG2Le4
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨hpS, upperThreshold, hSAuxiliary, hSNe, hRBound, hRBoundAlt, hCoverFst⟩ := hLocalBounds2 EB (G^[4] m) S.r N S.ω.Λ pointMap hXiVec fun O hO hOAux => by
    obtain ⟨j, hj⟩ := hint O (fun c => algebra_map_mem_of_algebraic_rat O hO c) hOAux
    exact ⟨j, hj⟩
  set W : Option (Fin (S.r + 1)) → Ω := fun i => i.elim (algebraMap S.k Ω θ) ξ with hCast2
  set extPoint : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x with hxFieldDef
  set fieldPoint : Option (Fin (S.r + 1)) → F := fun i => i.elim (algebraMap S.k F θ) fun l => z l / z o with hPointDef
  have hxF : extPoint = fun i => algebraMap F S.E (fieldPoint i) := by
    funext i
    rcases i with _ | l
    · exact IsScalarTower.algebraMap_apply S.k F S.E θ
    · rfl
  have hWx : SpecializesPolynomialRelations S.E W extPoint := by
    have h := specialises_with_constant (algebraMap S.k S.E θ) hspec
    have e : W = fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.E Ω (algebraMap S.k S.E θ)) ξ := by
      funext i
      rcases i with _ | l
      · exact IsScalarTower.algebraMap_apply S.k S.E Ω θ
      · rfl
    rw [e]
    exact h
  let W' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
    fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (Γ.lam i.1 i.2)) fun i => y i.1 i.2)
  let combinedPoint : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → Ω :=
    Sum.elim (fun i => algebraMap C Ω (W' i)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) ξ)
  have hG1Le5 : G m ≤ G^[5] m := hGProp 1 5 m m (by norm_num) le_rfl
  have hGIter4Le5 : G (G^[4] m) ≤ G^[5] m := (Function.iterate_succ_apply' G 4 m).symm.le
  have hWStructData : EB.StructuralData (G^[4] m) W := by
    refine ⟨hCardLe, ?_, fun i => ?_⟩
    · rw [Fintype.card_option, Fintype.card_fin]
      have := hlt m
      omega
    · rcases i with _ | l
      · exact (S.algOfSize_theta hDataSizeM v).mono (((hlt m).le.trans hG1Le4))
      · exact (Γ.size l).mono hG1Le4
  have hquot : ∀ q, QuotOfSize2 (G^[5] m) W (combinedPoint q) := by
    rintro ((_ | (⟨i, b⟩ | ⟨j, l⟩)) | (i | l))
    · refine ⟨X none, 1, ((polynomial_bound_properties2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 none).mono
        (hOneLeG2.trans (hGProp 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (polynomial_bound_properties2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        exact (IsScalarTower.algebraMap_apply S.k C Ω θ).symm
    · have e : combinedPoint (Sum.inl (some (Sum.inl (i, b)))) = algebraMap S.E Ω (Γ.lam i b) :=
        (IsScalarTower.algebraMap_apply S.E C Ω _).symm
      rw [e]
      exact quot_of_size_mono hG1Le5 (Γ.lamSpec i b).2
    · exact quot_of_size_mono hGIter4Le5 (hT.1.2.2.2.2.1 EB (G^[4] m) _ W _ hWStructData
        ((alg_of_size_algebra_map_sum_left _ ((hy j).2.2.2.1 l).1).mono hG2Le4) ((hy j).2.2.2.1 l).2)
    · exact quot_of_size_mono hG1Le5 (Γ.quot i)
    · refine ⟨X (some l), 1, ((polynomial_bound_properties2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) 0 0 0 0).2.2.1 _).mono
        (hOneLeG2.trans (hGProp 2 5 m m (by norm_num) le_rfl)), ?_, by simp, ?_⟩
      · simpa using (polynomial_bound_properties2 (Option (Fin (S.r + 1))) (Option (Fin (S.r + 1))) (G^[5] m) 0 0 0).2.2.2.1 1
          (by simp [Nat.one_le_two_pow])
      · simp only [map_one, one_mul, aeval_X]
        rfl
  choose numPoly2 denPoly2 hqa hqb hqNonvanish hQuotEq using hquot
  choose elimPoly hPolySpec10 hLeadNe2 hEta3 using fun l => exists_bounded_relation_lead_ne_zero hu (hTBound8 l)
  let reindex2 : MvPolynomial (Fin Γ.a) ℤ →+*
      MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ :=
    (rename (Sum.inr ∘ Sum.inl)).toRingHom
  let mappedPolys := fun l => (elimPoly l).map reindex2
  have hg1 : S.ω.g ≤ m := by
    obtain ⟨_, hSpec80, -⟩ := hS
    exact hSpec80.2.2.2.2.2.1.trans hgm
  have hCardLe3 : Fintype.card (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ≤ G^[6] m := by
    have hp : Γ.p ≤ G m := by have := Γ.card; omega
    have hGLeG : S.ω.g ≤ G m := hg1.trans (hlt m).le
    have h1 : Γ.p * S.ω.g ≤ G^[2] m := (hsum 1 m Γ.p S.ω.g hp hGLeG).2.1
    have hrLe10 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hGProp 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) hNBound hrLe10).2.1
    have h3 : Γ.p * S.ω.g + N * (S.r + 1) ≤ G^[4] m :=
      (hsum 3 m _ _ (h1.trans (hGProp 2 3 m m (by norm_num) le_rfl)) h2).1
    have ha : Γ.a + (S.r + 1) + 1 ≤ G^[4] m := by
      have hca := Γ.card
      have := (hsum 1 m (Γ.a + (S.r + 1)) 1 (show Γ.a + (S.r + 1) ≤ G m by omega) ((Nat.zero_lt_of_lt (hlt m)))).1
      exact this.trans (hGProp 2 4 m m (by norm_num) le_rfl)
    have h5 : Γ.p * S.ω.g + N * (S.r + 1) + (Γ.a + (S.r + 1) + 1) ≤ G^[5] m := (hsum 4 m _ _ h3 ha).1
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    have hG5Le6 : G^[5] m ≤ G^[6] m := hGProp 5 6 m m (by norm_num) le_rfl
    linarith
  have hG5Le50 : G^[5] m ≤ G^[50] m := hGProp 5 50 m m (by norm_num) le_rfl
  have hM : ∀ g'', g'' ≤ G^[6] m → G (G^[5] m + g'' + Fintype.card
      (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)))) ≤ G^[50] m := by
    intro g'' hCardLe2
    have hSumBound := (hsum 6 m _ _ (hGProp 5 6 m m (by norm_num) le_rfl) hCardLe2).1
    have h7 := (hsum 7 m _ _ hSumBound (hCardLe3.trans (hGProp 6 7 m m (by norm_num) le_rfl))).1
    calc _ ≤ G (G^[8] m) := hG.1 h7
      _ = G^[9] m := (Function.iterate_succ_apply' G 8 m).symm
      _ ≤ G^[50] m := hGProp 9 50 m m (by norm_num) le_rfl
  have hbx : ∀ q, aeval extPoint (denPoly2 q) ≠ 0 := fun q => hPreserveNonvanish _ ((hqb q).mono hG5Le50) (hqNonvanish q)
  have hR : ∀ l, (mappedPolys l).eval₂ (aeval combinedPoint).toRingHom (algebraMap C Ω (η l)) = 0 := by
    intro l
    rw [Polynomial.eval₂_map]
    have e : (aeval combinedPoint).toRingHom.comp reindex2 =
        (aeval fun i => algebraMap C Ω (Γ.u i)).toRingHom := by
      refine RingHom.ext fun p => ?_
      show aeval combinedPoint (rename (Sum.inr ∘ Sum.inl) p) = aeval (fun i => algebraMap C Ω (Γ.u i)) p
      rw [aeval_rename]
      rfl
    rw [e]
    exact eval₂_map (algebraMap C Ω) Γ.u (elimPoly l) (η l) (hEta3 l)
  have hlead : ∀ l, aeval (fun q => aeval extPoint (numPoly2 q) / aeval extPoint (denPoly2 q)) (mappedPolys l).leadingCoeff ≠ 0 := by
    intro l
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))]
    refine specialise_quotients_aeval_ne_zero hG (hM _ (hGProp 2 6 m m (by norm_num) le_rfl)) W extPoint hPreserveNonvanish numPoly2 denPoly2 (fun q => ⟨hqa q, hqb q⟩) combinedPoint hqNonvanish hQuotEq _
      (((hPolySpec10 l).2 _).rename _) ?_
    change aeval combinedPoint (rename (Sum.inr ∘ Sum.inl) (elimPoly l).leadingCoeff) ≠ 0
    rw [aeval_rename]
    have e : aeval (combinedPoint ∘ (Sum.inr ∘ Sum.inl)) (elimPoly l).leadingCoeff = algebraMap C Ω (aeval Γ.u (elimPoly l).leadingCoeff) := by
      rw [← aeval_algebraMap_apply]
      rfl
    rw [e]
    exact fun h => hLeadNe2 l ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h)
  obtain ⟨A, φ, hWAux, hwAux, hEtaAux, hPhiOnW, hφw, hSpecialization⟩ :=
    exists_specialisation_of_roots W extPoint hWx numPoly2 denPoly2 combinedPoint hbx hQuotEq (fun l => algebraMap C Ω (η l)) mappedPolys hR hlead
  have hAevalComm : ∀ p : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aeval extPoint p = algebraMap F S.E (aeval fieldPoint p) := by
    intro p
    rw [hxF, ← aeval_algebraMap_apply]
    rfl
  let quotientFamily : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) → F := fun q => aeval fieldPoint (numPoly2 q) / aeval fieldPoint (denPoly2 q)
  have hPhiEq : ∀ q, φ ⟨combinedPoint q, hwAux q⟩ = algebraMap F S.E (quotientFamily q) := fun q => by rw [hφw q, hAevalComm, hAevalComm, map_div₀]
  have hFamilyProp : Specialises2 combinedPoint quotientFamily := specialises_of_common_coordinates A φ combinedPoint hwAux quotientFamily hPhiEq
  have hVanish : ∀ (f : MvPolynomial (Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))) ℤ) (g'' : ℕ), g'' ≤ G^[6] m → Bounded2 g'' f → aeval combinedPoint f ≠ 0 →
      aeval quotientFamily f ≠ 0 := by
    intro f g'' hg hf hfw h0
    refine specialise_quotients_aeval_ne_zero hG (hM g'' hg) W extPoint hPreserveNonvanish numPoly2 denPoly2 (fun q => ⟨hqa q, hqb q⟩) combinedPoint hqNonvanish hQuotEq f hf hfw ?_
    have e : (fun q => aeval extPoint (numPoly2 q) / aeval extPoint (denPoly2 q)) = algebraMap F S.E ∘ quotientFamily :=
      funext fun q => by rw [Function.comp_apply, hAevalComm, hAevalComm, map_div₀]
    rw [e, aeval_algebraMap_apply, h0, map_zero]
  have hRatio10 : ∀ l, quotientFamily (Sum.inr (Sum.inr l)) = z l / z o := fun l =>
    (algebraMap F S.E).injective (by rw [← hPhiEq]; exact hPhiOnW (some l))
  let x' : Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F := fun i => quotientFamily (Sum.inl i)
  have hSpecX : Specialises2 W' x' := by
    intro f hf
    have h := hFamilyProp (rename Sum.inl f) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') f = 0
      rw [aeval_algebraMap_apply, hf, map_zero])
    rwa [aeval_rename] at h
  have hGIter3Le5 : G (G^[3] m) ≤ G^[5] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hGProp 4 5 m m (by norm_num) le_rfl
  have hhEvalNe : aeval x' hh ≠ 0 := by
    have h := hVanish (rename Sum.inl hh) (G (G^[3] m)) (hGIter3Le5.trans (hGProp 5 6 m m (by norm_num) le_rfl)) (hhDegree.rename _) (by
      rw [aeval_rename]
      change aeval (algebraMap C Ω ∘ W') hh ≠ 0
      rw [aeval_algebraMap_apply]
      exact fun h => hhNonvanish ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
    rwa [aeval_rename] at h
  let indexEmbed : Option (Fin N) × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) :=
    fun q => q.1.elim (Sum.inr (Sum.inr q.2)) fun j => Sum.inl (some (Sum.inr (j, q.2)))
  have hXiEq4 : pointMap = combinedPoint ∘ indexEmbed := by
    funext q
    rcases q with ⟨_ | j, l⟩ <;> rfl
  have hXiFamily : Specialises2 pointMap (quotientFamily ∘ indexEmbed) := by
    intro f hf
    have h := hFamilyProp (rename indexEmbed f) (by rw [aeval_rename, ← hXiEq4]; exact hf)
    rwa [aeval_rename] at h
  have hEvalNe13 : aeval (quotientFamily ∘ indexEmbed) hpS ≠ 0 := by
    have h := hVanish (rename indexEmbed hpS) (G (G^[4] m)) (hGIter4Le5.trans (hGProp 5 6 m m (by norm_num) le_rfl)) (hSAuxiliary.rename _) (by rw [aeval_rename, ← hXiEq4]; exact hSNe)
    rwa [aeval_rename] at h
  obtain ⟨exceptSet, hGoodPlaces, hExceptBound⟩ := exists_bad_places_boundary_count_bound S.ω z hΛ hzoNe upperThreshold hRBound
  have hOutside : ∀ v ∉ exceptSet, ∃ j, IntegralAtFinitePlace S.ω.Λ v fun l => x' (some (.inr (j, l))) := by
    intro v hvNotMem
    obtain ⟨idxJ, hjProp⟩ := hGoodPlaces v hvNotMem
    have e : (fun l => (quotientFamily ∘ indexEmbed) (none, l)) = fun l => z l / z o := funext fun l => hRatio10 l
    obtain ⟨j, hj⟩ := hCoverFst F (quotientFamily ∘ indexEmbed) hXiFamily hEvalNe13 v idxJ (by rw [e]; exact hjProp)
    exact ⟨j, hj⟩
  have hbound := hhBound F x' hSpecX hhEvalNe exceptSet hOutside
  have hsub : ∀ {ι₀ : Type} (e : ι₀ → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1))), Specialises2 (combinedPoint ∘ e) (quotientFamily ∘ e) := by
    intro ι₀ e f hf
    have h := hFamilyProp (rename e f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at h
  let inrEmbed : Fin N × Fin (S.r + 1) → Option ((Fin Γ.p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) ⊕ (Fin Γ.a ⊕ Fin (S.r + 1)) := fun q => Sum.inl (some (Sum.inr q))
  have hCardBound : Γ.a + Fintype.card (Fin N × Fin (S.r + 1)) + 1 ≤ G^[4] m := by
    have hrLe10 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hGProp 1 2 m m (by norm_num) le_rfl))
    have h2 : N * (S.r + 1) ≤ G^[3] m := (hsum 2 m N (S.r + 1) hNBound hrLe10).2.1
    have hca := Γ.card
    have ha : Γ.a + 1 ≤ G^[3] m :=
      ((hsum 1 m Γ.a 1 (show Γ.a ≤ G m by omega) (Nat.zero_lt_of_lt (hlt m))).1).trans
        (hGProp 2 3 m m (by norm_num) le_rfl)
    have h4 : N * (S.r + 1) + (Γ.a + 1) ≤ G^[4] m := (hsum 3 m _ _ h2 ha).1
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    linarith
  choose liftPoly15 hCoeffBounded hExistsCoeff hEvalEq71 using fun i => exists_bounded_reverse_relation hT.1 hG (E := S.E) Γ.u hu
    (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) hCardBound
    (fun q => ((hy q.1).2.2.2.1 q.2).1.mono hG2Le4) (fun D hD => hDifferentialSpec D fun j l => hD (j, l)) i
  have hGIter4Le6 : G (G (G^[4] m)) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 4 m, ← Function.iterate_succ_apply' G 5 m]
  have root := hT.2.2.2.2.2.2.1
  have hHtBound : ∀ i, StatementData.ht (quotientFamily (Sum.inr (Sum.inl i))) ≤
      G (G (G (G^[4] m))) * (1 + ∑ q, StatementData.ht (quotientFamily (inrEmbed q))) := by
    intro i
    refine root _ F _ (fun q => quotientFamily (inrEmbed q)) _ (liftPoly15 i) (hCoeffBounded i) ?_ ?_
    · obtain ⟨k, hk⟩ := hExistsCoeff i
      refine ⟨k, ?_⟩
      have h := hVanish (rename inrEmbed ((liftPoly15 i).coeff k)) _ hGIter4Le6 (((hCoeffBounded i).2 k).rename _) (by
        rw [aeval_rename]
        change aeval (algebraMap C Ω ∘ fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) _ ≠ 0
        rw [aeval_algebraMap_apply]
        exact fun h => hk ((map_eq_zero_iff _ (algebraMap C Ω).injective).1 h))
      rwa [aeval_rename] at h
    · have hEvalMap := eval₂_map (algebraMap C Ω) (fun q : Fin N × Fin (S.r + 1) => y q.1 q.2) (liftPoly15 i) (Γ.u i) (hEvalEq71 i)
      have hs := hsub (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) inrEmbed)
      rw [show combinedPoint ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) inrEmbed) =
          fun o => o.elim (combinedPoint (Sum.inr (Sum.inl i))) (combinedPoint ∘ inrEmbed) from funext fun o => by cases o <;> rfl,
        show quotientFamily ∘ (fun o : Option (Fin N × Fin (S.r + 1)) => o.elim (Sum.inr (Sum.inl i)) inrEmbed) =
          fun o => o.elim (quotientFamily (Sum.inr (Sum.inl i))) (quotientFamily ∘ inrEmbed) from funext fun o => by cases o <;> rfl] at hs
      exact eval2_eq_zero_of_specialises hs (liftPoly15 i) hEvalMap
  let e : Fin (S.r + 1) → S.E := fun l => φ ⟨algebraMap C Ω (η l), hEtaAux l⟩
  have hEvalComp6 : (fun q => φ ⟨combinedPoint q, hwAux q⟩) = algebraMap F S.E ∘ quotientFamily := funext hPhiEq
  have hQuotEq2 : (fun q => aeval extPoint (numPoly2 q) / aeval extPoint (denPoly2 q)) = algebraMap F S.E ∘ quotientFamily :=
    funext fun q => by rw [Function.comp_apply, hAevalComm, hAevalComm, map_div₀]
  have hLeadNe : ∀ l, aeval quotientFamily (mappedPolys l).leadingCoeff ≠ 0 := by
    intro l h0
    apply hlead l
    rw [hQuotEq2, aeval_algebraMap_apply, h0, map_zero]
  have hRoot : ∀ l, Polynomial.aeval (e l) ((mappedPolys l).map (aeval quotientFamily).toRingHom) = 0 := by
    intro l
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have e1 : (algebraMap F S.E).comp (aeval (R := ℤ) quotientFamily).toRingHom =
        (aeval (R := ℤ) fun q => φ ⟨combinedPoint q, hwAux q⟩).toRingHom := by
      rw [hEvalComp6]
      refine RingHom.ext fun p => ?_
      show algebraMap F S.E (aeval quotientFamily p) = aeval (algebraMap F S.E ∘ quotientFamily) p
      rw [aeval_algebraMap_apply]
    rw [e1]
    exact hSpecialization l
  obtain ⟨F', hF', hMemFPrime, hFieldProp⟩ := exists_number_field_degree_le_prod e (fun _ => G (G m)) fun l =>
    ⟨_, fun h0 => hLeadNe l (by
        have h := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval (R := ℤ) quotientFamily).toRingHom (hLeadNe l)
        rw [h0, Polynomial.leadingCoeff_zero] at h
        exact h.symm),
      Polynomial.natDegree_map_le.trans (Polynomial.natDegree_map_le.trans (hPolySpec10 l).1), hRoot l⟩
  let yQ : Fin (S.r + 1) → F' := fun l => ⟨e l, hMemFPrime l⟩
  have hVanishImp : ∀ q : MvPolynomial (Fin (S.r + 1)) S.k, aeval η q = 0 → aeval e q = 0 := by
    intro q hq
    have hAevalZero : aeval (fun l => algebraMap C Ω (η l)) (map (algebraMap S.k S.E) q) = 0 := by
      rw [aeval_map_algebraMap, show (fun l => algebraMap C Ω (η l)) = algebraMap C Ω ∘ η from rfl,
        aeval_algebraMap_apply, hq, map_zero]
    have h := aeval_eq_zero_of_subalgebra_map A φ (fun l => algebraMap C Ω (η l)) hEtaAux _ hAevalZero
    rwa [aeval_map_algebraMap] at h
  have heo : e o = 1 := by
    have h := hVanishImp (X o - 1) (by simp [hη.2.1])
    simpa [sub_eq_zero] using h
  obtain ⟨Q, hQ⟩ : ∃ Q : S.G.RationalPoint2 S.E, Q.Has2 e :=
    importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous (fun i => hVanishImp _ (hη.2.2 i))
      ⟨o, hη.1, by rw [heo]; exact one_ne_zero⟩
  have hPProp : P.Has2 fun l => φ ⟨ξ l, hWAux (some l)⟩ := by
    have e2 : (fun l => φ ⟨ξ l, hWAux (some l)⟩) = x := funext fun l => hPhiOnW (some l)
    rw [e2]
    exact hPx
  obtain ⟨hPQ, hQProp⟩ := specialise_coset_containment S hHasXi hSegProp hSegBound (by rw [← hδ]; exact hSegDelta) hstab hσ
    ((hHasXi.isOn_iff_of_chart_coordinates hσ).2 hAevalXiZero) A φ (fun l => hWAux (some l)) hEtaAux hPProp hQ
  obtain ⟨hlt', -, -, hIterMono, -⟩ := growth_closure_properties_hold G' hJ'.1
  have hGLeNext : ∀ b, G' b ≤ G'' b := fun b =>
    (hIterMono 1 (G'^[99] b) b b ((Nat.zero_lt_of_lt (hlt' b)).trans_le (hIterMono 1 99 b b (by norm_num) le_rfl))
      le_rfl).trans (hJ'.2 b)
  have hto : ∀ i, i ≤ 50 → G^[i] m ≤ G'' g := fun i hi =>
    ((hGProp i 50 m m hi le_rfl).trans hIterMBound).trans (hGLeNext g)
  have hIterMono2 : ∀ i, i ≤ 10 → G^[i] m ≤ G^[10] m := fun i hi => hGProp i 10 m m hi le_rfl
  haveI := hF'
  let coeffVals : Fin Γ.a → F := fun i => quotientFamily (Sum.inr (Sum.inl i))
  have hYQHeight : ∀ l, StatementData.ht (yQ l) ≤ G (G (G m)) * (1 + ∑ i, StatementData.ht (coeffVals i)) := by
    intro l
    have h := root (G (G m)) F' (Fin Γ.a) (fun i => algebraMap F F' (coeffVals i)) (yQ l) (elimPoly l) (hPolySpec10 l) ?_ ?_
    · simpa only [ht_algebra_map] using h
    · refine ⟨(elimPoly l).natDegree, ?_⟩
      change aeval (algebraMap F F' ∘ coeffVals) (elimPoly l).leadingCoeff ≠ 0
      rw [aeval_algebraMap_apply]
      refine (map_ne_zero _).2 ?_
      have h1 := hLeadNe l
      rw [Polynomial.leadingCoeff_map_of_injective
        (rename_injective _ (Sum.inr_injective.comp Sum.inl_injective))] at h1
      change aeval quotientFamily (rename (Sum.inr ∘ Sum.inl) (elimPoly l).leadingCoeff) ≠ 0 at h1
      rwa [aeval_rename] at h1
    · apply (algebraMap F' S.E).injective
      rw [map_zero, Polynomial.hom_eval₂]
      have hCompEq : (algebraMap F' S.E).comp (aeval (R := ℤ) fun i => algebraMap F F' (coeffVals i)).toRingHom =
          (aeval (R := ℤ) fun q => φ ⟨combinedPoint q, hwAux q⟩).toRingHom.comp reindex2 := by
        refine RingHom.ext fun p => ?_
        show algebraMap F' S.E (aeval (algebraMap F F' ∘ coeffVals) p) =
          aeval (fun q => φ ⟨combinedPoint q, hwAux q⟩) (rename (Sum.inr ∘ Sum.inl) p)
        rw [aeval_rename, aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply F F' S.E, hEvalComp6,
          ← aeval_algebraMap_apply]
        rfl
      rw [hCompEq, ← Polynomial.eval₂_map]
      exact hSpecialization l
  have hFinrankLe : finrank F F' ≤ G^[3] m := by
    have hrLe10 : S.r + 1 ≤ G^[2] m := hr1.trans ((hlt m).le.trans (hGProp 1 2 m m (by norm_num) le_rfl))
    have hPowLe : (G (G m)) ^ (S.r + 1) ≤ G^[3] m := (hsum 2 m (G^[2] m) (S.r + 1) le_rfl hrLe10).2.2.1
    calc finrank F F' ≤ ∏ _l : Fin (S.r + 1), G (G m) := hFieldProp
      _ = (G (G m)) ^ (S.r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ G^[3] m := hPowLe
  refine ⟨H, Q, F', hF', yQ, ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, δ, o', b, T',
    hOutput2.2.1, hOutput2.1.2.1, hOutput2.2.2.1, fun l => (hOutput2.2.2.2 l).mono (hto 2 (by norm_num)),
    fun p => by rw [← SetLike.mem_coe, ← hSegDelta]; rfl⟩, hQ, hPQ, hQProp, ?_, ?_⟩
  · exact hFinrankLe.trans (hto 3 (by norm_num))
  set d := finrank ℚ F with hdDef2
  have hD : (1 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc : 0 ≤ S.ω.boundaryCount2 z := by
    unfold importedLogForms.boundaryCount2
    refine finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg ?_
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
  have hHtNonneg : ∀ {L : Type} [Field L] [NumberField L] (t : L), 0 ≤ StatementData.ht t := fun t =>
    div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have hSumNonneg : 0 ≤ ∑ q, StatementData.ht (quotientFamily (inrEmbed q)) := Finset.sum_nonneg fun _ _ => hHtNonneg _
  have hCoeffSumNonneg : 0 ≤ ∑ i, StatementData.ht (coeffVals i) := Finset.sum_nonneg fun _ _ => hHtNonneg _
  have hY : (d : ℝ) * ∑ q, StatementData.ht (quotientFamily (inrEmbed q)) ≤ (G^[10] m : ℝ) * (S.ω.boundaryCount2 z + d * Real.log upperThreshold) +
      (G (G^[10] m + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have hDegScale : (d : ℝ) * ∑ q, StatementData.ht (quotientFamily (inrEmbed q)) = ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      show (d : ℝ) * (Height.logHeight₁ (quotientFamily (inrEmbed q)) / d) = _
      field_simp
      rfl
    have hSubsumLe : ∑ q, Height.logHeight₁ (x' (some (Sum.inr q))) ≤ ∑ i, Height.logHeight₁ (x' i) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type]
      have h1 := Height.zero_le_logHeight₁ (x' none)
      have h2 : 0 ≤ ∑ a, Height.logHeight₁ (x' (some (Sum.inl a))) :=
        Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _
      linarith
    have hR1 : 0 ≤ Real.log upperThreshold := Real.log_nonneg (by exact_mod_cast hRBound)
    have hIterLe : (G (G^[3] m) : ℝ) ≤ G^[10] m := by
      exact_mod_cast (show G (G^[3] m) ≤ G^[10] m from
        (Function.iterate_succ_apply' G 3 m).symm.le.trans (hIterMono2 4 (by norm_num)))
    have hGMono : (G (G^[3] m + d) : ℝ) ≤ G (G^[10] m + d) := by
      exact_mod_cast hG.1 (Nat.add_le_add_right (hIterMono2 3 (by norm_num)) d)
    have hcs : 0 ≤ S.ω.boundaryCount2 z + d * Real.log upperThreshold := by positivity
    have hMulBound := mul_le_mul_of_nonneg_left hExceptBound (Nat.cast_nonneg (G (G^[3] m)) : (0 : ℝ) ≤ G (G^[3] m))
    have hMulRight := mul_le_mul_of_nonneg_right hIterLe hcs
    have hMulDisc := mul_le_mul_of_nonneg_right hGMono (show (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)| by linarith)
    rw [hDegScale]
    linarith [hSubsumLe, hbound]
  have hU : ∑ i, StatementData.ht (coeffVals i) ≤ (Γ.a : ℝ) * (G^[10] m : ℝ) * (1 + ∑ q, StatementData.ht (quotientFamily (inrEmbed q))) := by
    have h7 : (G (G (G (G^[4] m))) : ℝ) ≤ G^[10] m := by exact_mod_cast (hIterMono2 7 (by norm_num))
    calc ∑ i, StatementData.ht (coeffVals i) ≤ ∑ _i : Fin Γ.a, (G^[10] m : ℝ) * (1 + ∑ q, StatementData.ht (quotientFamily (inrEmbed q))) :=
          Finset.sum_le_sum fun i _ => (hHtBound i).trans (mul_le_mul_of_nonneg_right h7 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hV : ∑ l, StatementData.ht (yQ l) ≤ ((S.r + 1 : ℕ) : ℝ) * (G^[10] m : ℝ) * (1 + ∑ i, StatementData.ht (coeffVals i)) := by
    have h3 : (G (G (G m)) : ℝ) ≤ G^[10] m := by exact_mod_cast (hIterMono2 3 (by norm_num))
    calc ∑ l, StatementData.ht (yQ l) ≤ ∑ _l : Fin (S.r + 1), (G^[10] m : ℝ) * (1 + ∑ i, StatementData.ht (coeffVals i)) :=
          Finset.sum_le_sum fun l _ => (hYQHeight l).trans (mul_le_mul_of_nonneg_right h3 (by linarith))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hL : logHeight yQ ≤ (finrank F F' : ℝ) * d * ∑ l, StatementData.ht (yQ l) := by
    calc logHeight yQ ≤ (finrank ℚ F' : ℝ) * ∑ l, StatementData.ht (yQ l) := log_height_le_degree_mul_sum_ht yQ
      _ = _ := by rw [← Module.finrank_mul_finrank ℚ F F']; push_cast; ring
  have ha : Γ.a ≤ G^[10] m := (by have := Γ.card; omega : Γ.a ≤ G m).trans (hIterMono2 1 (by norm_num))
  have hn : S.r + 1 ≤ G^[10] m := hr1.trans ((hlt m).le.trans (hIterMono2 1 (by norm_num)))
  have hR' : upperThreshold ≤ G^[10] m := hRBoundAlt.trans (hGIter4Le5.trans (hIterMono2 5 (by norm_num)))
  exact nested_bound_of_iterated_lifts hIndexJ hJ' hIterMBound hc hD (hFinrankLe.trans (hIterMono2 3 (by norm_num))) ha hn hRBound hR' hY hU hV hL

end CosetListReduction

open CosetListReduction in
theorem bounded_coset_list_reduction : CosetListReduction := by
  intro G G' G'' hIndexJ hJ' hT hGenericLift hUnivPoint hGrowthAux21 derivExpansion hIntApprox hLocalBounds2 hSpecHeight g k _ _ θ r ι ι' _ ρ hρ ω G₀ hHomogSpan hSchemeCrit hsize hGenProp K _ _ o ζ
    hgen σ hσ hSized3 F E _ _ _ _ _ _ _ _ z P hP hSigma20
  haveI : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  haveI : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact exists_bounded_coset_representative hIndexJ hJ' hT hGenericLift hUnivPoint hGrowthAux21 derivExpansion hIntApprox hLocalBounds2 hSpecHeight ⟨k, r, ι, ρ, hρ, ω, G₀, hHomogSpan, hSchemeCrit, E⟩
    ⟨inferInstance, hsize, hGenProp⟩ K o ζ hgen hσ hSized3 F z P hP hSigma20

end ArithmeticResults.LogCotangent2
