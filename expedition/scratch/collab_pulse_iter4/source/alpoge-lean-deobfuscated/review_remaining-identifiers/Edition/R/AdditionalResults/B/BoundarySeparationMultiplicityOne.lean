/- Reading edition
Combines congruence lemmas, list facts, and boundary divisor reductions to show that in
multiplicity one the coefficient cover resolution satisfies the auxiliary center condition
at each stage and provides auxiliary stages.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealBasics
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.O.OpenRestrictionOfCenterCertificates
import R.AdditionalResults.C.CenterConditionCasesAndMonotonicity
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.M.MarkedBlowupStageTransportAndAppend
import R.AdditionalResults.M.MarkedStageCenterCertificates
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BoundarySeparationInduction
import R.AdditionalResults.C.CoefficientCoverBoundarySeparation
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverResolutionProperties
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoefficientCoverAuxiliaryCenters
import R.AdditionalResults.A.AdaptedHypersurfacesAlongBlowups
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem auxiliary_center_condition_congr {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N') (hDataZ : Z = Z')
    (h : AuxiliaryCenterCondition W p N μ Mem Z) : AuxiliaryCenterCondition W p' N' μ Mem Z' := by
  subst hp
  subst hN
  subst hDataZ
  exact h

private theorem center_condition_congr_mult {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m m' : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : m = m') (h : CenterCondition W p I m Mem Z) :
    CenterCondition W p I m' Mem Z := by
  subst hm
  exact h

private theorem mem_boundary_support_of_mem {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequenceData p I m E) (i : ℕ) (J : (s.obj i).IdealSheafData)
    (hIndexJ : J ∈ s.boundary i) (x : ↥(s.obj i))
    (hx : x ∈ (J.support : Set ↥(s.obj i))) : x ∈ (s.stage5 i).boundarySupport2 := by
  refine (MarkedBlowupStage.mem_boundary_support_iff2 (s.stage5 i) x).2 ⟨J, ?_, hx⟩
  rw [MarkedBlowupSequenceData.stage_boundary]
  exact hIndexJ

private theorem get_zero_of_eq_cons {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (h0 : 0 < l.length) : l.get ⟨0, h0⟩ = a := by
  subst hl
  rfl

private theorem get_mem_tail_of_ne_zero {α : Type _} (l : List α) (a : α) (L : List α)
    (hl : l = a :: L) (idx : Fin l.length) (hidx : (idx : ℕ) ≠ 0) : l.get idx ∈ L := by
  subst hl
  obtain ⟨n, hn⟩ := idx
  cases n with
  | zero => exact absurd rfl hidx
  | succ m =>
      have hm : m < L.length := by simpa using hn
      show L.get ⟨m, hm⟩ ∈ L
      simp

private theorem controlled_ideal_of_sequence {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : MarkedBlowupSequence p I m E) (I' : X.IdealSheafData) (m' : ℕ)
    (hI : I' = I) (hm : m' = m) (i : ℕ) (hi : i ≤ s.length) :
    (BlowupSequenceData.ofBlowupSequence s.toBlowupSequence2).controlledIdeal I' m' i = s.ideal i := by
  subst hI
  subst hm
  exact MarkedBlowupSequenceData.ofMarkedSequence_controlledIdeal_eq s i hi

private theorem adapted_hypersurface_congr2 {k : Type u} [Field k] {X : Scheme.{u}}
    (p p' : X ⟶ Spec (CommRingCat.of k))
    (hfp : LocallyOfFiniteType p) (hFP2 : LocallyOfFiniteType p')
    {A A' H H' : X.IdealSheafData} {μ μ' : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H') (hμ : μ = μ')
    (hyp : @IsAdaptedHypersurface k _ X p hfp A μ H) :
    @IsAdaptedHypersurface k _ X p' hFP2 A' μ' H' := by
  subst hp
  subst hA
  subst hH
  subst hμ
  exact hyp

private theorem coefficient_ideal_mult_one {k : Type u} [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (hfp : LocallyOfFiniteType p)
    (I : X.IdealSheafData) (m : ℕ) (hm : m = 1) :
    @SchemeGeometry.coefficientIdeal k _ _ X p hfp I m = I := by
  subst hm
  exact SchemeGeometry.coefficientIdeal_one k p I

private theorem ideal_support_subset_hypersurface_transform (hCoverCenter : CoverCenterHypotheses.{u}) (S : ResolutionProblem.{u})
    (hWitness : S.Valid3) [LocallyOfFiniteType S.structureMap2]
    (hSplit23 : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞)) (hm1 : S.mult = 1)
    (H : S.scheme.IdealSheafData)
    (hH : IsAdaptedHypersurface S.base S.structureMap2 S.ideal S.mult H)
    (u : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary) (t : ℕ) (ht : t ≤ u.length)
    (hLocallyFiniteType2 : LocallyOfFiniteType (u.proj t ≫ S.structureMap2))
    (hSmoothProj : Smooth (u.proj t ≫ S.structureMap2))
    (hCharZero3 : CharZero S.base) :
    ((u.ideal t).support : Set ↥(u.obj t))
      ⊆ ((u.toBlowupSequenceData.strictTransformAt t H).support : Set ↥(u.obj t)) := by
  have := hLocallyFiniteType2
  have := hSmoothProj
  have := hCharZero3
  have hadm := adapted_hypersurface_transformAt hCoverCenter S hWitness hSplit23 H hH u t ht
  have hsub := hadm.order_locus_subset_support (le_of_eq hm1.symm)
  rw [BoundarySeparation.transform_at_eq_strict_transform u H t] at hsub
  intro x hx
  apply hsub
  rw [SchemeGeometry.mem_order_locus_iff]
  have hcoe : ((S.mult : ℕ) : ℕ∞) = 1 := by simp [hm1]
  rw [hcoe]
  exact (SchemeGeometry.one_le_order_at_iff_mem_support (u.ideal t) x).2 hx

private theorem aux_center_condition_mult_one_of_divisor {k : Type u} [Field k] {W : Scheme.{u}}
    (hSmoothEtale : OpenImmersionCompatibility k) (p : W ⟶ Spec (CommRingCat.of k))
    (N : W.IdealSheafData) (Mem : Set ↥W) (Z : W.IdealSheafData) (idealSheaf2 : W.IdealSheafData)
    (hDMemInv : IsSmoothEffectiveCartierDivisor p idealSheaf2)
    (hSupportSub4 : (↑N.support : Set ↥W) ⊆ (↑idealSheaf2.support : Set ↥W))
    (hSubset56 : (↑Z.support : Set ↥W) ⊆ (↑idealSheaf2.support : Set ↥W))
    (hLocalCases : IsOpen (⇑idealSheaf2.subschemeι ⁻¹' (↑Z.support : Set ↥W)) ∨
      ∃ J : idealSheaf2.subscheme.IdealSheafData, SupportContainsNoComponent J ∧
        (∀ x : ↥idealSheaf2.subscheme, idealSheaf2.subschemeι x ∉ Mem →
          ∃ V : idealSheaf2.subscheme.Opens, x ∈ V ∧
            J.comap V.ι = (N.comap idealSheaf2.subschemeι).comap V.ι) ∧
        CenterCondition idealSheaf2.subscheme (idealSheaf2.subschemeι ≫ p) J 1 (⇑idealSheaf2.subschemeι ⁻¹' Mem)
          (Z.comap idealSheaf2.subschemeι)) :
    AuxiliaryCenterCondition W p N 1 Mem Z := by
  have hOpenImm : IsOpenImmersion (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) :=
    hSmoothEtale.openImmersionComap _ _
  have hStalkProp : ∀ x : ↥(idealSheaf2.comap (⊤ : W.Opens).ι).subscheme,
      (⊤ : W.Opens).ι ((idealSheaf2.comap (⊤ : W.Opens).ι).subschemeι x)
        = idealSheaf2.subschemeι ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) x) := by
    intro x
    have hc := comap_subscheme_comm (⊤ : W.Opens).ι idealSheaf2
    have h2 := congrArg
      (fun f : (idealSheaf2.comap (⊤ : W.Opens).ι).subscheme ⟶ W => f.base x) hc
    simpa using h2.symm
  have hSupportProp : ∀ y, y ∈ (N.comap (⊤ : W.Opens).ι).support →
      y ∈ (idealSheaf2.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [SchemeGeometry.mem_comap_support_iff] at hy ⊢
    exact hSupportSub4 hy
  have hSuppComap : ∀ y, y ∈ (Z.comap (⊤ : W.Opens).ι).support →
      y ∈ (idealSheaf2.comap (⊤ : W.Opens).ι).support := by
    intro y hy
    rw [SchemeGeometry.mem_comap_support_iff] at hy ⊢
    exact hSubset56 hy
  rcases hLocalCases with hCase | ⟨J, hJSpec5, hJLocal, hStep27⟩
  · refine AuxiliaryCenterCondition.descend5 (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => idealSheaf2.comap (⊤ : W.Opens).ι)
      (fun _ _ => hSmoothEtale.openImmersionCompat _ p idealSheaf2 hDMemInv)
      (fun _ _ => hSupportProp) (fun _ _ => hSuppComap)
      (fun _ _ => none) ?_ ?_ ?_ ?_
    · intro _ _ _
      have key : IsOpen (⇑(comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹'
          (⇑idealSheaf2.subschemeι ⁻¹' (↑Z.support : Set ↥W))) :=
        ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ
          (⟨_, hCase⟩ : idealSheaf2.subscheme.Opens)).isOpen
      convert key using 1
      ext x
      simp only [Set.mem_preimage]
      rw [← hStalkProp x]
      exact SchemeGeometry.mem_comap_support_iff (⊤ : W.Opens).ι Z _
    · intro _ _ _ hComapEq7; exact absurd hComapEq7 (by simp)
    · intro _ _ _ hComapEq7; exact absurd hComapEq7 (by simp)
    · intro _ _ _ hComapEq7; exact absurd hComapEq7 (by simp)
  · refine AuxiliaryCenterCondition.descend5 (fun _ _ => ⊤) (fun _ _ => trivial)
      (fun _ _ => idealSheaf2.comap (⊤ : W.Opens).ι)
      (fun _ _ => hSmoothEtale.openImmersionCompat _ p idealSheaf2 hDMemInv)
      (fun _ _ => hSupportProp) (fun _ _ => hSuppComap)
      (fun _ _ => some (J.comap (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2))) ?_ ?_ ?_ ?_
    · intro _ _ hcon; exact absurd hcon (by simp)
    · intro _ _ localIdeal hComapEq7
      obtain rfl : localIdeal = J.comap (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) := by simpa using hComapEq7.symm
      exact hSmoothEtale.openImmersionIdeal _ J hJSpec5
    · intro _ _ localIdeal hComapEq7 x hx
      obtain rfl : localIdeal = J.comap (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) := by simpa using hComapEq7.symm
      have hx' : idealSheaf2.subschemeι ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) x) ∉ Mem := by
        intro hc
        apply hx
        have hkx := hStalkProp x
        simpa [hkx] using hc
      obtain ⟨V, hV, hVSpec⟩ := hJLocal _ hx'
      refine ⟨(comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V, hV, ?_⟩
      have e1 : ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V).ι
            ≫ comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2
          = Scheme.Hom.resLE (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) V
              ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V) le_rfl ≫ V.ι :=
        (Scheme.Hom.resLE_comp_ι _ _).symm
      calc (J.comap (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2)).comap
              ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V).ι
          = J.comap (((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V).ι
              ≫ comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = J.comap (Scheme.Hom.resLE (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) V
              ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V) le_rfl ≫ V.ι) := by rw [e1]
        _ = (J.comap V.ι).comap (Scheme.Hom.resLE (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) V
              ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V) le_rfl) :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = ((N.comap idealSheaf2.subschemeι).comap V.ι).comap
              (Scheme.Hom.resLE (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) V
                ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V) le_rfl) := by rw [hVSpec]
        _ = (N.comap idealSheaf2.subschemeι).comap
              (Scheme.Hom.resLE (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) V
                ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V) le_rfl ≫ V.ι) :=
              (Scheme.IdealSheafData.comap_comp _ _ _).symm
        _ = (N.comap idealSheaf2.subschemeι).comap
              (((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V).ι
                ≫ comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) := by rw [e1]
        _ = ((N.comap idealSheaf2.subschemeι).comap (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2)).comap
              ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V).ι :=
              Scheme.IdealSheafData.comap_comp _ _ _
        _ = (N.comap (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2 ≫ idealSheaf2.subschemeι)).comap
              ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (N.comap ((idealSheaf2.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι)).comap
              ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V).ι := by
              rw [comap_subscheme_comm]
        _ = ((N.comap (⊤ : W.Opens).ι).comap (idealSheaf2.comap (⊤ : W.Opens).ι).subschemeι).comap
              ((comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹ᵁ V).ι := by
              rw [Scheme.IdealSheafData.comap_comp]
    · intro _ _ localIdeal hComapEq7
      obtain rfl : localIdeal = J.comap (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) := by simpa using hComapEq7.symm
      have hpc := CenterCondition.comap_of_open_immersion hSmoothEtale hStep27
        (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2)
      have e2 : comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2 ≫ (idealSheaf2.subschemeι ≫ p)
          = (idealSheaf2.comap (⊤ : W.Opens).ι).subschemeι ≫ ((⊤ : W.Opens).ι ≫ p) :=
        comap_subscheme_comm_assoc2 _ _ _
      have hPreimageEq2 : (⇑(comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2) ⁻¹' (⇑idealSheaf2.subschemeι ⁻¹' Mem))
          = ⇑((idealSheaf2.comap (⊤ : W.Opens).ι).subschemeι ≫ (⊤ : W.Opens).ι) ⁻¹' Mem := by
        ext x
        simp only [Set.mem_preimage]
        rw [← hStalkProp x]
        simp
      have hComapEq : (Z.comap idealSheaf2.subschemeι).comap (comapSubschemeMap (⊤ : W.Opens).ι idealSheaf2)
          = (Z.comap (⊤ : W.Opens).ι).comap (idealSheaf2.comap (⊤ : W.Opens).ι).subschemeι := by
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
          comap_subscheme_comm]
      rw [e2, hPreimageEq2, hComapEq] at hpc
      exact hpc

namespace BoundarySeparation

theorem auxiliary_stages_of_mult_one (hCoverCenter : CoverCenterHypotheses.{u})
    (hopen : ∀ (k : Type u) [Field k], OpenImmersionCompatibility k)
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u}) (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T) (hMult : T.mult = 1) :
    AuxiliaryStagesAfterBoundary hinv A P T h := by
  intro hft hProp i hi
  have hFiniteType : LocallyOfFiniteType ((fullBoundaryResolution T h.valid hinv A).proj
      (fullBoundaryResolution T h.valid hinv A).length ≫
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2) := hft
  have hCoeffProp : (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).Valid3 := coefficient_cover_problem_standard hCoverCenter P T h
  have hOrderBound : ∀ x : ↥(CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).scheme,
      orderAt (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).ideal x
        ≤ (((CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult : ℕ) : ℕ∞) :=
    coefficient_cover_order_bound2 hCoverCenter P T h
  have hS1 : (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult = 1 := by
    simp [CoordinateCoverResolutionEquations.coefficient_cover_problem_mult, CoordinateCoverResolutionEquations.problemCoefficientWeight, hMult, SchemeGeometry.coefficient_weight_one]
  have hMultPos : 1 ≤ (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult := le_of_eq hS1.symm
  have hcz : CharZero (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).base := hCoeffProp.charZero
  have hSmooth : Smooth ((fullBoundaryResolution T h.valid hinv A).proj
      (fullBoundaryResolution T h.valid hinv A).length ≫
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2) :=
    smooth_proj_comp hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hCoeffProp
      (fullBoundaryResolution T h.valid hinv A) (fullBoundaryResolution T h.valid hinv A).length le_rfl
  have hStep34 := coefficient_cover_coordinate_adapted hCoverCenter P T h
  have hInv7 := adapted_hypersurface_transformAt hCoverCenter
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hCoeffProp hOrderBound (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)
    hStep34 (fullBoundaryResolution T h.valid hinv A) (fullBoundaryResolution T h.valid hinv A).length le_rfl
  have hTower7 : CoordinateCoverResolution.transformAt (fullBoundaryResolution T h.valid hinv A)
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid) (fullBoundaryResolution T h.valid hinv A).length
      = CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid) :=
    (CoordinateCoverResolution.finalTransform_eq_transformAt _ _).symm
  have hBaseCompat : IsAdaptedHypersurface (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).base
      ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
      ((fullBoundaryResolution T h.valid hinv A).ideal (fullBoundaryResolution T h.valid hinv A).length)
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult
      (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)) :=
    adapted_hypersurface_congr2
      ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
      ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
      hFiniteType hFiniteType rfl rfl hTower7 rfl hInv7
  obtain ⟨_, hV2, hP2, _, _, _⟩ := auxiliary_problem_properties hCoverCenter hinv P hmono A B hspec T h
  have hV' : (auxiliaryAfterBoundary T h.valid hinv A hft).Valid3 := hV2
  have hP' : P (auxiliaryAfterBoundary T h.valid hinv A hft).dim := hP2
  have hAuxFiniteType : LocallyOfFiniteType (auxiliaryAfterBoundary T h.valid hinv A hft).structureMap2 := by
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_structure_map]; exact hft
  have hCharZeroBase : CharZero (auxiliaryAfterBoundary T h.valid hinv A hft).base := hV'.charZero
  have hAuxValid : (auxiliaryAfterBoundary T h.valid hinv A hft).OrderBoundedByMult :=
    CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hCoeffProp hMultPos hOrderBound
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length hV'
  have hAuxProp : (auxiliaryAfterBoundary T h.valid hinv A hft).DifferentialPowerCondition hAuxFiniteType :=
    CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hCoeffProp hMultPos hOrderBound
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length hV'
  have hBoundaryEq : (auxiliaryAfterBoundary T h.valid hinv A hft).boundary
      = CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)
        :: List.drop (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
            ((fullBoundaryResolution T h.valid hinv A).boundary
              (fullBoundaryResolution T h.valid hinv A).length) :=
    CoordinateCoverResolutionEquations.auxiliary_problem_boundary _ _ _ _ _
  have hBoundaryPos : 0 < (auxiliaryAfterBoundary T h.valid hinv A hft).boundary.length := by
    rw [hBoundaryEq]; simp
  obtain ⟨D, b, hDMemInv, hD0, hDOrder, hDRel, hDSpec4_2, hDSpec5_2, hExistsJ⟩ :=
    (hspec 0).shape (auxiliaryAfterBoundary T h.valid hinv A hft) hV' hP' hAuxValid hAuxProp hBoundaryPos
  have hMultBound : SchemeGeometry.coefficientWeight2 (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult
      = (auxiliaryAfterBoundary T h.valid hinv A hft).mult :=
    (CoordinateCoverResolutionEquations.auxiliary_problem_mult _ _ _ _ _).symm
  have hCompEq : ((fullBoundaryResolution T h.valid hinv A).proj
      (fullBoundaryResolution T h.valid hinv A).length ≫
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
      = (auxiliaryAfterBoundary T h.valid hinv A hft).structureMap2 :=
    (CoordinateCoverResolutionEquations.auxiliary_problem_structure_map _ _ _ _ _).symm
  have htm : SchemeGeometry.coefficientWeight2 (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult = 1 := by
    rw [hS1]; exact SchemeGeometry.coefficient_weight_one
  have hMultOne : (auxiliaryAfterBoundary T h.valid hinv A hft).mult = 1 := hMultBound.symm.trans htm
  have hIdealEq : (auxiliaryAfterBoundary T h.valid hinv A hft).ideal
      = CoordinateCoverRecursion.terminalCoefficientIdeal (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
        (fullBoundaryResolution T h.valid hinv A) hft :=
    CoordinateCoverRecursion.auxiliary_problem_ideal _ _ hft _ _
  have hResolved3 : CoordinateCoverRecursion.terminalCoefficientIdeal (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
        (fullBoundaryResolution T h.valid hinv A) hft
      = SchemeGeometry.coefficientIdeal (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).base
        ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
        ((fullBoundaryResolution T h.valid hinv A).ideal (fullBoundaryResolution T h.valid hinv A).length)
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult :=
    CoordinateCoverRecursion.terminal_coefficient_ideal_eq _ _ hft
  have hIdealT : (auxiliaryAfterBoundary T h.valid hinv A hft).ideal
      = (fullBoundaryResolution T h.valid hinv A).ideal (fullBoundaryResolution T h.valid hinv A).length :=
    (hIdealEq.trans hResolved3).trans
      (coefficient_ideal_mult_one
        ((fullBoundaryResolution T h.valid hinv A).proj
          (fullBoundaryResolution T h.valid hinv A).length ≫
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
        hFiniteType
        ((fullBoundaryResolution T h.valid hinv A).ideal (fullBoundaryResolution T h.valid hinv A).length)
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult hS1)
  have hPointwise16 : ∀ x : ↥(auxiliaryAfterBoundary T h.valid hinv A hft).scheme,
      orderAt (auxiliaryAfterBoundary T h.valid hinv A hft).ideal x
        ≤ (((auxiliaryAfterBoundary T h.valid hinv A hft).mult : ℕ) : ℕ∞) :=
    (ResolutionProblem.order_bounded_by_mult_iff _).1 hAuxValid
  have hSplit23 : ∀ x : ↥((fullBoundaryResolution T h.valid hinv A).obj
      (fullBoundaryResolution T h.valid hinv A).length),
      orderAt ((fullBoundaryResolution T h.valid hinv A).ideal
        (fullBoundaryResolution T h.valid hinv A).length) x
        ≤ (((CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult : ℕ) : ℕ∞) :=
    CoordinateCoverRecursion.terminal_order_at_le_mult hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hCoeffProp hOrderBound
      (fullBoundaryResolution T h.valid hinv A)
  have key := adapted_hypersurface_coeff_ideal hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).base
    ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
    ((fullBoundaryResolution T h.valid hinv A).ideal (fullBoundaryResolution T h.valid hinv A).length)
    (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult hMultPos hSplit23
    (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)) hBaseCompat
  have hBaseProp : IsAdaptedHypersurface (auxiliaryAfterBoundary T h.valid hinv A hft).base
      (auxiliaryAfterBoundary T h.valid hinv A hft).structureMap2
      (auxiliaryAfterBoundary T h.valid hinv A hft).ideal
      (auxiliaryAfterBoundary T h.valid hinv A hft).mult
      (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)) :=
    adapted_hypersurface_congr2
      ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
      (auxiliaryAfterBoundary T h.valid hinv A hft).structureMap2 hFiniteType hAuxFiniteType hCompEq
      (hIdealEq.trans hResolved3).symm rfl hMultBound key
  have hBoundaryLe : ∀ t, t ≤ (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).length →
      IsLocallyNoetherian ((BlowupSequenceData.ofBlowupSequence
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).obj t) := fun t ht =>
    auxiliary_stage_locally_noetherian hCoverCenter (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hCoeffProp
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length hV'
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) t ht
  have hBoundaryHead : (auxiliaryAfterBoundary T h.valid hinv A hft).boundary.get ⟨0, hBoundaryPos⟩
      = CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid) :=
    get_zero_of_eq_cons _ _ _ hBoundaryEq hBoundaryPos
  have hi' : i ≤ (MarkedBlowupSequenceData.ofMarkedSequence
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft))).length := by
    rw [MarkedBlowupSequenceData.ofMarkedSequence_length]
    exact le_of_lt hi
  have hK0 : D 0 = (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
      (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)).comap
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).isoZero.hom :=
    hD0.trans (congrArg (fun J => J.comap
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).isoZero.hom) hBoundaryHead)
  have hTowerLen : ∀ t < (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).length,
      D (t + 1) = strictTransformIdeal ((A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).stepMap2 t)
          ((A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).center t) (D t)
        ∨ D (t + 1) = (D t).comap
          ((A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).stepMap2 t) := by
    intro t htLe
    by_cases hbc : b = true ∧ t = 0
    · obtain ⟨hbt, htZero2⟩ := hbc
      subst htZero2
      exact Or.inr (hDRel hbt).2.2
    · exact Or.inl (hDSpec4_2 t htLe hbc)
  have hSupportEq : (↑((A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).ideal i).support :
        Set ↥((A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).obj2 i))
      ⊆ ↑(D i).support := by
    intro x hx
    have h1 := ideal_support_subset_hypersurface_transform hCoverCenter (auxiliaryAfterBoundary T h.valid hinv A hft) hV'
      hPointwise16 hMultOne
      (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)) hBaseProp
      (MarkedBlowupSequenceData.ofMarkedSequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft))) i hi'
      (locally_of_finite_type_proj_comp hCoverCenter (auxiliaryAfterBoundary T h.valid hinv A hft) hV'
        (MarkedBlowupSequenceData.ofMarkedSequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft))) i hi')
      (smooth_proj_comp hCoverCenter (auxiliaryAfterBoundary T h.valid hinv A hft) hV'
        (MarkedBlowupSequenceData.ofMarkedSequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft))) i hi')
      hCharZeroBase hx
    exact BlowupSequenceData.strict_support_subset_mixed_transform
      (MarkedBlowupSequenceData.ofMarkedSequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft))).toBlowupSequenceData
      hBoundaryLe
      (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)) D hK0 hTowerLen i hi' h1
  have hSeqProp : (BlowupSequenceData.ofBlowupSequence
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).controlledIdeal
      ((fullBoundaryResolution T h.valid hinv A).ideal (fullBoundaryResolution T h.valid hinv A).length)
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult i
      = (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).ideal i :=
    controlled_ideal_of_sequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft))
      ((fullBoundaryResolution T h.valid hinv A).ideal (fullBoundaryResolution T h.valid hinv A).length)
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult hIdealT.symm (hS1.trans hMultOne.symm) i (le_of_lt hi)
  have hChartEq : (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
        (fullBoundaryResolution T h.valid hinv A) hft
        [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp).controlledIdeal
      ((fullBoundaryResolution T h.valid hinv A).ideal (fullBoundaryResolution T h.valid hinv A).length)
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult i
      = (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).ideal i := hSeqProp
  have hChartEq4 : (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp).ideal i
      = (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).ideal i :=
    (MarkedBlowupSequenceData.controlledIdeal_eq_ideal
      (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
        (fullBoundaryResolution T h.valid hinv A) hft
        [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp) i (le_of_lt hi)).symm.trans hChartEq
  have hChartComp2 : ((auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp).stage5 i).ideal
      = (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).ideal i :=
    (MarkedBlowupSequenceData.stage_ideal
      (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
        (fullBoundaryResolution T h.valid hinv A) hft
        [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp) i).trans hChartEq4
  have hChartEq2 : (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp).center i
      = (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).center i :=
    BlowupSequenceData.ofBlowupSequence_center (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2 i
  have hce : ((auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp).stage5 i).center
      = (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).center i :=
    (MarkedBlowupSequenceData.stage_center
      (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
        (fullBoundaryResolution T h.valid hinv A) hft
        [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp) i).trans hChartEq2
  have hChartEq3 : (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp).proj i
      = (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).structureMap2 i :=
    BlowupSequenceData.ofBlowupSequence_proj (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2 i
  have hChartComp : ((auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp).stage5 i).structureMap2
      = MarkedBlowupSequence.stageStructureMap (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) i :=
    ((MarkedBlowupSequenceData.stage_structure_map
      (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
        (fullBoundaryResolution T h.valid hinv A) hft
        [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp) i).trans
      (congrArg (fun f => f ≫ ((fullBoundaryResolution T h.valid hinv A).proj
        (fullBoundaryResolution T h.valid hinv A).length ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)) hChartEq3)).trans
      ((congrArg (fun g => (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).structureMap2 i ≫ g)
            hCompEq).trans
        (MarkedBlowupSequence.stageStructureMap_eq (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) i).symm)
  have hBoundaryProp2 : (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).boundary i
      = (BlowupSequenceData.ofBlowupSequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).boundaryList2
          (auxiliaryAfterBoundary T h.valid hinv A hft).boundary i :=
    (MarkedBlowupSequenceData.ofMarkedSequence_boundaryList_eq (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) i
      (le_of_lt hi)).symm
  have hSeqData2 : (BlowupSequenceData.ofBlowupSequence
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).boundaryList2
        (auxiliaryAfterBoundary T h.valid hinv A hft).boundary i
      = (BlowupSequenceData.ofBlowupSequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).boundaryList2
          (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
            (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)
            :: List.drop (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
              ((fullBoundaryResolution T h.valid hinv A).boundary
                (fullBoundaryResolution T h.valid hinv A).length)) i :=
    congrArg (fun E => (BlowupSequenceData.ofBlowupSequence
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).boundaryList2 E i) hBoundaryEq
  have hSeqData : (BlowupSequenceData.ofBlowupSequence
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).boundaryList2
        (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)
          :: List.drop (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
            ((fullBoundaryResolution T h.valid hinv A).boundary
              (fullBoundaryResolution T h.valid hinv A).length)) i
      = (BlowupSequenceData.ofBlowupSequence
          (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).strictTransformAt i
          (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
            (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid))
        :: (BlowupSequenceData.ofBlowupSequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).boundaryList2
            (List.drop (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
              ((fullBoundaryResolution T h.valid hinv A).boundary
                (fullBoundaryResolution T h.valid hinv A).length)) i :=
    BlowupSequenceData.boundary_transform_cons _ _ _ i
  have hSeqData3 : (BlowupSequenceData.ofBlowupSequence
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).boundaryList2
        (List.drop (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
          ((fullBoundaryResolution T h.valid hinv A).boundary
            (fullBoundaryResolution T h.valid hinv A).length)) i
      = List.map ((BlowupSequenceData.ofBlowupSequence
            (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).strictTransformAt i)
          (List.drop (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
            ((fullBoundaryResolution T h.valid hinv A).boundary
              (fullBoundaryResolution T h.valid hinv A).length))
        ++ (BlowupSequenceData.ofBlowupSequence
            (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).boundaryList2 [] i :=
    BlowupSequenceData.boundary_list_eq_map_append_nil _ _ i
  have hBoundaryProp : (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).boundary i
      = (BlowupSequenceData.ofBlowupSequence
          (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).strictTransformAt i
          (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
            (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid))
        :: (List.map ((BlowupSequenceData.ofBlowupSequence
              (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).strictTransformAt i)
            (List.drop (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
              ((fullBoundaryResolution T h.valid hinv A).boundary
                (fullBoundaryResolution T h.valid hinv A).length))
          ++ (BlowupSequenceData.ofBlowupSequence
              (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).boundaryList2 [] i) :=
    (hBoundaryProp2.trans hSeqData2).trans (hSeqData.trans (congrArg (fun l =>
      (BlowupSequenceData.ofBlowupSequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).strictTransformAt i
        (CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)) :: l) hSeqData3))
  have hRb : (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
      (fullBoundaryResolution T h.valid hinv A) hft
      [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
        (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
      (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp).boundary i
      = List.map ((BlowupSequenceData.ofBlowupSequence
            (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).strictTransformAt i)
          ((fullBoundaryResolution T h.valid hinv A).boundary
            (fullBoundaryResolution T h.valid hinv A).length)
        ++ (BlowupSequenceData.ofBlowupSequence
            (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).boundaryList2 [] i :=
    (MarkedBlowupSequenceData.boundary_of_marked_sequence_eq
      (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
        (fullBoundaryResolution T h.valid hinv A) hft
        [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
          (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp) i (le_of_lt hi)).symm.trans
      (BlowupSequenceData.boundary_list_eq_map_append_nil
        (BlowupSequenceData.ofBlowupSequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2)
        ((fullBoundaryResolution T h.valid hinv A).boundary
          (fullBoundaryResolution T h.valid hinv A).length) i)
  have hStrictProp : MarkedBlowupSequence.boundarySupportExcept
      (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) 0 i
      ⊆ ((auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
          (fullBoundaryResolution T h.valid hinv A) hft
          [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
            (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
          (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp).stage5 i).boundarySupport2 := by
    intro x hx
    obtain ⟨idx, hidx, hxs⟩ :=
      (MarkedBlowupSequence.mem_boundary_support_except_iff
        (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) 0 i x).1 hx
    have hmem := get_mem_tail_of_ne_zero _ _ _ hBoundaryProp idx hidx
    have hGetEq : ((A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).boundary i).get idx
        ∈ (auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
            (fullBoundaryResolution T h.valid hinv A) hft
            [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
              (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
            (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
            (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp).boundary i := by
      rw [hRb]
      rcases List.mem_append.1 hmem with h1 | h2
      · obtain ⟨y, hy, hfy⟩ := List.mem_map.1 h1
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨y, List.mem_of_mem_drop hy, hfy⟩))
      · exact List.mem_append.2 (Or.inr h2)
    exact mem_boundary_support_of_mem _ i _ hGetEq x hxs
  have hSchemeProp : AuxiliaryCenterCondition ((A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).obj2 i)
      (MarkedBlowupSequence.stageStructureMap (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) i)
      ((A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).ideal i) 1
      ((auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
          (fullBoundaryResolution T h.valid hinv A) hft
          [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
            (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
          (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hProp).stage5 i).boundarySupport2
      ((A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).center i) := by
    refine aux_center_condition_mult_one_of_divisor (hopen (auxiliaryAfterBoundary T h.valid hinv A hft).base) _ _ _ _ (D i)
      (hDMemInv i (le_of_lt hi)) hSupportEq (hDOrder i hi) ?_
    by_cases hbc : b = true ∧ i = 0
    · left
      obtain ⟨hbt, htZero⟩ := hbc
      subst htZero
      exact (hDRel hbt).2.1
    · right
      obtain ⟨J, hJSpec5, hJLocal2, hJProp⟩ := hExistsJ i hi hbc
      refine ⟨J, hJSpec5, ?_, ?_⟩
      · intro x hxm
        exact hJLocal2 x (fun hc => hxm (hStrictProp hc))
      · exact center_condition_mono (Set.preimage_mono hStrictProp)
          (center_condition_congr_mult hMultOne hJProp)
  exact auxiliary_center_condition_congr hChartComp.symm hChartComp2.symm hce.symm hSchemeProp

theorem aux_center_condition_coeff_cover_mult_one (hCoverCenter : CoverCenterHypotheses.{u})
    (hopen : ∀ (k : Type u) [Field k], OpenImmersionCompatibility k)
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u}) (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T) (hMult : T.mult = 1) (t : ℕ)
    (ht : t <
      (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).length) :
    AuxiliaryCenterCondition
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
        (CoordinateCoverStage.indexedRecursiveResolutions A T)).toPrincipalization2.obj2 t)
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
          (CoordinateCoverStage.indexedRecursiveResolutions A T)).toPrincipalization2.structureMap2 t ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
        (CoordinateCoverStage.indexedRecursiveResolutions A T)).toPrincipalization2.ideal t) 1
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
        (CoordinateCoverStage.indexedRecursiveResolutions A T)).toPrincipalization2.boundarySupport t)
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
        (CoordinateCoverStage.indexedRecursiveResolutions A T)).toPrincipalization2.center t) :=
  coefficient_cover_aux_center_of_one hCoverCenter hinv P hmono A B hspec T h
    (auxiliary_stages_of_mult_one hCoverCenter hopen hinv P hmono A B hspec T h hMult) hMult t ht

end BoundarySeparation

end SchemeGeometry

end
