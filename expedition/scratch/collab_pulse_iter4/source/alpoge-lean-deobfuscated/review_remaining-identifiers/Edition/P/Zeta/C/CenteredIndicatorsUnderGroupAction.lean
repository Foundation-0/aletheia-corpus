/- Reading edition
Shows that group actions commute with centering and step indicators, that centered
indicators keep their support and have norm at most one half, and that the selected
retraction ignores centering.
-/

module

public import P.Zeta.L.LocalIndependenceSetupData
public import P.Zeta.S.StablePointSubadditivityEstimates
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.PrimeCoordinates.E.EquivariantFiltrationMorphisms
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

namespace ActionFacts

section Cone

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem norm_from_zero_eq_dist_zero (x : X) : norm2 x = dist 0 x := by
  have e := dist_self_box (0 : X) x
  rw [zero_box] at e
  exact e.symm

theorem norm_from_zero_le_norm_add_dist2 (x y : X) : norm2 x ≤ norm2 y + dist x y := by
  rw [norm_from_zero_eq_dist_zero, norm_from_zero_eq_dist_zero]
  linarith [dist_triangle (0 : X) y x, dist_comm x y]

theorem norm_box_le_add (x y : X) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have e := dist_box_eq_of_compatible x y 0 0
  rw [zero_box, dist_comm (x ⊞₂ y), ← norm_from_zero_eq_dist_zero, dist_comm x, dist_comm y, ← norm_from_zero_eq_dist_zero,
    ← norm_from_zero_eq_dist_zero] at e
  exact e

end Cone

section Auxiliary32

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X] (S : BusemannSystem 𝔏 X)

theorem abs_sub_pairing_le_dist_mul_dist2 {n m : X} (hn : n ∈ S.Z) (hm : m ∈ S.Z) {y y' : Filtration2 𝔏} (hy : HasZeroFirstMoment y)
    (hy' : HasZeroFirstMoment y') : |S.busemannDifference n y m - S.busemannDifference n y' m| ≤ dist y y' * dist m n := by
  have e := S.mixed_difference_bound m hm n hn y y' hy hy'
  have h1 : S.busemannDifference n y m - S.busemannDifference n y' m = (S.b y m - S.b y' m) - (S.b y n - S.b y' n) := by
    unfold BusemannSystem.busemannDifference; ring
  rw [h1]
  exact e

theorem abs_sub_pairing_le_norm_mul_dist {n m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : Filtration2 𝔏} (hy : HasZeroFirstMoment y) :
    |S.busemannDifference n y m - S.busemannDifference n y m'| ≤ norm2 y * dist m m' := by
  have e := S.mixed_difference_bound m hm m' hm' y 0 hy Filtration2.first_moment_eq_zero2
  rw [S.b_zero m hm, S.b_zero m' hm'] at e
  have h1 : S.busemannDifference n y m - S.busemannDifference n y m' = (S.b y m - 0) - (S.b y m' - 0) := by
    unfold BusemannSystem.busemannDifference; ring
  rw [h1, norm_from_zero_eq_dist_zero, dist_comm 0 y]
  exact e

end Auxiliary32

section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem rename_smul_box2 (g : finiteRenamingGroup CoordSlot) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [EquivariantModel.smul_eq_actOn]
  exact h.W.actOn_add g x y

theorem first_moment_rename_smul (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) : (g • x).mean2 = x.mean2 := by
  simp only [EquivariantModel.smul_eq_actOn]
  exact h.W.degree_actOn g x

theorem dist_rename_smul (g : finiteRenamingGroup CoordSlot) (x y : h.W.M.F) : dist (g • x) (g • y) = dist x y :=
  (h.W.isometry_actOn g).dist_eq x y

theorem rename_smul_zero (g : finiteRenamingGroup CoordSlot) : g • (0 : h.W.M.F) = 0 := by
  rw [EquivariantModel.smul_eq_actOn]
  exact h.W.actOn_zero g

theorem norm_from_zero_smul_renaming3 (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) : norm2 (g • x) = norm2 x := by
  rw [norm_from_zero_eq_dist_zero, norm_from_zero_eq_dist_zero]
  conv_lhs => rw [← rename_smul_zero g]
  exact dist_rename_smul g 0 x

theorem is_bounded_by_rename_smul (g : finiteRenamingGroup CoordSlot) {y : h.W.M.F} {R : ℝ} (hy : IsBoundedBy y R) : IsBoundedBy (g • y) R :=
  ⟨by rw [EquivariantModel.smul_eq_actOn, h.W.actOn_step, hy.1]; simp,
    fun a ha => by rw [EquivariantModel.smul_eq_actOn, h.W.actOn_step, hy.2 a ha]; simp⟩

theorem supported_on_nnreal_smul {K : Finset CoordSlot} {x : h.W.M.F} (hx : SupportedOn K x) (c : ℝ≥0) :
    SupportedOn K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [EquivariantModel.smul_eq_actOn] at e ⊢
  rw [EquivariantModel.actOn_smul, e]

theorem group_smul_centered (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) : g • x.center2 = (g • x).center2 := by
  simp only [EquivariantModel.smul_eq_actOn]
  unfold Filtration2.center2
  rw [h.W.actOn_shift, h.W.degree_actOn]

theorem group_smul_indicator (g : finiteRenamingGroup CoordSlot) (S : h.W.M.Sub Unit) :
    g • Filtration2.indicator2 S = Filtration2.indicator2 ((h.W.act.hom g).app Unit S) := by
  rw [EquivariantModel.smul_eq_actOn]
  exact mapFiltration_indicator (h.W.act.hom g) (h.W.hActDim g Unit) S

theorem group_smul_centered_step_indicator (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) (a : ℝ) :
    g • (Filtration2.indicator2 (x.step a)).center2 = (Filtration2.indicator2 ((g • x).step a)).center2 := by
  rw [group_smul_centered, group_smul_indicator, EquivariantModel.smul_eq_actOn _ g x, h.W.actOn_step]

theorem supportedOn_centered_step_indicator {J : Finset CoordSlot} {x : h.W.M.F} (hx : SupportedOn J x) (a : ℝ) :
    SupportedOn J (Filtration2.indicator2 (x.step a)).center2 := by
  intro g I' hg hd
  rw [group_smul_centered_step_indicator, hx g I' hg hd]

theorem norm_centered_indicator_le_half (S : h.W.M.Sub Unit) : norm2 (Filtration2.indicator2 S).center2 ≤ 1 / 2 := by
  have hm : mass2 (h.W.M.Sub Unit) = 1 := h.W.mass
  have e1 := Filtration2.normOf_truncation_sq hm (Filtration2.indicator2 S)
  have e2 : norm2 (Filtration2.indicator2 S) ^ 2 = (Filtration2.indicator2 S).mean2 := by rw [Filtration2.norm_indicator_sq, Filtration2.degree_indicator]
  have h0 := normOf_nonneg (Filtration2.indicator2 S).center2
  nlinarith [sq_nonneg ((Filtration2.indicator2 S).mean2 - 1 / 2)]

theorem exists_embedInterval_eq : ∀ l : List h.W.M.F, (∀ z ∈ l, ∃ I : Finset CoordSlot, SupportedOn I z) →
    ∃ J : Finset CoordSlot, ∀ z ∈ l, SupportedOn J z
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, hIndexJ⟩ := exists_embedInterval_eq l (fun z hz => hl z (by simp [hz]))
    refine ⟨I ∪ J, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hI.mono Finset.subset_union_left
    · exact (hIndexJ z hz).mono Finset.subset_union_right

theorem symmetry_map_box2 (x y : h.W.M.F) : (permutingSymmetry h).φ (x ⊞₂ y) = (permutingSymmetry h).φ x ⊞₂ (permutingSymmetry h).φ y :=
  FiniteRankModel.isoTransfer_add (chosenEndomorphism (ext_generatedDense h)) (fun A => copyEndo_preservesDim (ext_generatedDense h) Unit A) x y

theorem dist_symmetry_map2 (x y : h.W.M.F) : dist ((permutingSymmetry h).φ x) ((permutingSymmetry h).φ y) = dist x y :=
  (FiniteRankModel.isometry_isoTransfer (chosenEndomorphism (ext_generatedDense h)) (fun A => copyEndo_preservesDim (ext_generatedDense h) Unit A)).dist_eq x y

theorem map_preserves_basepoint : (permutingSymmetry h).φ 0 = 0 :=
  FiniteRankModel.isoTransfer_zero (chosenEndomorphism (ext_generatedDense h)) (fun A => copyEndo_preservesDim (ext_generatedDense h) Unit A)

theorem first_moment_symmetry_map2 (x : h.W.M.F) : ((permutingSymmetry h).φ x).mean2 = x.mean2 := by
  have e := FiniteRankModel.isoTransfer_preserves_total (chosenEndomorphism (ext_generatedDense h)) (fun A => copyEndo_preservesDim (ext_generatedDense h) Unit A) x
  unfold Filtration2.mean2
  exact congrArg (fun μ => ∫ a, a ∂μ) e

theorem norm_from_zero_symmetry_map2 (x : h.W.M.F) : norm2 ((permutingSymmetry h).φ x) = norm2 x := by
  rw [norm_from_zero_eq_dist_zero, norm_from_zero_eq_dist_zero]
  conv_lhs => rw [← map_preserves_basepoint (h := h)]
  exact dist_symmetry_map2 0 x

end Ext

section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L}

def renamingDimensionAction (h : LocalExpansionData L) : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) h.W.M := ⟨h.W.act, h.W.hActDim⟩

theorem pairing_smul_ray_smul_of_fixed {Λ : (h.matrixBlock p).T.toMeasuredLattice.X} (σ : finiteRenamingGroup CoordSlot) (hσ : (h.localAction p).actOnChains σ Λ = Λ)
    (Y X : h.W.M.F) :
    (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference Λ (σ • Y) ((IntegralModelData.rayGeometry (h.matrixBlock p)).R Λ (σ • X)) =
      (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference Λ Y ((IntegralModelData.rayGeometry (h.matrixBlock p)).R Λ X) := by
  have hR : (IntegralModelData.rayGeometry (h.matrixBlock p)).R Λ (σ • X) =
      (h.localAction p).actOnChains σ ((IntegralModelData.rayGeometry (h.matrixBlock p)).R Λ X) := by
    show upperRay (h.matrixBlock p) Λ (σ • X) = (h.localAction p).actOnChains σ (upperRay (h.matrixBlock p) Λ X)
    rw [actOnChains_upperRay (h.matrixBlock p) (h.localAction p) (renamingDimensionAction h) (h.action_frobenius_lift_comm p) σ Λ X, hσ]
    rfl
  have hb : ∀ n, (IntegralModelData.rayGeometry (h.matrixBlock p)).b (σ • Y) ((h.localAction p).actOnChains σ n) =
      (IntegralModelData.rayGeometry (h.matrixBlock p)).b Y n := fun n => LocalExpansionData.pairing_action_invariant h p σ Y n
  have hBSmulInvariant : (IntegralModelData.rayGeometry (h.matrixBlock p)).b (σ • Y) Λ = (IntegralModelData.rayGeometry (h.matrixBlock p)).b Y Λ := by
    have e := hb Λ
    rwa [hσ] at e
  unfold BusemannSystem.busemannDifference
  rw [hR, hb, hBSmulInvariant]

theorem b_nu_eq_pairing_symmetry_ray (s : SumProductState h p) (Y X : h.W.M.F) :
    s.toReductionData7.b Y (s.toReductionData7.nu2 X) = (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference s.point2 ((permutingSymmetry h.toExt).φ Y)
      ((IntegralModelData.rayGeometry (h.matrixBlock p)).R s.point2 ((permutingSymmetry h.toExt).φ X)) := by
  have hNuValueZero : s.toReductionData7.volume3 (s.toReductionData7.nu2 X) = 0 := by
    show s.toReductionData7.stageFactor.volume3 (s.toReductionData7.stageFactor.lubMap X.center2) = 0
    have hm : mass2 (h.W.M.Sub Unit) = 1 := h.W.mass
    rw [IndexSet.height_map2, Filtration2.degree_truncation hm]
  rw [s.selectedShiftedBase_b_eq Y hNuValueZero, s.translateWitt_shifted_nu X]
  rfl

theorem selected_nu_eq_centered (s : SumProductState h p) (X : h.W.M.F) : s.toReductionData7.nu2 X = s.toReductionData7.nu2 X.center2 := by
  have hm : mass2 (h.W.M.Sub Unit) = 1 := h.W.mass
  show s.toReductionData7.stageFactor.lubMap X.center2 = s.toReductionData7.stageFactor.lubMap X.center2.center2
  rw [Filtration2.truncation_idempotent hm]

end Block

end ActionFacts

namespace IndicatorFacts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem step_indicator_shift_le_add (U : LocalApproximationData h p ℓ A ρ o) (hρ : 1 ≤ ρ) {c : ℝ}
    (hc : (ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 9 * U.θ * (ρ + U.θ + 1) ≤ c) :
    ∀ y u : h.W.M.F, (y, u) ∈ centeredPairOrbitNeighborhood h.toExt ℓ o → ∀ z v : h.W.M.F, Small2 h.toExt ρ z →
      IsSeparatedSupport h.toExt {y} {z, v} → ∀ a : ℝ,
        U.s.toReductionData7.b (y ⊞₂ z) (U.s.toReductionData7.nu2 (Filtration2.indicator2 (v.step a))) ≤
          U.s.toReductionData7.b z (U.s.toReductionData7.nu2 (Filtration2.indicator2 (v.step a))) + c := by
  intro y u hy2 z v hz hap a
  obtain ⟨hy0, -, i, g, hyg, -⟩ := hy2
  obtain ⟨k, I, J, hIndexJ, -, hA, hB⟩ := exists_disjoint_uniform_copy h.toExt hap g⁻¹ U.I₀
  obtain ⟨hyAux, -⟩ := hA y (by simp)
  have hKzSupported : SupportedOn J (k • z) := hB z (by simp)
  have hkv : SupportedOn J (k • v) := hB v (by simp)
  have hm : mass2 (h.W.M.Sub Unit) = 1 := h.W.mass
  have hRhoNonneg : 0 ≤ ρ := by linarith
  have hThetaNonneg : 0 ≤ U.θ := U.hThetaPos2.le
  have hBSmulNuInvariant : ∀ Y X : h.W.M.F,
      U.s.toReductionData7.b (k • Y) (U.s.toReductionData7.nu2 (k • X)) = U.s.toReductionData7.b Y (U.s.toReductionData7.nu2 X) := fun Y X => by
    rw [ZetaTheory.ImportedHeightTransferSite.nu_action, ZetaTheory.ImportedHeightTransferSite.pairing_action_invariant]
  rw [ActionFacts.selected_nu_eq_centered U.s (Filtration2.indicator2 (v.step a)), ← hBSmulNuInvariant (y ⊞₂ z), ← hBSmulNuInvariant z,
    ActionFacts.rename_smul_box2, ActionFacts.group_smul_centered_step_indicator, ActionFacts.b_nu_eq_pairing_symmetry_ray,
    ActionFacts.b_nu_eq_pairing_symmetry_ray, ActionFacts.symmetry_map_box2]
  have hKzFirstMomentZero : (k • z).mean2 = 0 := by rw [ActionFacts.first_moment_rename_smul]; exact hz.1
  have hCenteredIndicatorSupported : SupportedOn J (Filtration2.indicator2 ((k • v).step a)).center2 := ActionFacts.supportedOn_centered_step_indicator hkv a
  have hCenteredIndicatorMomentZero : (Filtration2.indicator2 ((k • v).step a)).center2.mean2 = 0 := Filtration2.degree_truncation hm _
  have hCenteredIndicatorNormLeHalf : norm2 (Filtration2.indicator2 ((k • v).step a)).center2 ≤ 1 / 2 := ActionFacts.norm_centered_indicator_le_half _
  obtain ⟨z₂, hZTruncCentered, hZTruncRep, hZTruncSteps, hZTruncDist⟩ := exists_truncate_rep_stepsIn h.toExt hKzFirstMomentZero hKzSupported U.hThetaPos2
  obtain ⟨w₂, hwTruncCentered, hwTruncRep, hwTruncSteps, hwTruncDist⟩ := exists_truncate_rep_stepsIn h.toExt hCenteredIndicatorMomentZero hCenteredIndicatorSupported U.hThetaPos2
  obtain ⟨J₀, hJ₀⟩ := ActionFacts.exists_embedInterval_eq U.s.elems
    (fun z hz => (U.s.eventually_low_gap_top z hz).imp fun _ hI => hI.2)
  obtain ⟨σ, hSigma, hSigmaAux, weights, hIdentity, -, hSigmaMulLower⟩ := exists_fixing_shift_to_fresh_support U.s J₀ hJ₀ hIndexJ.symm
  obtain ⟨supportWitness, hSupportSpec⟩ := (permutingSymmetry h.toExt).spec J
  have eventually_low_gap_top : ∀ x : h.W.M.F, SupportedOn J x → HasZeroFirstMoment x → IsBoundedStep2 x → norm2 x ≤ ρ + U.θ →
      HasZeroFirstMoment (σ • (permutingSymmetry h.toExt).φ x) ∧ IsBoundedStep2 (σ • (permutingSymmetry h.toExt).φ x) ∧
        norm2 (σ • (permutingSymmetry h.toExt).φ x) ≤ ρ + U.θ ∧
        ∀ c : ℝ≥0, c * (ρ + U.θ) ≤ U.r' → c • (σ • (permutingSymmetry h.toExt).φ x) ∈ admissibleLocalDirections h.toExt U.r' := by
    intro x hxJ hxc hxb hxn
    obtain ⟨a, ha⟩ := hxb
    have hSigmaPhiCentered : HasZeroFirstMoment (σ • (permutingSymmetry h.toExt).φ x) := by
      show (σ • (permutingSymmetry h.toExt).φ x).mean2 = 0
      rw [ActionFacts.first_moment_rename_smul, ActionFacts.first_moment_symmetry_map2]
      exact hxc
    have hSigmaPhiAtLevel : IsBoundedBy (σ • (permutingSymmetry h.toExt).φ x) a := by
      refine ActionFacts.is_bounded_by_rename_smul σ ?_
      rw [hSupportSpec x hxJ]
      exact ActionFacts.is_bounded_by_rename_smul supportWitness ha
    have hSigmaPhiNormLe : norm2 (σ • (permutingSymmetry h.toExt).φ x) ≤ ρ + U.θ := by
      rw [ActionFacts.norm_from_zero_smul_renaming3, ActionFacts.norm_from_zero_symmetry_map2]
      exact hxn
    refine ⟨hSigmaPhiCentered, ⟨a, hSigmaPhiAtLevel⟩, hSigmaPhiNormLe, fun c hc => ⟨BusemannSystem.isCentered_smul hSigmaPhiCentered c, ⟨c * a, hSigmaPhiAtLevel.smul c⟩, ?_, weights,
      hIdentity, ActionFacts.supported_on_nnreal_smul (hSigmaMulLower x hxJ) c⟩⟩
    rw [MetricCone.normOf_smul]
    exact (mul_le_mul_of_nonneg_left hSigmaPhiNormLe c.2).trans hc
  have hZTruncNormBound : norm2 z₂ ≤ ρ + U.θ := by
    linarith [ActionFacts.norm_from_zero_le_norm_add_dist2 z₂ (k • z), ActionFacts.norm_from_zero_smul_renaming3 k z, hz.2,
      dist_comm z₂ (k • z)]
  have hWTruncNormBound : norm2 w₂ ≤ ρ + U.θ := by
    linarith [ActionFacts.norm_from_zero_le_norm_add_dist2 w₂ (Filtration2.indicator2 ((k • v).step a)).center2,
      dist_comm w₂ (Filtration2.indicator2 ((k • v).step a)).center2]
  obtain ⟨hZLow, hZLevel, hZGap, hZTop⟩ := eventually_low_gap_top z₂ hZTruncSteps hZTruncCentered hZTruncRep hZTruncNormBound
  obtain ⟨hWLow, -, hWGap, hWTop⟩ := eventually_low_gap_top w₂ hwTruncSteps hwTruncCentered hwTruncRep hWTruncNormBound
  have hOneMulRadiusLe : ((1 : ℝ≥0) : ℝ) * (ρ + U.θ) ≤ U.r' := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast U.one_le_A
    rw [NNReal.coe_one, one_mul]
    nlinarith [U.radius_le]
  have hp : ((permutingSymmetry h.toExt).φ (U.pointPairs i).1, (1 : ℝ≥0) • (0 : h.W.M.F)) ∈ U.pairConsistencyIndicator := by
    rw [one_smul]; exact (U.mem i).2.2.2
  have hst := BusemannSystem.BoundedTensorSublattice.sub2 (IntegralModelData.rayGeometry (h.matrixBlock p)) U.s.point_to_model_spec U.bounded_images_form_sublattice U.covers3 U.adm
    (ρ := ρ + U.θ) hp Filtration2.first_moment_eq_zero2 hZLow hZLevel hZGap hWLow hWGap (hWTop 1 hOneMulRadiusLe) U.t_pos
    (hZTop U.t U.scaled_radius_le) U.power_bound U.kappa_nonneg2
  have hRZeroEq : (IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 ((1 : ℝ≥0) • (0 : h.W.M.F)) = U.s.point2 := by
    rw [one_smul]; exact (IntegralModelData.rayGeometry (h.matrixBlock p)).mapZero2 _ U.s.point_to_model_spec
  have hg0 : (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference U.s.point2 ((permutingSymmetry h.toExt).φ (U.pointPairs i).1) U.s.point2 = 0 := by
    unfold BusemannSystem.busemannDifference; ring
  rw [hRZeroEq, hg0, one_smul, zero_box, NNReal.coe_one, one_mul] at hst
  have hSigmaFixesPhiScaledForm : σ • (permutingSymmetry h.toExt).φ (U.pointPairs i).1 = (permutingSymmetry h.toExt).φ (U.pointPairs i).1 :=
    hSigmaAux _ (U.supported3 i).1
  have e1 : (permutingSymmetry h.toExt).φ (U.pointPairs i).1 ⊞₂ σ • (permutingSymmetry h.toExt).φ z₂ =
      σ • ((permutingSymmetry h.toExt).φ (U.pointPairs i).1 ⊞₂ (permutingSymmetry h.toExt).φ z₂) := by
    rw [ActionFacts.rename_smul_box2, hSigmaFixesPhiScaledForm]
  rw [e1, ActionFacts.pairing_smul_ray_smul_of_fixed σ hSigma, ActionFacts.pairing_smul_ray_smul_of_fixed σ hSigma] at hst

  have hPointMemZ : U.s.point2 ∈ (IntegralModelData.rayGeometry (h.matrixBlock p)).Z := (IntegralModelData.rayGeometry (h.matrixBlock p)).hIndexSubset U.s.point_to_model_spec
  have hAddCentered : ∀ {x x' : h.W.M.F}, HasZeroFirstMoment x → HasZeroFirstMoment x' → HasZeroFirstMoment (x ⊞₂ x') := fun hx hx' => by
    unfold HasZeroFirstMoment at *
    rw [Filtration2.degree_box, hx, hx', add_zero]
  have hPhiOfMomentZero : ∀ {x : h.W.M.F}, x.mean2 = 0 → HasZeroFirstMoment ((permutingSymmetry h.toExt).φ x) := fun hx => by
    show ((permutingSymmetry h.toExt).φ _).mean2 = 0
    rw [ActionFacts.first_moment_symmetry_map2]; exact hx
  have hPhiScaledFormCentered : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ (U.pointPairs i).1) := (U.covers3.1 _ (U.mem i).1).1
  have hPhiYCentered : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ (k • y)) := hPhiOfMomentZero (by rw [ActionFacts.first_moment_rename_smul]; exact hy0)
  have hPhiZCentered : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ (k • z)) := hPhiOfMomentZero hKzFirstMomentZero
  have hPhiZTruncCentered : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ z₂) := hPhiOfMomentZero hZTruncCentered
  have hPhiStepCentered : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ (Filtration2.indicator2 ((k • v).step a)).center2) := hPhiOfMomentZero hCenteredIndicatorMomentZero
  have hPhiWTruncCentered : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ w₂) := hPhiOfMomentZero hwTruncCentered
  have hM := (IntegralModelData.rayGeometry (h.matrixBlock p)).hRMemZ _ U.s.point_to_model_spec _ hPhiStepCentered
  have hM₂ := (IntegralModelData.rayGeometry (h.matrixBlock p)).hRMemZ _ U.s.point_to_model_spec _ hPhiWTruncCentered
  have hRDistBound2 : dist ((IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2
      ((permutingSymmetry h.toExt).φ (Filtration2.indicator2 ((k • v).step a)).center2)) U.s.point2 ≤ 1 / 2 := by
    rw [(IntegralModelData.rayGeometry (h.matrixBlock p)).hDistREqNorm _ U.s.point_to_model_spec _ hPhiStepCentered, ActionFacts.norm_from_zero_symmetry_map2]
    exact hCenteredIndicatorNormLeHalf
  have hDistPhiWTrunc : dist ((IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 ((permutingSymmetry h.toExt).φ w₂)) U.s.point2 ≤
      1 / 2 + U.θ := by
    rw [(IntegralModelData.rayGeometry (h.matrixBlock p)).hDistREqNorm _ U.s.point_to_model_spec _ hPhiWTruncCentered, ActionFacts.norm_from_zero_symmetry_map2]
    linarith [ActionFacts.norm_from_zero_le_norm_add_dist2 w₂ (Filtration2.indicator2 ((k • v).step a)).center2,
      dist_comm w₂ (Filtration2.indicator2 ((k • v).step a)).center2]
  have hRDistBound : dist ((IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2
      ((permutingSymmetry h.toExt).φ (Filtration2.indicator2 ((k • v).step a)).center2))
      ((IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 ((permutingSymmetry h.toExt).φ w₂)) ≤ U.θ :=
    ((IntegralModelData.rayGeometry (h.matrixBlock p)).hNonexpansiveRight _ U.s.point_to_model_spec _ _ hPhiStepCentered hPhiWTruncCentered).trans
      (by rw [ActionFacts.dist_symmetry_map2]; exact hwTruncDist)
  have hDistPhiYFst : dist ((permutingSymmetry h.toExt).φ (k • y)) ((permutingSymmetry h.toExt).φ (U.pointPairs i).1) ≤ U.θ := by
    rw [ActionFacts.dist_symmetry_map2, hyAux, ← ActionFacts.dist_rename_smul g, smul_inv_smul]
    have h1 : dist y (g • (ℓ i).1) ≤ o := hyg
    have h3 : dist (g • (ℓ i).1) (g • (U.pointPairs i).1) = dist (U.pointPairs i).1 (ℓ i).1 := by
      rw [ActionFacts.dist_rename_smul, dist_comm]
    linarith [dist_triangle y (g • (ℓ i).1) (g • (U.pointPairs i).1), (U.controlled_approx_of_same_point i).1]
  have hPhiZDistLeTheta : dist ((permutingSymmetry h.toExt).φ (k • z)) ((permutingSymmetry h.toExt).φ z₂) ≤ U.θ :=
    (ActionFacts.dist_symmetry_map2 _ _).trans_le hZTruncDist
  have hNormPhiFstLeRho : norm2 ((permutingSymmetry h.toExt).φ (U.pointPairs i).1) ≤ ρ := by
    rw [ActionFacts.norm_from_zero_symmetry_map2]; exact (U.norm_le i).1
  have hNormPhiZLeRho : norm2 ((permutingSymmetry h.toExt).φ (k • z)) ≤ ρ := by
    rw [ActionFacts.norm_from_zero_symmetry_map2, ActionFacts.norm_from_zero_smul_renaming3]; exact hz.2
  have hPhiZTruncNorm : norm2 ((permutingSymmetry h.toExt).φ z₂) ≤ ρ + U.θ := (ActionFacts.norm_from_zero_symmetry_map2 _).trans_le hZTruncNormBound
  have hRAux := (ActionFacts.abs_sub_pairing_le_dist_mul_dist2 (IntegralModelData.rayGeometry (h.matrixBlock p)) hPointMemZ hM (hAddCentered hPhiYCentered hPhiZCentered)
    (hAddCentered hPhiScaledFormCentered hPhiZTruncCentered)).trans (mul_le_mul ((dist_box_eq_of_compatible _ _ _ _).trans (add_le_add hDistPhiYFst hPhiZDistLeTheta)) hRDistBound2
      dist_nonneg (by linarith))
  have hPointAux := (ActionFacts.abs_sub_pairing_le_norm_mul_dist (IntegralModelData.rayGeometry (h.matrixBlock p)) (n := U.s.point2) hM hM₂
    (hAddCentered hPhiScaledFormCentered hPhiZTruncCentered)).trans (mul_le_mul ((ActionFacts.norm_box_le_add _ _).trans (add_le_add hNormPhiFstLeRho hPhiZTruncNorm))
      hRDistBound dist_nonneg (by linarith))
  have sc := (ActionFacts.abs_sub_pairing_le_dist_mul_dist2 (IntegralModelData.rayGeometry (h.matrixBlock p)) hPointMemZ hM₂ hPhiZTruncCentered hPhiZCentered).trans
    (mul_le_mul ((dist_comm _ _).le.trans hPhiZDistLeTheta) hDistPhiWTrunc dist_nonneg hThetaNonneg)
  have sd := (ActionFacts.abs_sub_pairing_le_norm_mul_dist (IntegralModelData.rayGeometry (h.matrixBlock p)) (n := U.s.point2) hM₂ hM
    hPhiZCentered).trans (mul_le_mul hNormPhiZLeRho ((dist_comm _ _).le.trans hRDistBound) dist_nonneg hRhoNonneg)
  have key : (U.θ + U.θ) * (1 / 2) + (ρ + (ρ + U.θ)) * U.θ + U.θ * (1 / 2 + U.θ) + ρ * U.θ ≤
      9 * U.θ * (ρ + U.θ + 1) := by
    nlinarith [mul_nonneg hThetaNonneg hRhoNonneg, mul_nonneg hThetaNonneg hThetaNonneg]
  linarith [(abs_le.1 hRAux).1, (abs_le.1 hRAux).2, (abs_le.1 hPointAux).1, (abs_le.1 hPointAux).2, (abs_le.1 sc).1,
    (abs_le.1 sc).2, (abs_le.1 sd).1, (abs_le.1 sd).2]

end IndicatorFacts
end ZetaTheory.ScalarExtensionEquiv
