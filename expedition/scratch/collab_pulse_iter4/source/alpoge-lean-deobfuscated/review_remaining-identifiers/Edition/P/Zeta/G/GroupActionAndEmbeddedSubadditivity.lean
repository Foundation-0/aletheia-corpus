/- Reading edition
Shows that group elements and the canonical embedding preserve box addition, scaling,
distance, norm and first moment, then uses these facts to prove an approximate
subadditivity bound for selected relative Busemann values.
-/

module

public import P.Zeta.L.LocalIndependenceSetupData
public import P.Zeta.S.StablePointSubadditivityEstimates
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

namespace EmbeddingFacts

section Cone

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem norm_eq_dist_zero (x : X) : norm2 x = dist 0 x := by
  have e := dist_self_box (0 : X) x
  rw [zero_box] at e
  exact e.symm

theorem norm_from_zero_le_norm_add_dist3 (x y : X) : norm2 x ≤ norm2 y + dist x y := by
  rw [norm_eq_dist_zero, norm_eq_dist_zero]
  linarith [dist_triangle (0 : X) y x, dist_comm x y]

theorem norm_box_le_add (x y : X) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have e := dist_box_eq_of_compatible x y 0 0
  rw [zero_box, dist_comm (x ⊞₂ y), ← norm_eq_dist_zero, dist_comm x, dist_comm y, ← norm_eq_dist_zero,
    ← norm_eq_dist_zero] at e
  exact e

end Cone
section Basic4

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X] (S : BusemannSystem 𝔏 X)

theorem abs_relBusemann_sub_le_dist_mul {n m : X} (hn : n ∈ S.Z) (hm : m ∈ S.Z) {y y' : Filtration2 𝔏} (hy : HasZeroFirstMoment y)
    (hy' : HasZeroFirstMoment y') : |S.busemannDifference n y m - S.busemannDifference n y' m| ≤ dist y y' * dist m n := by
  have e := S.mixed_difference_bound m hm n hn y y' hy hy'
  have h1 : S.busemannDifference n y m - S.busemannDifference n y' m = (S.b y m - S.b y' m) - (S.b y n - S.b y' n) := by
    unfold BusemannSystem.busemannDifference; ring
  rw [h1]
  exact e

theorem abs_relBusemann_sub_point_le {n m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : Filtration2 𝔏} (hy : HasZeroFirstMoment y) :
    |S.busemannDifference n y m - S.busemannDifference n y m'| ≤ norm2 y * dist m m' := by
  have e := S.mixed_difference_bound m hm m' hm' y 0 hy Filtration2.first_moment_eq_zero2
  rw [S.b_zero m hm, S.b_zero m' hm'] at e
  have h1 : S.busemannDifference n y m - S.busemannDifference n y m' = (S.b y m - 0) - (S.b y m' - 0) := by
    unfold BusemannSystem.busemannDifference; ring
  rw [h1, norm_eq_dist_zero, dist_comm 0 y]
  exact e

theorem relBusemann_split_bound_of_close {Λ : X} (hΛ : Λ ∈ S.baseSubmodule) {A : ℝ≥0} {ρ θ E : ℝ} (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ)
    {y z u w y' z' u' w' : Filtration2 𝔏} (hChainY2 : HasZeroFirstMoment y) (hZWeightBound : HasZeroFirstMoment z) (hRouteSlots : HasZeroFirstMoment u)
    (hWWeightBound : HasZeroFirstMoment w) (hYPrime2 : HasZeroFirstMoment y') (hRangeBound3 : HasZeroFirstMoment z') (hUPrimeWeightBound : HasZeroFirstMoment u') (hConjMap : HasZeroFirstMoment w')
    (hDegY4 : dist y y' ≤ θ) (hDistZLe2 : dist z z' ≤ θ) (du : dist u u' ≤ θ) (hDistWLe2 : dist w w' ≤ θ)
    (ny : norm2 y' ≤ ρ) (hNormUPrimeLe : norm2 u' ≤ ρ) (nz : norm2 z ≤ ρ) (hNormWLe : norm2 w ≤ ρ)
    (h' : S.busemannDifference Λ (y' ⊞₂ z') (S.R Λ (A • (u' ⊞₂ w'))) ≤
      S.busemannDifference Λ y' (S.R Λ (A • u')) + S.busemannDifference Λ z' (S.R Λ (A • (u' ⊞₂ w'))) + E) :
    S.busemannDifference Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.busemannDifference Λ y (S.R Λ (A • u)) + S.busemannDifference Λ z (S.R Λ (A • (u ⊞₂ w))) +
        (E + A * θ * (20 * ρ + 10 * θ)) := by
  have hLambdaMem : Λ ∈ S.Z := S.hIndexSubset hΛ
  have hCenteredAdd : ∀ {a b : Filtration2 𝔏}, HasZeroFirstMoment a → HasZeroFirstMoment b → HasZeroFirstMoment (a ⊞₂ b) := fun ha hb => by
    unfold HasZeroFirstMoment at *
    rw [Filtration2.degree_box, ha, hb, add_zero]
  have cs : ∀ {a : Filtration2 𝔏}, HasZeroFirstMoment a → HasZeroFirstMoment (A • a) := fun ha => BusemannSystem.isCentered_smul ha A
  have mem : ∀ {a : Filtration2 𝔏}, HasZeroFirstMoment a → S.R Λ a ∈ S.Z := fun ha => S.hRMemZ Λ hΛ _ ha
  have isBetweenAt_self : ∀ {a : Filtration2 𝔏}, HasZeroFirstMoment a → dist (S.R Λ (A • a)) Λ = A * norm2 a := fun ha => by
    rw [S.hDistREqNorm Λ hΛ _ (cs ha), MetricCone.normOf_smul]
  have hDistBound7 : ∀ {a b : Filtration2 𝔏}, HasZeroFirstMoment a → HasZeroFirstMoment b →
      dist (S.R Λ (A • a)) (S.R Λ (A • b)) ≤ A * dist a b := fun ha hb => by
    rw [← MetricCone.dist_smul_smul]
    exact S.hNonexpansiveRight Λ hΛ _ _ (cs ha) (cs hb)
  have hANonneg : (0 : ℝ) ≤ A := A.2
  have hNormY2 : norm2 y ≤ ρ + θ := by linarith [norm_from_zero_le_norm_add_dist3 y y']
  have hZPrimeNormLe : norm2 z' ≤ ρ + θ := by linarith [norm_from_zero_le_norm_add_dist3 z' z, dist_comm z z']
  have hNormBoxUW : norm2 (u ⊞₂ w) ≤ 2 * ρ + θ := by
    linarith [norm_box_le_add u w, norm_from_zero_le_norm_add_dist3 u u']
  have hNormBoxUWPrime : norm2 (u' ⊞₂ w') ≤ 2 * ρ + θ := by
    linarith [norm_box_le_add u' w', norm_from_zero_le_norm_add_dist3 w' w, dist_comm w w']
  have hNormBoxYZPrime : norm2 (y' ⊞₂ z') ≤ 2 * ρ + θ := by linarith [norm_box_le_add y' z']
  have hDistBoxYZ : dist (y ⊞₂ z) (y' ⊞₂ z') ≤ 2 * θ := by linarith [dist_box_eq_of_compatible y z y' z']
  have hDistBoxUW : dist (u ⊞₂ w) (u' ⊞₂ w') ≤ 2 * θ := by linarith [dist_box_eq_of_compatible u w u' w']
  have hSumAux := abs_relBusemann_sub_le_dist_mul S hLambdaMem (mem (cs (hCenteredAdd hRouteSlots hWWeightBound))) (hCenteredAdd hChainY2 hZWeightBound) (hCenteredAdd hYPrime2 hRangeBound3)
  rw [isBetweenAt_self (hCenteredAdd hRouteSlots hWWeightBound)] at hSumAux
  have hSumProductBound := hSumAux.trans (mul_le_mul hDistBoxYZ (mul_le_mul_of_nonneg_left hNormBoxUW hANonneg)
    (mul_nonneg hANonneg (normOf_nonneg _)) (by linarith))
  have hSumLambdaAux := abs_relBusemann_sub_point_le S (n := Λ) (mem (cs (hCenteredAdd hRouteSlots hWWeightBound))) (mem (cs (hCenteredAdd hUPrimeWeightBound hConjMap))) (hCenteredAdd hYPrime2 hRangeBound3)
  have hLambdaProductBound := hSumLambdaAux.trans (mul_le_mul hNormBoxYZPrime ((hDistBound7 (hCenteredAdd hRouteSlots hWWeightBound) (hCenteredAdd hUPrimeWeightBound hConjMap)).trans
    (mul_le_mul_of_nonneg_left hDistBoxUW hANonneg)) dist_nonneg (by linarith))
  have hFirstAux := abs_relBusemann_sub_le_dist_mul S hLambdaMem (mem (cs hUPrimeWeightBound)) hYPrime2 hChainY2
  rw [isBetweenAt_self hUPrimeWeightBound] at hFirstAux
  have hYDistBound := hFirstAux.trans (mul_le_mul ((dist_comm y' y).trans_le hDegY4) (mul_le_mul_of_nonneg_left hNormUPrimeLe hANonneg)
    (mul_nonneg hANonneg (normOf_nonneg _)) hθ)
  have hLambdaAux := abs_relBusemann_sub_point_le S (n := Λ) (mem (cs hUPrimeWeightBound)) (mem (cs hRouteSlots)) hChainY2
  have hYProdBound := hLambdaAux.trans (mul_le_mul hNormY2 ((hDistBound7 hUPrimeWeightBound hRouteSlots).trans
    (mul_le_mul_of_nonneg_left ((dist_comm u' u).trans_le du) hANonneg)) dist_nonneg (by linarith))
  have hSecondSumAux := abs_relBusemann_sub_le_dist_mul S hLambdaMem (mem (cs (hCenteredAdd hUPrimeWeightBound hConjMap))) hRangeBound3 hZWeightBound
  rw [isBetweenAt_self (hCenteredAdd hUPrimeWeightBound hConjMap)] at hSecondSumAux
  have hZDistBound := hSecondSumAux.trans (mul_le_mul ((dist_comm z' z).trans_le hDistZLe2) (mul_le_mul_of_nonneg_left hNormBoxUWPrime hANonneg)
    (mul_nonneg hANonneg (normOf_nonneg _)) hθ)
  have eg := abs_relBusemann_sub_point_le S (n := Λ) (mem (cs (hCenteredAdd hUPrimeWeightBound hConjMap))) (mem (cs (hCenteredAdd hRouteSlots hWWeightBound))) hZWeightBound
  have hZProdBound := eg.trans (mul_le_mul nz ((hDistBound7 (hCenteredAdd hUPrimeWeightBound hConjMap) (hCenteredAdd hRouteSlots hWWeightBound)).trans
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).trans_le hDistBoxUW) hANonneg)) dist_nonneg hρ)
  have hfin : 2 * θ * (A * (2 * ρ + θ)) + (2 * ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) +
      (ρ + θ) * (A * θ) + θ * (A * (2 * ρ + θ)) + ρ * (A * (2 * θ)) ≤
      A * θ * (20 * ρ + 10 * θ) := by
    nlinarith [mul_nonneg (mul_nonneg hANonneg hθ) hρ, mul_nonneg (mul_nonneg hANonneg hθ) hθ]
  linarith [(abs_sub_le_iff.1 hSumProductBound).1, (abs_sub_le_iff.1 hLambdaProductBound).1, (abs_sub_le_iff.1 hYDistBound).1,
    (abs_sub_le_iff.1 hYProdBound).1, (abs_sub_le_iff.1 hZDistBound).1, (abs_sub_le_iff.1 hZProdBound).1]

end Basic4
section Ext

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L}

theorem group_smul_boxAdd (g : finiteRenamingGroup CoordSlot) (x y : h.W.M.F) : g • (x ⊞₂ y) = g • x ⊞₂ g • y := by
  simp only [EquivariantModel.smul_eq_actOn]
  exact h.W.actOn_add g x y

theorem group_smul_nnreal_smul_comm (g : finiteRenamingGroup CoordSlot) (t : ℝ≥0) (x : h.W.M.F) : g • (t • x) = t • (g • x) := by
  simp only [EquivariantModel.smul_eq_actOn]
  exact h.W.actOn_smul g t x

theorem firstMoment_group_smul2 (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) : (g • x).mean2 = x.mean2 := by
  simp only [EquivariantModel.smul_eq_actOn]
  exact h.W.degree_actOn g x

theorem dist_group_smul (g : finiteRenamingGroup CoordSlot) (x y : h.W.M.F) : dist (g • x) (g • y) = dist x y :=
  (h.W.isometry_actOn g).dist_eq x y

theorem group_smul_zero (g : finiteRenamingGroup CoordSlot) : g • (0 : h.W.M.F) = 0 := by
  rw [EquivariantModel.smul_eq_actOn]
  exact h.W.actOn_zero g

theorem norm_from_zero_rename_smul3 (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) : norm2 (g • x) = norm2 x := by
  rw [norm_eq_dist_zero, norm_eq_dist_zero]
  conv_lhs => rw [← group_smul_zero g]
  exact dist_group_smul g 0 x

theorem isBoundedBy_group_smul (g : finiteRenamingGroup CoordSlot) {y : h.W.M.F} {R : ℝ} (hy : IsBoundedBy y R) : IsBoundedBy (g • y) R :=
  ⟨by rw [EquivariantModel.smul_eq_actOn, h.W.actOn_step, hy.1]; simp,
    fun a ha => by rw [EquivariantModel.smul_eq_actOn, h.W.actOn_step, hy.2 a ha]; simp⟩

theorem supportedOn_nnreal_smul {K : Finset CoordSlot} {x : h.W.M.F} (hx : SupportedOn K x) (c : ℝ≥0) :
    SupportedOn K (c • x) := by
  intro g I' hg hd
  have e := hx g I' hg hd
  rw [EquivariantModel.smul_eq_actOn] at e ⊢
  rw [EquivariantModel.actOn_smul, e]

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

theorem embed_boxAdd (x y : h.W.M.F) : (permutingSymmetry h).φ (x ⊞₂ y) = (permutingSymmetry h).φ x ⊞₂ (permutingSymmetry h).φ y :=
  FiniteRankModel.isoTransfer_add (chosenEndomorphism (ext_generatedDense h)) (fun A => copyEndo_preservesDim (ext_generatedDense h) Unit A) x y

theorem embed_nnreal_smul (t : ℝ≥0) (x : h.W.M.F) : (permutingSymmetry h).φ (t • x) = t • (permutingSymmetry h).φ x :=
  FiniteRankModel.isoTransfer_smul (chosenEndomorphism (ext_generatedDense h)) (fun A => copyEndo_preservesDim (ext_generatedDense h) Unit A) t x

theorem dist_embed (x y : h.W.M.F) : dist ((permutingSymmetry h).φ x) ((permutingSymmetry h).φ y) = dist x y :=
  (FiniteRankModel.isometry_isoTransfer (chosenEndomorphism (ext_generatedDense h)) (fun A => copyEndo_preservesDim (ext_generatedDense h) Unit A)).dist_eq x y

theorem map_preserves_basepoint : (permutingSymmetry h).φ 0 = 0 :=
  FiniteRankModel.isoTransfer_zero (chosenEndomorphism (ext_generatedDense h)) (fun A => copyEndo_preservesDim (ext_generatedDense h) Unit A)

theorem firstMoment_embed (x : h.W.M.F) : ((permutingSymmetry h).φ x).mean2 = x.mean2 := by
  have e := FiniteRankModel.isoTransfer_preserves_total (chosenEndomorphism (ext_generatedDense h)) (fun A => copyEndo_preservesDim (ext_generatedDense h) Unit A) x
  unfold Filtration2.mean2
  exact congrArg (fun μ => ∫ a, a ∂μ) e

theorem norm_embed2 (x : h.W.M.F) : norm2 ((permutingSymmetry h).φ x) = norm2 x := by
  rw [norm_eq_dist_zero, norm_eq_dist_zero]
  conv_lhs => rw [← map_preserves_basepoint (h := h)]
  exact dist_embed 0 x

end Ext
section Block

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L}

def renamingDimensionAction (h : LocalExpansionData L) : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) h.W.M := ⟨h.W.act, h.W.hActDim⟩

theorem relBusemann_invariant_of_fixed {Λ : (h.matrixBlock p).T.toMeasuredLattice.X} (σ : finiteRenamingGroup CoordSlot) (hσ : (h.localAction p).actOnChains σ Λ = Λ)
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

theorem selected_b_eq_relBusemann (s : SumProductState h p) (Y X : h.W.M.F) :
    s.toReductionData7.b Y (s.toReductionData7.nu2 X) = (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference s.point2 ((permutingSymmetry h.toExt).φ Y)
      ((IntegralModelData.rayGeometry (h.matrixBlock p)).R s.point2 ((permutingSymmetry h.toExt).φ X)) := by
  have hNuValueZero : s.toReductionData7.volume3 (s.toReductionData7.nu2 X) = 0 := by
    show s.toReductionData7.stageFactor.volume3 (s.toReductionData7.stageFactor.lubMap X.center2) = 0
    have hm : mass2 (h.W.M.Sub Unit) = 1 := h.W.mass
    rw [IndexSet.height_map2, Filtration2.degree_truncation hm]
  rw [s.selectedShiftedBase_b_eq Y hNuValueZero, s.translateWitt_shifted_nu X]
  rfl

end Block
end EmbeddingFacts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace LocalApproximationData

theorem sub2 (U : LocalApproximationData h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
      5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
      (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ centeredPairOrbitNeighborhood h.toExt ℓ o → ∀ z w : h.W.M.F, Small2 h.toExt ρ z →
      Small2 h.toExt ρ w → IsSeparatedSupport h.toExt {y, u} {z, w} →
        U.s.toReductionData7.b (y ⊞₂ z) (U.s.toReductionData7.nu2 (A • (u ⊞₂ w))) ≤
          U.s.toReductionData7.b y (U.s.toReductionData7.nu2 (A • u)) + U.s.toReductionData7.b z (U.s.toReductionData7.nu2 (A • (u ⊞₂ w))) + A * γ := by
  intro y u hYuSpec z w hz hw hap
  obtain ⟨hy0, hu0, i, g, hyg, hUg⟩ := hYuSpec
  obtain ⟨k, I, J, hIndexJ, -, hA, hB⟩ := exists_disjoint_uniform_copy h.toExt hap g⁻¹ U.I₀
  obtain ⟨hKy, -⟩ := hA y (by simp)
  obtain ⟨hku, -⟩ := hA u (by simp)
  have hKzSupported : SupportedOn J (k • z) := hB z (by simp)
  have hKwSupported : SupportedOn J (k • w) := hB w (by simp)
  have hRhoNonneg : 0 ≤ ρ := (normOf_nonneg z).trans hz.2
  have hThetaNonneg : 0 ≤ U.θ := U.hThetaPos2.le
  have hBSmulNuInvariant : ∀ Y X : h.W.M.F,
      U.s.toReductionData7.b (k • Y) (U.s.toReductionData7.nu2 (k • X)) = U.s.toReductionData7.b Y (U.s.toReductionData7.nu2 X) := fun Y X => by
    rw [ZetaTheory.ImportedHeightTransferSite.nu_action, ZetaTheory.ImportedHeightTransferSite.pairing_action_invariant]
  rw [← hBSmulNuInvariant (y ⊞₂ z), ← hBSmulNuInvariant y, ← hBSmulNuInvariant z]
  simp only [EmbeddingFacts.group_smul_boxAdd, EmbeddingFacts.group_smul_nnreal_smul_comm]
  rw [EmbeddingFacts.selected_b_eq_relBusemann, EmbeddingFacts.selected_b_eq_relBusemann, EmbeddingFacts.selected_b_eq_relBusemann]
  simp only [EmbeddingFacts.embed_boxAdd, EmbeddingFacts.embed_nnreal_smul]
  have hKzFirstMomentZero : (k • z).mean2 = 0 := by rw [EmbeddingFacts.firstMoment_group_smul2]; exact hz.1
  have hw1 : (k • w).mean2 = 0 := by rw [EmbeddingFacts.firstMoment_group_smul2]; exact hw.1
  obtain ⟨z₂, hZTruncCentered, hZTruncRep, hZTruncSteps, hZTruncDist⟩ := exists_truncate_rep_stepsIn h.toExt hKzFirstMomentZero hKzSupported U.hThetaPos2
  obtain ⟨w₂, hWTruncCentered, hWTruncRep, hWTruncSteps, hWTruncDist⟩ := exists_truncate_rep_stepsIn h.toExt hw1 hKwSupported U.hThetaPos2
  obtain ⟨J₀, hJ₀⟩ := EmbeddingFacts.exists_embedInterval_eq U.s.elems (fun z hz => (U.s.eventually_low_gap_top z hz).imp fun _ hI => hI.2)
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
      rw [EmbeddingFacts.firstMoment_group_smul2, EmbeddingFacts.firstMoment_embed]
      exact hxc
    have hSigmaPhiAtLevel : IsBoundedBy (σ • (permutingSymmetry h.toExt).φ x) a := by
      refine EmbeddingFacts.isBoundedBy_group_smul σ ?_
      rw [hSupportSpec x hxJ]
      exact EmbeddingFacts.isBoundedBy_group_smul supportWitness ha
    have hSigmaPhiNormLe : norm2 (σ • (permutingSymmetry h.toExt).φ x) ≤ ρ + U.θ := by
      rw [EmbeddingFacts.norm_from_zero_rename_smul3, EmbeddingFacts.norm_embed2]
      exact hxn
    refine ⟨hSigmaPhiCentered, ⟨a, hSigmaPhiAtLevel⟩, hSigmaPhiNormLe, fun c hc => ⟨BusemannSystem.isCentered_smul hSigmaPhiCentered c, ⟨c * a, hSigmaPhiAtLevel.smul c⟩, ?_, weights,
      hIdentity, EmbeddingFacts.supportedOn_nnreal_smul (hSigmaMulLower x hxJ) c⟩⟩
    rw [MetricCone.normOf_smul]
    exact (mul_le_mul_of_nonneg_left hSigmaPhiNormLe c.2).trans hc
  have hZTruncNorm : norm2 z₂ ≤ ρ + U.θ := by
    linarith [EmbeddingFacts.norm_from_zero_le_norm_add_dist3 z₂ (k • z), EmbeddingFacts.norm_from_zero_rename_smul3 k z, hz.2, dist_comm z₂ (k • z)]
  have hWTruncNorm : norm2 w₂ ≤ ρ + U.θ := by
    linarith [EmbeddingFacts.norm_from_zero_le_norm_add_dist3 w₂ (k • w), EmbeddingFacts.norm_from_zero_rename_smul3 k w, hw.2, dist_comm w₂ (k • w)]
  obtain ⟨hZLow, hZLevel, hZGap, hZTop⟩ := eventually_low_gap_top z₂ hZTruncSteps hZTruncCentered hZTruncRep hZTruncNorm
  obtain ⟨hWLow, -, hWGap, hWTop⟩ := eventually_low_gap_top w₂ hWTruncSteps hWTruncCentered hWTruncRep hWTruncNorm
  have hPhiScaledFormCentered : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ (U.pointPairs i).1) := (U.covers3.1 _ (U.mem i).1).1
  have hFormImage : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ (U.pointPairs i).2) := by
    have e := (U.covers3.1 _ (U.mem i).2.1).1
    unfold HasZeroFirstMoment at e ⊢
    rw [Filtration2.degree_smul] at e
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.one_le_A
    have hACastNeZero : (A : ℝ) ≠ 0 := by linarith
    exact (mul_eq_zero.1 e).resolve_left hACastNeZero
  have hst := BusemannSystem.BoundedTensorSublattice.sub2 (IntegralModelData.rayGeometry (h.matrixBlock p)) U.s.point_to_model_spec U.bounded_images_form_sublattice U.covers3 U.adm
    (ρ := ρ + U.θ) (U.mem i).2.2.1 hFormImage hZLow hZLevel hZGap hWLow hWGap (hWTop A U.radius_le) U.t_pos
    (hZTop U.t U.scaled_radius_le) U.power_bound U.kappa_nonneg2
  have hSigmaFixesPhiScaledForm : σ • (permutingSymmetry h.toExt).φ (U.pointPairs i).1 = (permutingSymmetry h.toExt).φ (U.pointPairs i).1 :=
    hSigmaAux _ (U.supported3 i).1
  have hFixPhiSnd : σ • (permutingSymmetry h.toExt).φ (U.pointPairs i).2 = (permutingSymmetry h.toExt).φ (U.pointPairs i).2 :=
    hSigmaAux _ (U.supported3 i).2
  have e1 : (permutingSymmetry h.toExt).φ (U.pointPairs i).1 ⊞₂ σ • (permutingSymmetry h.toExt).φ z₂ =
      σ • ((permutingSymmetry h.toExt).φ (U.pointPairs i).1 ⊞₂ (permutingSymmetry h.toExt).φ z₂) := by
    rw [EmbeddingFacts.group_smul_boxAdd, hSigmaFixesPhiScaledForm]
  have e2 : A • ((permutingSymmetry h.toExt).φ (U.pointPairs i).2 ⊞₂ σ • (permutingSymmetry h.toExt).φ w₂) =
      σ • (A • ((permutingSymmetry h.toExt).φ (U.pointPairs i).2 ⊞₂ (permutingSymmetry h.toExt).φ w₂)) := by
    rw [EmbeddingFacts.group_smul_nnreal_smul_comm, EmbeddingFacts.group_smul_boxAdd, hFixPhiSnd]
  rw [e1, e2, EmbeddingFacts.relBusemann_invariant_of_fixed σ hSigma, EmbeddingFacts.relBusemann_invariant_of_fixed σ hSigma] at hst
  have hPhiSmulCentered : ∀ x : h.W.M.F, x.mean2 = 0 → HasZeroFirstMoment ((permutingSymmetry h.toExt).φ (k • x)) := fun x hx => by
    show ((permutingSymmetry h.toExt).φ (k • x)).mean2 = 0
    rw [EmbeddingFacts.firstMoment_embed, EmbeddingFacts.firstMoment_group_smul2]
    exact hx
  have hPhiPreserves : ∀ x : h.W.M.F, HasZeroFirstMoment x → HasZeroFirstMoment ((permutingSymmetry h.toExt).φ x) := fun x hx => by
    show ((permutingSymmetry h.toExt).φ x).mean2 = 0
    rw [EmbeddingFacts.firstMoment_embed]
    exact hx
  have hDistPhiYFst : dist ((permutingSymmetry h.toExt).φ (k • y)) ((permutingSymmetry h.toExt).φ (U.pointPairs i).1) ≤ U.θ := by
    rw [EmbeddingFacts.dist_embed, hKy]
    have e : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← EmbeddingFacts.dist_group_smul g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • y) (ℓ i).1 (U.pointPairs i).1, (U.controlled_approx_of_same_point i).1, dist_comm (ℓ i).1 (U.pointPairs i).1]
  have hDistPhiUSnd : dist ((permutingSymmetry h.toExt).φ (k • u)) ((permutingSymmetry h.toExt).φ (U.pointPairs i).2) ≤ U.θ := by
    rw [EmbeddingFacts.dist_embed, hku]
    have e : dist (g⁻¹ • u) (ℓ i).2 = dist u (g • (ℓ i).2) := by
      rw [← EmbeddingFacts.dist_group_smul g, smul_inv_smul]
    linarith [dist_triangle (g⁻¹ • u) (ℓ i).2 (U.pointPairs i).2, (U.controlled_approx_of_same_point i).2, dist_comm (ℓ i).2 (U.pointPairs i).2]
  have hDistPhiZ : dist ((permutingSymmetry h.toExt).φ (k • z)) ((permutingSymmetry h.toExt).φ z₂) ≤ U.θ := by
    rw [EmbeddingFacts.dist_embed]; exact hZTruncDist
  have hDistPhiW : dist ((permutingSymmetry h.toExt).φ (k • w)) ((permutingSymmetry h.toExt).φ w₂) ≤ U.θ := by
    rw [EmbeddingFacts.dist_embed]; exact hWTruncDist
  have hNormPhiFstLeRho : norm2 ((permutingSymmetry h.toExt).φ (U.pointPairs i).1) ≤ ρ := by
    rw [EmbeddingFacts.norm_embed2]; exact (U.norm_le i).1
  have hNormPhiSndLeRho : norm2 ((permutingSymmetry h.toExt).φ (U.pointPairs i).2) ≤ ρ := by
    rw [EmbeddingFacts.norm_embed2]; exact (U.norm_le i).2
  have hNormPhiZLeRho : norm2 ((permutingSymmetry h.toExt).φ (k • z)) ≤ ρ := by
    rw [EmbeddingFacts.norm_embed2, EmbeddingFacts.norm_from_zero_rename_smul3]; exact hz.2
  have hNormPhiWLeRho : norm2 ((permutingSymmetry h.toExt).φ (k • w)) ≤ ρ := by
    rw [EmbeddingFacts.norm_embed2, EmbeddingFacts.norm_from_zero_rename_smul3]; exact hw.2
  have ht := EmbeddingFacts.relBusemann_split_bound_of_close (IntegralModelData.rayGeometry (h.matrixBlock p)) U.s.point_to_model_spec hRhoNonneg hThetaNonneg (hPhiSmulCentered y hy0) (hPhiSmulCentered z hz.1)
    (hPhiSmulCentered u hu0) (hPhiSmulCentered w hw.1) hPhiScaledFormCentered (hPhiPreserves z₂ hZTruncCentered) hFormImage (hPhiPreserves w₂ hWTruncCentered) hDistPhiYFst hDistPhiZ hDistPhiUSnd hDistPhiW hNormPhiFstLeRho hNormPhiSndLeRho hNormPhiZLeRho hNormPhiWLeRho hst
  linarith [ht, hγ]

end LocalApproximationData
end ZetaTheory.ScalarExtensionEquiv
