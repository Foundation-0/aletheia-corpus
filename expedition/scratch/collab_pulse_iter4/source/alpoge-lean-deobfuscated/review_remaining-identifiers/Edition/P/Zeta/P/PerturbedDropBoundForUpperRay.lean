/- Reading edition
Gathers group action invariance facts, bounds the change in Busemann values under nearby
inputs to the upper ray, and assembles these into a drop estimate for selected models.
-/

module

public import P.Zeta.L.LocalIndependenceSetupData
public import P.Zeta.E.EquivarianceOfShiftedLatticeRays
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.ZeroEstimates.S.StageEquivarianceAndCenteredPairings
public import P.ZeroEstimates.F.FiltrationHeightAndDiscretization
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

namespace ExtFacts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_group_smul2 (h : Ext L) (g : finiteRenamingGroup CoordSlot) (a b : h.W.M.F) : dist (g • a) (g • b) = dist a b :=
  (h.W.isometry_actOn g).dist_eq a b

theorem norm_from_zero_rename_smul2 (h : Ext L) (g : finiteRenamingGroup CoordSlot) (a : h.W.M.F) : norm2 (g • a) = norm2 a := by
  show dist (g • a) 0 = dist a 0
  rw [← dist_group_smul2 h g a 0]
  congr 1
  exact (h.W.actOn_zero g).symm

theorem firstMoment_group_smul (h : Ext L) (g : finiteRenamingGroup CoordSlot) (a : h.W.M.F) : (g • a).mean2 = a.mean2 := by
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.degree_actOn]

theorem group_smul_nnreal_comm (h : Ext L) (g : finiteRenamingGroup CoordSlot) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) := by
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_smul, ← EquivariantModel.smul_eq_actOn]

theorem group_smul_scaled_boxAdd (h : Ext L) (g : finiteRenamingGroup CoordSlot) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  simp only [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_smul, EquivariantModel.actOn_add]

theorem supportedOn_nnreal_smul2 (h : Ext L) {I : Finset CoordSlot} {a : h.W.M.F} (ha : SupportedOn I a) (c : ℝ≥0) :
    SupportedOn I (c • a) := fun g I' hg hd => by
  rw [group_smul_nnreal_comm h g c a, ha g I' hg hd]

theorem supportedOn_add (h : Ext L) {I : Finset CoordSlot} {a b : h.W.M.F} (ha : SupportedOn I a) (hb : SupportedOn I b) :
    SupportedOn I (a ⊞₂ b) := fun g I' hg hd => by
  have e1 : g • a = a := ha g I' hg hd
  have e2 : g • b = b := hb g I' hg hd
  rw [EquivariantModel.smul_eq_actOn] at e1 e2 ⊢
  rw [EquivariantModel.actOn_add, e1, e2]

theorem exists_common_support_list (h : Ext L) : ∀ l : List h.W.M.F, (∀ x ∈ l, ∃ I : Finset CoordSlot, SupportedOn I x) →
    ∃ J₀ : Finset CoordSlot, ∀ x ∈ l, SupportedOn J₀ x
  | [], _ => ⟨∅, by simp⟩
  | a :: l, hl => by
    obtain ⟨Ia, ha⟩ := hl a (by simp)
    obtain ⟨J₀, hJ₀⟩ := exists_common_support_list h l fun x hx => hl x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono (by intro n hn; simp [hn])
    · exact (hJ₀ x hx).mono (by intro n hn; simp [hn])

theorem isCentered_zero (h : Ext L) : HasZeroFirstMoment (0 : h.W.M.F) := by
  show (0 : h.W.M.F).mean2 = 0
  rw [← MetricCone.zero_smul2 (0 : h.W.M.F), Filtration2.degree_smul]
  simp

theorem abs_upperRay_diff_perturb_le {h : LocalExpansionData L} {p : Place2 L} {n : (h.matrixBlock p).T.toMeasuredLattice.X} (hn : n ∈ boundedZeroVolumePoints (h.matrixBlock p))
    {Y Y₀ U₂ U₀ W₂ w : h.W.M.F} {A : ℝ≥0} {θ ρ : ℝ}
    (hY : HasZeroFirstMoment Y) (hBounded14 : HasZeroFirstMoment Y₀) (hU₂ : HasZeroFirstMoment U₂) (hU₀ : HasZeroFirstMoment U₀) (hW₂ : HasZeroFirstMoment W₂)
    (hw : HasZeroFirstMoment w) (hDistY6 : dist Y Y₀ ≤ θ) (hdU : dist U₂ U₀ ≤ θ) (hDistW : dist (A • W₂) (A • w) ≤ θ)
    (hNormW2 : norm2 W₂ ≤ ρ) (hPhiNormLe : norm2 Y₀ ≤ ρ) (hθ : 0 ≤ θ) (hA : 1 ≤ (A : ℝ)) :
    |(h.matrixBlock p).stageFactor.b Y (upperRay (h.matrixBlock p) n (A • (U₂ ⊞₂ W₂))) -
        (h.matrixBlock p).stageFactor.b Y (upperRay (h.matrixBlock p) n (A • U₂))| ≤
      |(h.matrixBlock p).stageFactor.b Y₀ (upperRay (h.matrixBlock p) n (A • (U₀ ⊞₂ w))) -
        (h.matrixBlock p).stageFactor.b Y₀ (upperRay (h.matrixBlock p) n (A • U₀))| + 4 * A * θ * ρ := by
  have hρ : 0 ≤ ρ := (MetricCone.normOf_nonneg _).trans hPhiNormLe
  have cs : ∀ a : h.W.M.F, HasZeroFirstMoment a → HasZeroFirstMoment (A • a) := fun a ha => by
    have e : a.mean2 = 0 := ha
    show (A • a).mean2 = 0
    rw [Filtration2.degree_smul, e, mul_zero]
  have hClosedBox : ∀ a b : h.W.M.F, HasZeroFirstMoment a → HasZeroFirstMoment b → HasZeroFirstMoment (a ⊞₂ b) := fun a b ha hb => by
    have e : a.mean2 = 0 := ha
    have e' : b.mean2 = 0 := hb
    show (a ⊞₂ b).mean2 = 0
    rw [Filtration2.degree_box, e, e', add_zero]
  have hm : ∀ z : h.W.M.F, HasZeroFirstMoment z → upperRay (h.matrixBlock p) n z ∈ zeroVolumePoints (h.matrixBlock p) :=
    fun z hz => (IntegralModelData.rayGeometry (h.matrixBlock p)).hRMemZ n hn z hz
  have hCostUW := cs _ (hClosedBox _ _ hU₂ hW₂)
  have hCostU2 := cs _ hU₂
  have k1' := cs _ (hClosedBox _ _ hU₀ hw)
  have hCostU0 := cs _ hU₀
  have hDistUW := busemann_sub_sub_abs_le (hm _ hCostUW) (hm _ hCostU2) hY hBounded14
  have E2 := busemann_sub_sub_abs_le (hm _ hCostUW) (hm _ k1') hBounded14 (isCentered_zero h.toExt)
  have hDistU2 := busemann_sub_sub_abs_le (hm _ hCostU2) (hm _ hCostU0) hBounded14 (isCentered_zero h.toExt)
  have hBoundUW := busemann_zero (hm _ hCostUW)
  have hNextStep := busemann_zero (hm _ k1')
  have hBoundU2 := busemann_zero (hm _ hCostU2)
  have hBoundU0 := busemann_zero (hm _ hCostU0)
  have hDistUWU2 : dist (upperRay (h.matrixBlock p) n (A • (U₂ ⊞₂ W₂))) (upperRay (h.matrixBlock p) n (A • U₂)) ≤ A * ρ := by
    refine (upperRay_dist_le hn hCostUW hCostU2).trans ?_
    rw [MetricCone.dist_smul_smul, dist_comm, MetricCone.dist_self_box]
    exact mul_le_mul_of_nonneg_left hNormW2 (NNReal.coe_nonneg A)
  have hDistUWU0W : dist (upperRay (h.matrixBlock p) n (A • (U₂ ⊞₂ W₂))) (upperRay (h.matrixBlock p) n (A • (U₀ ⊞₂ w))) ≤
      A * θ + θ := by
    refine (upperRay_dist_le hn hCostUW k1').trans ?_
    rw [MetricCone.smul_box, MetricCone.smul_box]
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [MetricCone.dist_smul_smul]
    have := mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
    linarith
  have hDistU2U0 : dist (upperRay (h.matrixBlock p) n (A • U₂)) (upperRay (h.matrixBlock p) n (A • U₀)) ≤ A * θ := by
    refine (upperRay_dist_le hn hCostU2 hCostU0).trans ?_
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hdU (NNReal.coe_nonneg A)
  have hYZeroDist : dist Y₀ 0 ≤ ρ := hPhiNormLe
  have hMulTheta := mul_le_mul hDistY6 hDistUWU2 dist_nonneg hθ
  have hMulRho1 := mul_le_mul hYZeroDist hDistUWU0W dist_nonneg hρ
  have hMulRho2 := mul_le_mul hYZeroDist hDistU2U0 dist_nonneg hρ
  have hThetaRhoLe : θ * ρ ≤ A * (θ * ρ) := le_mul_of_one_le_left (mul_nonneg hθ hρ) hA
  have L1 := le_abs_self ((h.matrixBlock p).stageFactor.b Y₀ (upperRay (h.matrixBlock p) n (A • (U₀ ⊞₂ w))) -
    (h.matrixBlock p).stageFactor.b Y₀ (upperRay (h.matrixBlock p) n (A • U₀)))
  have L2 := neg_abs_le ((h.matrixBlock p).stageFactor.b Y₀ (upperRay (h.matrixBlock p) n (A • (U₀ ⊞₂ w))) -
    (h.matrixBlock p).stageFactor.b Y₀ (upperRay (h.matrixBlock p) n (A • U₀)))
  rw [abs_le] at hDistUW E2 hDistU2 ⊢
  constructor <;>
    linarith [hDistUW.1, hDistUW.2, E2.1, E2.2, hDistU2.1, hDistU2.2, hMulTheta, hMulRho1, hMulRho2, hThetaRhoLe, hBoundUW, hNextStep, hBoundU2, hBoundU0, L1, L2]

end ExtFacts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace LocalApproximationData

theorem abs_sub_le_of_box_perturbation (U : LocalApproximationData h p ℓ A ρ o) {γ : ℝ}
    (hγ : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ centeredPairOrbitNeighborhood h.toExt ℓ o → ∀ z w : h.W.M.F, Small2 h.toExt ρ z →
      Small2 h.toExt ρ w → IsSeparatedSupport h.toExt {y, u} {z, w} →
        |U.s.toReductionData7.b y (U.s.toReductionData7.nu2 (A • (u ⊞₂ w))) - U.s.toReductionData7.b y (U.s.toReductionData7.nu2 (A • u))| ≤ A * γ := by
  intro y u hyuMem z w _ hw hap
  simp only [centeredPairOrbitNeighborhood, Set.mem_setOf_eq] at hyuMem
  obtain ⟨hy0, hu0, i, g, hdy, hdu⟩ := hyuMem
  obtain ⟨hw0, hwSpec⟩ := hw
  obtain ⟨k, I, J, hIJSpec, -, hA, hB⟩ := exists_disjoint_uniform_copy h.toExt hap g⁻¹ U.I₀
  obtain ⟨hky, hyI⟩ := hA y (Set.mem_insert _ _)
  obtain ⟨hku, huI⟩ := hA u (Set.mem_insert_of_mem _ (Set.mem_singleton u))
  have hJkw : SupportedOn J (k • w) := hB w (Set.mem_insert_of_mem _ (Set.mem_singleton w))
  obtain ⟨J₀, hJ₀⟩ := ExtFacts.exists_common_support_list h.toExt U.s.elems fun x hx =>
    let ⟨I', _, hI'⟩ := U.s.eventually_low_gap_top x hx; ⟨I', hI'⟩
  obtain ⟨σ, hSigma, hSigmaSpec, weights, hIdentity, -, hSigmaMulLower⟩ := exists_fixing_shift_to_fresh_support U.s J₀ hJ₀ hIJSpec.symm
  obtain ⟨g₀, hg₀⟩ := (permutingSymmetry h.toExt).spec (I ∪ J ∪ U.I₀)
  have hK1 : I ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have hK2 : J ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have hI0Subset : U.I₀ ⊆ I ∪ J ∪ U.I₀ := by intro n hn; simp [hn]
  have hPhiKY : (permutingSymmetry h.toExt).φ (k • y) = g₀ • k • y := hg₀ _ (hyI.mono hK1)
  have hPhiKU : (permutingSymmetry h.toExt).φ (k • u) = g₀ • k • u := hg₀ _ (huI.mono hK1)
  have hPhiKW : (permutingSymmetry h.toExt).φ (k • w) = g₀ • k • w := hg₀ _ (hJkw.mono hK2)
  have c1 : (permutingSymmetry h.toExt).φ (U.pointPairs i).1 = g₀ • (U.pointPairs i).1 := hg₀ _ ((U.supported3 i).1.mono hI0Subset)
  have c2 : (permutingSymmetry h.toExt).φ (U.pointPairs i).2 = g₀ • (U.pointPairs i).2 := hg₀ _ ((U.supported3 i).2.mono hI0Subset)
  have hPhiSmulBox : (permutingSymmetry h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((permutingSymmetry h.toExt).φ (k • u) ⊞₂ (permutingSymmetry h.toExt).φ (k • w)) := by
    rw [hg₀ _ (ExtFacts.supportedOn_nnreal_smul2 h.toExt
      (ExtFacts.supportedOn_add h.toExt (huI.mono hK1) (hJkw.mono hK2)) A), hPhiKU, hPhiKW,
      ExtFacts.group_smul_scaled_boxAdd h.toExt]
  have hPhiSmul : (permutingSymmetry h.toExt).φ (A • (k • u)) = A • (permutingSymmetry h.toExt).φ (k • u) := by
    rw [hg₀ _ (ExtFacts.supportedOn_nnreal_smul2 h.toExt (huI.mono hK1) A), hPhiKU, ExtFacts.group_smul_nnreal_comm h.toExt]
  have hSigmaFix : σ • (permutingSymmetry h.toExt).φ (U.pointPairs i).1 = (permutingSymmetry h.toExt).φ (U.pointPairs i).1 := hSigmaSpec _ (U.supported3 i).1
  have fU : σ • (permutingSymmetry h.toExt).φ (U.pointPairs i).2 = (permutingSymmetry h.toExt).φ (U.pointPairs i).2 := hSigmaSpec _ (U.supported3 i).2
  have eg : ∀ a b : h.W.M.F, dist (g⁻¹ • a) b = dist a (g • b) := fun a b => by
    rw [← ExtFacts.dist_group_smul2 h.toExt g (g⁻¹ • a) b, smul_inv_smul]
  have hDistY : dist (σ • (permutingSymmetry h.toExt).φ (k • y)) ((permutingSymmetry h.toExt).φ (U.pointPairs i).1) ≤ U.θ := by
    rw [← hSigmaFix, ExtFacts.dist_group_smul2 h.toExt, hPhiKY, c1, ExtFacts.dist_group_smul2 h.toExt, hky]
    have t1 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.pointPairs i).1
    have hDistLe29 : dist (g⁻¹ • y) (ℓ i).1 ≤ o := by rw [eg]; exact hdy
    linarith [(U.controlled_approx_of_same_point i).1, dist_comm (U.pointPairs i).1 (ℓ i).1]
  have hDistU : dist (σ • (permutingSymmetry h.toExt).φ (k • u)) ((permutingSymmetry h.toExt).φ (U.pointPairs i).2) ≤ U.θ := by
    rw [← fU, ExtFacts.dist_group_smul2 h.toExt, hPhiKU, c2, ExtFacts.dist_group_smul2 h.toExt, hku]
    have t1 := dist_triangle (g⁻¹ • u) (ℓ i).2 (U.pointPairs i).2
    have hDistLe29 : dist (g⁻¹ • u) (ℓ i).2 ≤ o := by rw [eg]; exact hdu
    linarith [(U.controlled_approx_of_same_point i).2, dist_comm (U.pointPairs i).2 (ℓ i).2]
  have hBoundY : HasZeroFirstMoment (σ • (permutingSymmetry h.toExt).φ (k • y)) := by
    show (σ • (permutingSymmetry h.toExt).φ (k • y)).mean2 = 0
    rw [hPhiKY, ExtFacts.firstMoment_group_smul h.toExt, ExtFacts.firstMoment_group_smul h.toExt, ExtFacts.firstMoment_group_smul h.toExt]
    exact hy0
  have mU : HasZeroFirstMoment (σ • (permutingSymmetry h.toExt).φ (k • u)) := by
    show (σ • (permutingSymmetry h.toExt).φ (k • u)).mean2 = 0
    rw [hPhiKU, ExtFacts.firstMoment_group_smul h.toExt, ExtFacts.firstMoment_group_smul h.toExt, ExtFacts.firstMoment_group_smul h.toExt]
    exact hu0
  have hBoundW : HasZeroFirstMoment (σ • (permutingSymmetry h.toExt).φ (k • w)) := by
    show (σ • (permutingSymmetry h.toExt).φ (k • w)).mean2 = 0
    rw [hPhiKW, ExtFacts.firstMoment_group_smul h.toExt, ExtFacts.firstMoment_group_smul h.toExt, ExtFacts.firstMoment_group_smul h.toExt]
    exact hw0
  have hNormW2 : norm2 (σ • (permutingSymmetry h.toExt).φ (k • w)) = norm2 w := by
    rw [hPhiKW, ExtFacts.norm_from_zero_rename_smul2 h.toExt, ExtFacts.norm_from_zero_rename_smul2 h.toExt, ExtFacts.norm_from_zero_rename_smul2 h.toExt]
  have hPhiNormLe : norm2 ((permutingSymmetry h.toExt).φ (U.pointPairs i).1) ≤ ρ := by
    rw [c1, ExtFacts.norm_from_zero_rename_smul2 h.toExt]; exact (U.norm_le i).1
  have hρ : 0 ≤ ρ := (MetricCone.normOf_nonneg _).trans (U.norm_le i).1
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast U.one_le_A
  have hANe : A ≠ 0 := fun h0 => by
    have := U.one_le_A
    rw [h0] at this
    exact absurd this (by norm_num)
  have hANeReal : (A : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hA1).ne'
  obtain ⟨hScaledSpec, -⟩ := U.covers3
  have hBounded14 : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ (U.pointPairs i).1) := (hScaledSpec _ (U.mem i).1).1
  have hU₀ : HasZeroFirstMoment ((permutingSymmetry h.toExt).φ (U.pointPairs i).2) := by
    have e1 : (A • (permutingSymmetry h.toExt).φ (U.pointPairs i).2).mean2 = 0 := (hScaledSpec _ (U.mem i).2.1).1
    rw [Filtration2.degree_smul] at e1
    exact (mul_eq_zero.1 e1).resolve_left hANeReal
  have hCoordZero : (A • σ • (permutingSymmetry h.toExt).φ (k • w)).mean2 = 0 := by
    have e : (σ • (permutingSymmetry h.toExt).φ (k • w)).mean2 = 0 := hBoundW
    rw [Filtration2.degree_smul, e, mul_zero]
  obtain ⟨extend, hExtendSpec, hzb, hzJ, hExtendClose⟩ :=
    exists_truncate_rep_stepsIn h.toExt hCoordZero (ExtFacts.supportedOn_nnreal_smul2 h.toExt (hSigmaMulLower _ hJkw) A) U.hThetaPos2
  have hSmulCancel : A • (A⁻¹ • extend) = extend := by rw [smul_smul, mul_inv_cancel₀ hANe, one_smul]
  have hwc : HasZeroFirstMoment (A⁻¹ • extend) := by
    have e : extend.mean2 = 0 := hExtendSpec
    show (A⁻¹ • extend).mean2 = 0
    rw [Filtration2.degree_smul, e, mul_zero]
  have hSmulMem : A • (A⁻¹ • extend) ∈ admissibleLocalDirections h.toExt U.r' := by
    rw [hSmulCancel]
    simp only [admissibleLocalDirections, Set.mem_setOf_eq]
    refine ⟨hExtendSpec, hzb, ?_, weights, hIdentity, hzJ⟩
    have t1 : norm2 extend ≤ dist extend (A • σ • (permutingSymmetry h.toExt).φ (k • w)) +
        norm2 (A • σ • (permutingSymmetry h.toExt).φ (k • w)) := dist_triangle extend (A • σ • (permutingSymmetry h.toExt).φ (k • w)) 0
    rw [MetricCone.normOf_smul, hNormW2, dist_comm] at t1
    have t2 := mul_le_mul_of_nonneg_left hwSpec (NNReal.coe_nonneg A)
    have hDistLe29 := U.radius_le
    have hThetaLeA : U.θ ≤ A * U.θ := le_mul_of_one_le_left U.hThetaPos2.le hA1
    linarith
  have hst := BusemannSystem.BoundedTensorSublattice.abs_sub_le_of_box_perturbation (IntegralModelData.rayGeometry (h.matrixBlock p)) U.s.point_to_model_spec U.bounded_images_form_sublattice U.covers3 U.adm
    (U.mem i).2.2.1 hU₀ hwc hSmulMem U.kappa_nonneg2
  have hg : ∀ (Y : h.W.M.F) (m m' : (h.matrixBlock p).T.toMeasuredLattice.X),
      (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference U.s.point2 Y m - (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference U.s.point2 Y m' =
        (h.matrixBlock p).stageFactor.b Y m - (h.matrixBlock p).stageFactor.b Y m' := fun Y m m' => by
    show (h.matrixBlock p).stageFactor.b Y m - (h.matrixBlock p).stageFactor.b Y U.s.point2 -
      ((h.matrixBlock p).stageFactor.b Y m' - (h.matrixBlock p).stageFactor.b Y U.s.point2) = _
    ring
  have hst' : |(h.matrixBlock p).stageFactor.b ((permutingSymmetry h.toExt).φ (U.pointPairs i).1)
        (upperRay (h.matrixBlock p) U.s.point2 (A • ((permutingSymmetry h.toExt).φ (U.pointPairs i).2 ⊞₂ A⁻¹ • extend))) -
      (h.matrixBlock p).stageFactor.b ((permutingSymmetry h.toExt).φ (U.pointPairs i).1)
        (upperRay (h.matrixBlock p) U.s.point2 (A • (permutingSymmetry h.toExt).φ (U.pointPairs i).2))| ≤ U.r * √(2 * (U.e + U.κ)) + U.ε := by
    rw [← hg]; exact hst
  have hDistW : dist (A • σ • (permutingSymmetry h.toExt).φ (k • w)) (A • (A⁻¹ • extend)) ≤ U.θ := by rw [hSmulCancel]; exact hExtendClose
  have hSigmaPhiNormLe : norm2 (σ • (permutingSymmetry h.toExt).φ (k • w)) ≤ ρ := by rw [hNormW2]; exact hwSpec
  have hEstimate := ExtFacts.abs_upperRay_diff_perturb_le U.s.point_to_model_spec hBoundY hBounded14 mU hU₀ hBoundW hwc hDistY hDistU hDistW hSigmaPhiNormLe hPhiNormLe U.hThetaPos2.le hA1
  have hEquivariant : ∀ Z : h.W.M.F, (h.localAction p).actOnChains σ (upperRay (h.matrixBlock p) U.s.point2 Z) = upperRay (h.matrixBlock p) U.s.point2 (σ • Z) := by
    intro Z
    rw [actOnChains_upperRay (h.matrixBlock p) (h.localAction p) (⟨h.W.act, h.W.hActDim⟩ : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) h.W.M)
      (by intro g' κ _ S; exact h.action_frobenius_lift_comm p g' S) σ U.s.point2 Z, hSigma]
    rfl
  have hb : ∀ (Y : h.W.M.F) (m : (h.matrixBlock p).T.toMeasuredLattice.X),
      (h.matrixBlock p).stageFactor.b Y m = (h.matrixBlock p).stageFactor.b (σ • Y) ((h.localAction p).actOnChains σ m) :=
    fun Y m => (Pairing4.pairing_action_invariant h p σ Y m).symm
  have e1 : (h.matrixBlock p).stageFactor.b ((permutingSymmetry h.toExt).φ (k • y))
      (upperRay (h.matrixBlock p) U.s.point2 (A • ((permutingSymmetry h.toExt).φ (k • u) ⊞₂ (permutingSymmetry h.toExt).φ (k • w)))) =
      (h.matrixBlock p).stageFactor.b (σ • (permutingSymmetry h.toExt).φ (k • y)) (upperRay (h.matrixBlock p) U.s.point2
        (A • (σ • (permutingSymmetry h.toExt).φ (k • u) ⊞₂ σ • (permutingSymmetry h.toExt).φ (k • w)))) := by
    rw [hb, hEquivariant, ExtFacts.group_smul_scaled_boxAdd h.toExt]
  have e2 : (h.matrixBlock p).stageFactor.b ((permutingSymmetry h.toExt).φ (k • y))
      (upperRay (h.matrixBlock p) U.s.point2 (A • (permutingSymmetry h.toExt).φ (k • u))) =
      (h.matrixBlock p).stageFactor.b (σ • (permutingSymmetry h.toExt).φ (k • y)) (upperRay (h.matrixBlock p) U.s.point2
        (A • σ • (permutingSymmetry h.toExt).φ (k • u))) := by
    rw [hb, hEquivariant, ExtFacts.group_smul_nnreal_comm h.toExt]
  have hBInvariant : ∀ x : h.W.M.F, U.s.toReductionData7.b y (U.s.toReductionData7.nu2 x) = U.s.toReductionData7.b (k • y) (U.s.toReductionData7.nu2 (k • x)) :=
    fun x => by rw [ZetaTheory.ImportedHeightTransferSite.nu_action U.s.toReductionData7 k x, ZetaTheory.ImportedHeightTransferSite.pairing_action_invariant U.s.toReductionData7 k y]
  have hvol : ∀ x : h.W.M.F, U.s.toReductionData7.volume3 (U.s.toReductionData7.nu2 x) = 0 := fun x => by
    show U.s.toReductionData7.stageFactor.volume3 (U.s.toReductionData7.stageFactor.lubMap x.center2) = 0
    rw [AuxiliaryTheory.IndexSet.height_map2]
    exact Filtration2.degree_truncation (Discretization.mass_eq_one h.toExt) x
  rw [hBInvariant, hBInvariant, ExtFacts.group_smul_scaled_boxAdd h.toExt, ExtFacts.group_smul_nnreal_comm h.toExt,
    U.s.selectedShiftedBase_b_eq (k • y) (hvol _), U.s.selectedShiftedBase_b_eq (k • y) (hvol _), U.s.translateWitt_shifted_nu, U.s.translateWitt_shifted_nu, hPhiSmulBox, hPhiSmul,
    hg, e1, e2]
  have key : 0 ≤ (A : ℝ) * U.θ * (6 * ρ + 5 * U.θ) :=
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg A) U.hThetaPos2.le) (by linarith [U.hThetaPos2])
  linarith [hEstimate, hst', hγ, key]

end LocalApproximationData

end ZetaTheory.ScalarExtensionEquiv
