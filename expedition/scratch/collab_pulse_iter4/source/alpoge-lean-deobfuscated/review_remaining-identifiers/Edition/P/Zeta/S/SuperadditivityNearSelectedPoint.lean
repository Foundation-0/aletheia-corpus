/- Reading edition
Collects invariance of the embedding and group action, then proves an approximate
superadditivity lower bound for selected Busemann values at points near the selected base
point.
-/

module

public import P.Zeta.L.LocalIndependenceSetupData
public import P.ZeroEstimates.S.StageEquivarianceAndCenteredPairings

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace LocalApproximationData

private theorem firstMoment_group_smul3 (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) : (g • x).mean2 = x.mean2 := by
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.degree_actOn]

private theorem group_smul_zero2 (g : finiteRenamingGroup CoordSlot) : g • (0 : h.W.M.F) = 0 := by
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_zero]

private theorem norm_from_zero_rename_smul (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) : norm2 (g • x) = norm2 x := by
  show dist (g • x) 0 = dist x 0
  conv_lhs => rw [← group_smul_zero2 (h := h) g]
  exact _root_.dist_smul g x 0

private theorem group_smul_boxAdd2 (g : finiteRenamingGroup CoordSlot) (x x' : h.W.M.F) : g • (x ⊞₂ x') = g • x ⊞₂ g • x' := by
  simp only [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_add]

private theorem embed_eq_mapFiltration (x : h.W.M.F) : (permutingSymmetry h.toExt).φ x =
    FiniteRankModel.mapFiltration (chosenEndomorphism (ext_generatedDense h.toExt)) (fun B => copyEndo_preservesDim (ext_generatedDense h.toExt) Unit B) x := rfl

private theorem first_moment_symmetry_map (x : h.W.M.F) : ((permutingSymmetry h.toExt).φ x).mean2 = x.mean2 := by
  rw [embed_eq_mapFiltration]
  exact PrimeCoordinates.firstMoment_mapFiltration _ _ x

private theorem dist_symmetry_map (x x' : h.W.M.F) :
    dist ((permutingSymmetry h.toExt).φ x) ((permutingSymmetry h.toExt).φ x') = dist x x' := by
  rw [embed_eq_mapFiltration, embed_eq_mapFiltration]
  exact (FiniteRankModel.isometry_isoTransfer _ _).dist_eq x x'

private theorem norm_from_zero_symmetry_map (x : h.W.M.F) : norm2 ((permutingSymmetry h.toExt).φ x) = norm2 x := by
  rw [embed_eq_mapFiltration]
  exact PrimeCoordinates.norm_mapFiltration _ _ x

private theorem symmetry_map_box (x x' : h.W.M.F) :
    (permutingSymmetry h.toExt).φ (x ⊞₂ x') = (permutingSymmetry h.toExt).φ x ⊞₂ (permutingSymmetry h.toExt).φ x' := by
  rw [embed_eq_mapFiltration, embed_eq_mapFiltration, embed_eq_mapFiltration]
  exact FiniteRankModel.isoTransfer_add _ _ x x'

private theorem embed_group_smul (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) :
    (permutingSymmetry h.toExt).φ (g • x) = copyIndex g • (permutingSymmetry h.toExt).φ x :=
  copyEmbed_group_smul (ext_generatedDense h.toExt) g x

private theorem relBusemann_group_invariant (g : finiteRenamingGroup CoordSlot) {Λ : (h.matrixBlock p).T.toMeasuredLattice.X} (hΛ : (h.localAction p).actOnChains g Λ = Λ)
    (x : h.W.M.F) (n : (h.matrixBlock p).T.toMeasuredLattice.X) :
    (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference Λ (g • x) ((h.localAction p).actOnChains g n) =
      (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference Λ x n := by
  have e1 := Pairing4.pairing_action_invariant h p g x n
  have e2 := Pairing4.pairing_action_invariant h p g x Λ
  rw [hΛ] at e2
  show (h.stageFactor p).b (g • x) ((h.localAction p).actOnChains g n) - (h.stageFactor p).b (g • x) Λ =
    (h.stageFactor p).b x n - (h.stageFactor p).b x Λ
  rw [EquivariantModel.smul_eq_actOn, e1, e2]

private theorem volume_actOn (g : finiteRenamingGroup CoordSlot) (n : (h.matrixBlock p).T.toMeasuredLattice.X) :
    (h.matrixBlock p).stageFactor.volume3 ((h.localAction p).actOnChains g n) = (h.matrixBlock p).stageFactor.volume3 n :=
  (h.localAction p).volume3 g n.pt.2

private theorem actOn_copyHom_fixes_point (s : SumProductState h p) (g : finiteRenamingGroup CoordSlot) : (h.localAction p).actOnChains (copyIndex g) s.point2 = s.point2 :=
  ImportedChain.ext (Subtype.ext (s.perm_apply_eq_of_fixes_torsion g))

private theorem translate_origin_eq_point (s : SumProductState h p) : translateWitt s.point_to_model_spec.2 ImportedChain.o = s.point2 :=
  ImportedChain.ext (Subtype.ext (rebaseIsometry_base_pt s.point_to_model_spec.2))

private theorem volume_translate_eq_zero_of_volume_eq_zero (s : SumProductState h p) {m : s.toReductionData7.X} (hm : s.toReductionData7.volume3 m = 0) :
    (h.matrixBlock p).stageFactor.volume3 (translateWitt s.point_to_model_spec.2 m) = 0 := by
  have h0 : (h.matrixBlock p).T.toMeasuredLattice.volume3 s.point2.pt.1 = 0 := s.point_to_model_spec.1
  have hm' : ((h.matrixBlock p).T.absorb_shift s.point2.pt.1 s.point_to_model_spec.2).toMeasuredLattice.volume3 m.pt.1 = 0 := hm
  rw [rebase_volume s.point_to_model_spec.2 m.pt.2, h0] at hm'
  have e : (h.matrixBlock p).T.toMeasuredLattice.volume3 (translateWitt s.point_to_model_spec.2 m).pt.1 = (h.matrixBlock p).T.toMeasuredLattice.volume3 m.pt.1 :=
    congrArg (h.matrixBlock p).T.toMeasuredLattice.volume3 (rebaseIsometry_apply_pt s.point_to_model_spec.2 m)
  exact e.trans (by simpa using hm')

private theorem abs_sub_pairing_le_dist_mul_dist {𝔏 X : Type*} [CompleteValuedLattice 𝔏] [MetricSpace X] (S : BusemannSystem 𝔏 X) {Λ M : X}
    (hΛ : Λ ∈ S.Z) (hM : M ∈ S.Z) {a a' : Filtration2 𝔏} (ha : HasZeroFirstMoment a) (ha' : HasZeroFirstMoment a') :
    |S.busemannDifference Λ a M - S.busemannDifference Λ a' M| ≤ dist a a' * dist M Λ := by
  have e := S.mixed_difference_bound M hM Λ hΛ a a' ha ha'
  unfold BusemannSystem.busemannDifference
  convert e using 2
  ring

private theorem exists_common_support2 (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset CoordSlot, SupportedOn I x) :
    ∃ J₀ : Finset CoordSlot, ∀ x ∈ l, SupportedOn J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, hJ2⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (hJ2 x hx).mono Finset.subset_union_right

theorem sup2 (U : LocalApproximationData h p ℓ A ρ o) {γ : ℝ}
    (hγ : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ centeredPairOrbitNeighborhood h.toExt ℓ o → ∀ z : h.W.M.F, Small2 h.toExt ρ z →
      IsSeparatedSupport h.toExt {y} {z} → ∀ m : U.s.toReductionData7.X, U.s.toReductionData7.volume3 m = 0 → dist m ImportedChain.o ≤ A * ρ →
        U.s.toReductionData7.b y m + U.s.toReductionData7.b z m - A * γ ≤ U.s.toReductionData7.b (y ⊞₂ z) m := by
  intro y u hyMem z hz hyz m hm hmo
  obtain ⟨hy0, -, i, g, hyg, -⟩ := hyMem
  set S := IntegralModelData.rayGeometry (h.matrixBlock p) with hS
  set φ := (permutingSymmetry h.toExt).φ with hφ
  obtain ⟨k, I, J, hIJ, -, hkA, hCancels⟩ := exists_disjoint_uniform_copy h.toExt hyz g⁻¹ U.I₀
  have hKSmulY : k • y = g⁻¹ • y := (hkA y rfl).1
  have hSupportedZ : SupportedOn J (k • z) := hCancels z rfl
  obtain ⟨J₀, hJ₀⟩ := exists_common_support2 U.s.elems
    (fun x hx => let ⟨I', _, hI'⟩ := U.s.eventually_low_gap_top x hx; ⟨I', hI'⟩)
  obtain ⟨σ, hSigma, hScaledAdmissible, weights, hWeightsSpec, -, hSigmaMulLower⟩ := exists_fixing_shift_to_fresh_support U.s J₀ hJ₀ hIJ.symm
  set Λ := U.s.point2 with hLambdaDef
  set M := (h.localAction p).actOnChains σ ((h.localAction p).actOnChains (copyIndex k) (translateWitt U.s.point_to_model_spec.2 m)) with hM
  have hb : ∀ x : h.W.M.F, U.s.toReductionData7.b x m = S.busemannDifference Λ (σ • φ (k • x)) M := by
    intro x
    rw [U.s.selectedShiftedBase_b_eq x hm, hM, relBusemann_group_invariant σ hSigma, hφ, embed_group_smul, relBusemann_group_invariant (copyIndex k) (actOn_copyHom_fixes_point U.s k)]
  have hMemZ2 : M ∈ S.Z := by
    show (h.matrixBlock p).stageFactor.volume3 M = 0
    rw [hM, volume_actOn, volume_actOn]
    exact volume_translate_eq_zero_of_volume_eq_zero U.s hm
  have hLamMem : Λ ∈ S.baseSubmodule := U.s.point_to_model_spec
  have hLamMemZ : Λ ∈ S.Z := S.hIndexSubset hLamMem
  have hD : dist M Λ ≤ A * ρ := by
    have e1 : dist M Λ = dist (translateWitt U.s.point_to_model_spec.2 m) Λ := by
      calc dist M Λ = dist ((h.localAction p).actOnChains σ ((h.localAction p).actOnChains (copyIndex k) (translateWitt U.s.point_to_model_spec.2 m)))
            ((h.localAction p).actOnChains σ ((h.localAction p).actOnChains (copyIndex k) Λ)) := by rw [actOn_copyHom_fixes_point U.s k, hSigma]
        _ = dist (translateWitt U.s.point_to_model_spec.2 m) Λ := by
          rw [((h.localAction p).isometry_actOnChains σ).dist_eq, ((h.localAction p).isometry_actOnChains (copyIndex k)).dist_eq]
    have e2 : dist (translateWitt U.s.point_to_model_spec.2 m) Λ = dist m ImportedChain.o := by
      calc dist (translateWitt U.s.point_to_model_spec.2 m) Λ = dist (translateWitt U.s.point_to_model_spec.2 m) (translateWitt U.s.point_to_model_spec.2 ImportedChain.o) := by
            rw [translate_origin_eq_point U.s]
        _ = dist m ImportedChain.o := (translateWitt U.s.point_to_model_spec.2).dist_eq m ImportedChain.o
    rw [e1, e2]
    exact hmo
  have hD0 : 0 ≤ dist M Λ := dist_nonneg
  set y₁ := φ (U.pointPairs i).1 with hy₁
  have hyMem2 : y₁ ∈ U.Y := (U.mem i).1
  have hyCentered : HasZeroFirstMoment y₁ := (U.covers3.1 y₁ hyMem2).1
  set approxY := σ • φ (k • y) with hYNonneg
  set approxZ := σ • φ (k • z) with hZPos
  have hBaseCentered : HasZeroFirstMoment approxY := by
    show approxY.mean2 = 0
    rw [hYNonneg, firstMoment_group_smul3, first_moment_symmetry_map, firstMoment_group_smul3]
    exact hy0
  have hzMomentZero : approxZ.mean2 = 0 := by
    rw [hZPos, firstMoment_group_smul3, first_moment_symmetry_map, firstMoment_group_smul3]
    exact hz.1
  have hzNormLe : norm2 approxZ ≤ ρ := by
    rw [hZPos, norm_from_zero_rename_smul, norm_from_zero_symmetry_map, norm_from_zero_rename_smul]
    exact hz.2
  have hzSupported : SupportedOn weights approxZ := hSigmaMulLower (k • z) hSupportedZ
  obtain ⟨extendPt, hExtendCentered, hExtendRep, hExtendSteps, hExtendDist⟩ := exists_truncate_rep_stepsIn h.toExt hzMomentZero hzSupported U.hThetaPos2
  have hExtendNorm : norm2 extendPt ≤ ρ + U.θ := by
    have := dist_triangle extendPt approxZ 0
    have e : norm2 extendPt = dist extendPt 0 := rfl
    have e' : norm2 approxZ = dist approxZ 0 := rfl
    rw [dist_comm] at hExtendDist
    linarith
  have hScaledMem : U.t • extendPt ∈ admissibleLocalDirections h.toExt U.r' := by
    refine ⟨BusemannSystem.isCentered_smul hExtendCentered U.t, ?_, ?_, weights, hWeightsSpec, ?_⟩
    · obtain ⟨a, ha⟩ := hExtendRep
      exact ⟨U.t * a, ha.smul U.t⟩
    · rw [MetricCone.normOf_smul]
      calc (U.t : ℝ) * norm2 extendPt ≤ U.t * (ρ + U.θ) := mul_le_mul_of_nonneg_left hExtendNorm U.t.2
        _ ≤ U.r' := U.scaled_radius_le
    · intro g' I' hg' hd
      have e := hExtendSteps g' I' hg' hd
      rw [EquivariantModel.smul_eq_actOn] at e ⊢
      rw [EquivariantModel.actOn_smul, e]
  have hsup := BusemannSystem.BoundedTensorSublattice.sup2 S hLamMem U.bounded_images_form_sublattice U.covers3 U.adm hyMem2 hExtendCentered hExtendRep U.t_pos hScaledMem hMemZ2
  have hdy : dist approxY y₁ ≤ U.θ := by
    have hfix : σ • y₁ = y₁ := hScaledAdmissible (U.pointPairs i).1 (U.supported3 i).1
    rw [hYNonneg, ← hfix, _root_.dist_smul, hy₁, dist_symmetry_map, hKSmulY]
    have e1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have e2 := dist_triangle (g⁻¹ • y) (ℓ i).1 (U.pointPairs i).1
    have hDistI := (U.controlled_approx_of_same_point i).1
    rw [dist_comm (U.pointPairs i).1] at hDistI
    linarith
  have hDistLe : dist approxZ extendPt ≤ U.θ := hExtendDist
  have hdb : dist (approxY ⊞₂ approxZ) (y₁ ⊞₂ extendPt) ≤ 2 * U.θ := by
    have := dist_box_eq_of_compatible approxY approxZ y₁ extendPt
    linarith
  have hPhiAdd : σ • φ (k • (y ⊞₂ z)) = approxY ⊞₂ approxZ := by
    rw [group_smul_boxAdd2, hφ, symmetry_map_box, group_smul_boxAdd2]
  have hBaseAddCentered : HasZeroFirstMoment (approxY ⊞₂ approxZ) := by
    show (approxY ⊞₂ approxZ).mean2 = 0
    rw [Filtration2.degree_box, hBaseCentered, hzMomentZero, add_zero]
  have hyAddExtendCentered : HasZeroFirstMoment (y₁ ⊞₂ extendPt) := by
    show (y₁ ⊞₂ extendPt).mean2 = 0
    rw [Filtration2.degree_box, hyCentered, hExtendCentered, add_zero]
  have l1 := abs_sub_pairing_le_dist_mul_dist S hLamMemZ hMemZ2 hBaseCentered hyCentered
  have hPairSub := abs_sub_pairing_le_dist_mul_dist S hLamMemZ hMemZ2 hzMomentZero hExtendCentered
  have hPairSubBase := abs_sub_pairing_le_dist_mul_dist S hLamMemZ hMemZ2 hyAddExtendCentered hBaseAddCentered
  rw [dist_comm] at hPairSubBase
  rw [hb y, hb z, hb (y ⊞₂ z), hPhiAdd]
  have hθ := U.hThetaPos2
  have hARhoNonneg : 0 ≤ (A : ℝ) * ρ := hD0.trans hD
  have m1 : dist approxY y₁ * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul hdy hD hD0 hθ.le
  have hMulBound : dist approxZ extendPt * dist M Λ ≤ U.θ * (A * ρ) :=
    mul_le_mul hDistLe hD hD0 hθ.le
  have hSumMulBound : dist (approxY ⊞₂ approxZ) (y₁ ⊞₂ extendPt) * dist M Λ ≤ 2 * U.θ * (A * ρ) :=
    mul_le_mul hdb hD hD0 (by linarith)
  have hq : dist Λ M ^ 2 / (2 * U.t) ≤ (A * ρ) ^ 2 / (2 * U.t) := by
    have ht : (0 : ℝ) < 2 * U.t := by have := U.t_pos; positivity
    apply div_le_div_of_nonneg_right _ ht.le
    rw [dist_comm]
    exact pow_le_pow_left₀ hD0 hD 2
  have a1 := (abs_le.1 l1).2
  have a2 := (abs_le.1 hPairSub).2
  have a3 := (abs_le.1 hPairSubBase).2
  nlinarith [mul_nonneg hθ.le hARhoNonneg]

end LocalApproximationData

end ZetaTheory.ScalarExtensionEquiv
