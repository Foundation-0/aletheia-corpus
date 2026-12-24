/- Reading edition
Relates partition elements and index elements for disjoint unions of finite index sets,
proving orthogonality and opposite-pair identities. It derives top and negative parts of
signed digit expansions, their splitting behaviour and cancellation along steps.
-/

module

public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

public import P.PrimeCoordinates.A.AgreementSetoidsAndGeneratedSupport

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type}

section EncodesPermutation

variable {I J : Finset CoordSlot}

private theorem partitionElement_restrict_eq (I : Finset CoordSlot) : partitionValue W (restrictTo I) = W.F (PartitionPath.F (agreeOn I)) := by
  rw [partitionValue, ker_restrict]

private theorem orthogonal_indexElement_of_adapted {I D : Finset CoordSlot} {x : PartitionPath CoordSlot} (hx : x.AdaptedTo I)
    (h : Disjoint I D) : Orthogonal2 (partitionValue W (restrictTo D)) (indexElement W D) (W.F x) := by
  rw [partitionElement_restrict_eq]
  show pairing2 (W.F x) (W.F (PartitionPath.F (agreeOn D))) + pairing2 (W.F x) (W.F (PartitionPath.negStep ⊤ D)) = 0
  rw [W.inner_embed_of_disjoint hx (PartitionPath.supported_F le_rfl) h, W.inner_embed_of_disjoint hx (PartitionPath.supported_negative_step le_top) h, add_zero]

private theorem orthogonal_partition_of_disjoint2 {I D : Finset CoordSlot} (h : Disjoint I D) :
    Orthogonal2 (partitionValue W (restrictTo D)) (indexElement W D) (partitionValue W (restrictTo I)) :=
  partitionElement_restrict_eq (W := W) I ▸ orthogonal_indexElement_of_adapted (PartitionPath.supported_F le_rfl) h

theorem partitionElement_disjoint_union (hd : Disjoint I J) : partitionValue W (restrictTo (I ∪ J)) = partitionValue W (restrictTo I) ⊞₂ partitionValue W (restrictTo J) := by
  rw [← (partitionElement_pair_of_indep (indep_of_disjoint_supports (Locality.restrict_dependsOn I)
    (Locality.restrict_dependsOn J) hd)).1, partitionValue, partitionValue, ker_pair, ker_restrict, ker_restrict, ker_restrict, agreeOn_union]

theorem indexElement_disjoint_union (hd : Disjoint I J) : indexElement W (I ∪ J) = indexElement W I ⊞₂ indexElement W J := by
  refine (congrArg W.F (funext fun t => ?_)).trans <|
    W.add I J _ _ (PartitionPath.supported_negative_step le_top) (PartitionPath.supported_negative_step le_top) hd
  simp only [PartitionPath.negStep, PartitionPath.add, agree_off_union]; split_ifs <;> first | rfl | simp

theorem partition_index_opposite (I : Finset CoordSlot) : Filtration2.IsOpposite (partitionValue W (restrictTo I)) (indexElement W I) :=
  partitionElement_restrict_eq (W := W) I ▸ W.embed_negPair I

theorem indexElement_eq_box_union (hd : Disjoint I J) : indexElement W I = partitionValue W (restrictTo J) ⊞₂ indexElement W (I ∪ J) := by
  rw [indexElement_disjoint_union hd, box_comm]
  exact (Orthogonal2.field_point_ext_of_base_change ((box_comm _ _).trans (partition_index_opposite J))
    (orthogonal_indexElement_of_adapted (PartitionPath.supported_negative_step le_top) hd).symm).symm

theorem decomposition_eq (hd : Disjoint I J) : partitionValue W (restrictTo I) = partitionValue W (restrictTo (I ∪ J)) ⊞₂ indexElement W J := by
  rw [partitionElement_disjoint_union hd]; exact (Orthogonal2.field_point_ext_of_base_change (partition_index_opposite J) (orthogonal_partition_of_disjoint2 hd)).symm

theorem cellSplit_of_supported_approxClosure {S : W.M.Sub Unit} (h : S ∈ W.M.approxClosure (supportedSteps PartitionPath.IsFinitelyAdapted W.F I) Unit) :
    Filtration2.IsCellSplit (partitionValue W (restrictTo I)) (indexElement W I) S := by
  rw [partitionElement_restrict_eq]
  refine FiniteRankModel.cell_split_of_mem_generated_closure (W.embed_negPair I) (W.degree_norm_embed ⟨I, PartitionPath.supported_F le_rfl⟩).1 ?_ h
  rintro U ⟨x, a, -, hx, rfl⟩
  simpa only [PartitionPath.add_zero2] using
    W.embed_add_relation hx (PartitionPath.topPath_adapted (I := ∅)) (Finset.disjoint_empty_right I) a

theorem cellSplit_of_disjointGenerated {S : W.M.Sub Unit} (h : IsDisjointGenerated W I S) :
    Filtration2.IsCellSplit (partitionValue W (restrictTo I)) (indexElement W I) S := by
  rw [partitionElement_restrict_eq]
  refine FiniteRankModel.cell_split_of_mem_generated_closure (W.embed_negPair I) (W.degree_norm_embed ⟨I, PartitionPath.supported_F le_rfl⟩).1 ?_ h
  rintro U ⟨I', hd, x, a, -, hx, rfl⟩
  simpa only [PartitionPath.add_comm', PartitionPath.add_zero2] using W.embed_add_relation (PartitionPath.topPath_adapted (I := I)) hx hd a

theorem SupportedOn.eval_pairing_cancels [W.IsDense] {y : W.M.F} (h : SupportedOn I y) :
    Filtration2.CancelsOnSteps (partitionValue W (restrictTo I)) (indexElement W I) y := by
  obtain ⟨α, α₀, α₁⟩ := EquivariantModel.IsDense.hundred_le_lam W
  rw [(partition_index_opposite I).compatible_iff_params_ok]
  refine (isClosed_compatible _ _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨J, z, hz, -, hApprox⟩ := exists_finite_generated_step_approx y (half_pos hε)
  have hID : Disjoint I (J \ I) := Finset.disjoint_sdiff
  have hBoxEq := partition_index_opposite (W := W) (J \ I)
  have hOppositeAux : Filtration2.IsOpposite (indexElement W (J \ I)) (partitionValue W (restrictTo (J \ I))) := (box_comm _ _).trans hBoxEq
  have hDiffSet := partition_index_opposite (W := W) (I ∪ J \ I)
  have pm := partitionElement_disjoint_union (W := W) hID ▸ Orthogonal2.box hBoxEq (orthogonal_partition_of_disjoint2 hID) (compatible_self_of_box_eq_zero hBoxEq)
  have pm' := indexElement_disjoint_union (W := W) hID ▸
    Orthogonal2.box hBoxEq (orthogonal_indexElement_of_adapted (PartitionPath.supported_negative_step le_top) hID) (compatible_self_of_box_eq_zero hOppositeAux).symm
  have hDimensionEstimate := FiniteRankModel.compatible_proj_of_opposite_pairs α₀ α₁ hBoxEq
    (partitionElement_restrict_eq (W := W) _ ▸ (W.degree_norm_embed ⟨_, PartitionPath.supported_F le_rfl⟩).1) hDiffSet
    (hBoxEq.compatible_iff_params_ok.2 pm) (hBoxEq.compatible_iff_params_ok.2 pm') (cellSplit_of_disjointGenerated <| SupportedOn.agreeOff h hID.symm ·)
  have hOppositePair := MetricCone.box_opposite_pairs_compatible hOppositeAux hDiffSet pm.symm pm'.symm
  have eval_pairing_cancels := (show Filtration2.IsOpposite _ _ from hOppositePair.1).compatible_iff_params_ok.2
    (hOppositePair.2 _ (hBoxEq.compatible_iff_params_ok.1 hDimensionEstimate).symm (CompleteCATZeroSpace.proj_mem (isClosedCone_compatible hDiffSet) y))
  rw [← decomposition_eq hID, box_comm, ← indexElement_eq_box_union hID] at eval_pairing_cancels
  refine ⟨_, (partition_index_opposite I).compatible_iff_params_ok.1 eval_pairing_cancels, (CompleteCATZeroSpace.dist_proj_le (isClosedCone_compatible hDiffSet) y
    (hDiffSet.compatible_iff_params_ok.1 fun t => cellSplit_of_supported_approxClosure (FiniteRankModel.generated_closure_mono (supported_steps_mono ?_)
      (FiniteRankModel.generated_mem_closure (hApprox t))))).trans_lt (hz.trans_lt (half_lt_self hε))⟩
  rw [Finset.union_sdiff_self_eq_union]; exact Finset.subset_union_right

end EncodesPermutation

namespace SignedDigitExpansion

private theorem move_bot2 (g : RenamingGroup) : (⊥ : ConfigPartition CoordSlot).move g.1 = ⊥ :=
  Setoid.ext fun a b => by rw [ConfigPartition.move]; simp

private theorem top_move_eq_top (g : RenamingGroup) : (⊤ : ConfigPartition CoordSlot).move g.1 = ⊤ :=
  Setoid.ext fun a b => by rw [ConfigPartition.move]

theorem Is.top {B : SignedDigitExpansion} {Z : SampleDomain → Γ} (h : B.Is Z) : B.top W = partitionValue W Z := by
  simp only [SignedDigitExpansion.top, partitionValue, show Setoid.ker Z = B.coord3 from h]

theorem decomposition_eq (B : SignedDigitExpansion) : B.top W = B.g • partitionValue W (restrictTo B.I) := by
  rw [smul_partitionElement B.g (Locality.loc_restrict B.I)]
  simp only [SignedDigitExpansion.top, partitionValue, ker_rename, ker_restrict, SignedDigitExpansion.coord3]

theorem of_equiv2 (B : SignedDigitExpansion) : Filtration2.IsOpposite (B.top W) (B.neg2 W) :=
  (SignedDigitExpansion.decomposition_eq (W := W) B) ▸ isOpposite_smul B.g (partition_index_opposite B.I)

theorem move_top_neg (g : RenamingGroup) (B : SignedDigitExpansion) :
    (B.move g).top W = g • B.top W ∧ (B.move g).neg2 W = g • B.neg2 W := by
  simp [SignedDigitExpansion.decomposition_eq, SignedDigitExpansion.neg2, SignedDigitExpansion.move, mul_smul]

theorem neg_eq_of_agreeOff_eq {B B' : SignedDigitExpansion} (h : B.offBlockPartition = B'.offBlockPartition) : B.neg2 W = B'.neg2 W := by
  simp only [SignedDigitExpansion.neg2, indexElement]; repeat rw [smul_F_of_adapted _ ⟨_, PartitionPath.supported_negative_step le_top⟩]
  congr 1; funext t; simp only [PartitionPath.move, PartitionPath.negStep, top_inf_eq]
  split_ifs <;> first | exact h | rw [move_bot2, move_bot2] | rw [top_move_eq_top, top_move_eq_top]

theorem isAdapted_iff_of_relations_eq {B B' : SignedDigitExpansion} (h : B.coord3 = B'.coord3) (h' : B.offBlockPartition = B'.offBlockPartition) (y : W.M.F) :
    B.IsAdapted W y ↔ B'.IsAdapted W y := by
  suffices ∀ {B B' : SignedDigitExpansion}, B.coord3 = B'.coord3 → B.offBlockPartition = B'.offBlockPartition → SignedDigitExpansion.IsAdapted W B y → SignedDigitExpansion.IsAdapted W B' y from
    ⟨this h h', this h.symm h'.symm⟩
  intro B B' hWitness hc hy
  have back {V U} (e : ConfigPartition.move B.g.1 V = ConfigPartition.move B'.g.1 U) : ConfigPartition.move (B'.g⁻¹ * B.g).1 V = U :=
    (congrArg (ConfigPartition.move (B'.g⁻¹).1) e).trans (congrArg (ConfigPartition.move ·.1 U) (inv_mul_cancel B'.g))
  simpa only [SignedDigitExpansion.IsAdapted, smul_smul, mul_assoc, mul_inv_cancel, mul_one] using
    StepsDisjointGenerated.move (back hWitness) (back hc) hy

theorem on_top (B : SignedDigitExpansion) : B.On2 (B.top W) ∧ B.On2 (B.neg2 W) := by
  simp only [SignedDigitExpansion.On2, SignedDigitExpansion.decomposition_eq, SignedDigitExpansion.neg2, inv_smul_smul, partitionValue, ker_restrict, indexElement]
  exact ⟨supported_of_adapted_path (PartitionPath.supported_F le_rfl), supported_of_adapted_path (PartitionPath.supported_negative_step le_top)⟩

theorem Split2.symm {B B₁ B₂ : SignedDigitExpansion} (h : B.Split2 B₁ B₂) : B.Split2 B₂ B₁ := by
  obtain ⟨g, I, J, hd, a, b, c, d, e, f⟩ := h
  exact ⟨g, J, I, hd.symm, c, d, a, b, by rwa [Finset.union_comm], by rwa [Finset.union_comm]⟩

theorem Split2.top_and_neg_decomposition {B B₁ B₂ : SignedDigitExpansion} (h : B.Split2 B₁ B₂) : B.top W = B₁.top W ⊞₂ B₂.top W ∧
    B.neg2 W = B₁.neg2 W ⊞₂ B₂.neg2 W ∧ B₁.neg2 W = B₂.top W ⊞₂ B.neg2 W := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  have top {C : SignedDigitExpansion} {I : Finset CoordSlot} (hWitness : C.coord3 = ({ g := g, I := I } : SignedDigitExpansion).coord3) :
      C.top W = g • partitionValue W (restrictTo I) := by simp only [SignedDigitExpansion.top, hWitness]; exact SignedDigitExpansion.decomposition_eq _
  have neg {C : SignedDigitExpansion} {I : Finset CoordSlot} (hc : C.offBlockPartition = ({ g := g, I := I } : SignedDigitExpansion).offBlockPartition) :
      C.neg2 W = g • indexElement W I := SignedDigitExpansion.neg_eq_of_agreeOff_eq hc
  refine ⟨?_, ?_, ?_⟩
  · rw [top h, top h₁, top h₂, PrimeCoordinates.partitionElement_disjoint_union hd, smul_box2]
  · rw [neg h', neg h₁', neg h₂', PrimeCoordinates.indexElement_disjoint_union hd, smul_box2]
  · rw [neg h₁', top h₂, neg h', PrimeCoordinates.indexElement_eq_box_union hd, smul_box2]

theorem Split2.on {B B₁ B₂ : SignedDigitExpansion} (h : B.Split2 B₁ B₂) {y : W.M.F} (hy : B₁.On2 y) : B.On2 y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (on_iff_of_relations_eq h h' y).2 fun k I' hr hdis =>
    (on_iff_of_relations_eq h₁ h₁' y).1 hy k I' hr (hdis.mono_left Finset.subset_union_left)

theorem Split2.agreeOff {B B₁ B₂ : SignedDigitExpansion} (h : B.Split2 B₁ B₂) {y : W.M.F} (hy : B.IsAdapted W y) :
    B₁.IsAdapted W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (SignedDigitExpansion.isAdapted_iff_of_relations_eq h₁ h₁' y).2
    (StepsDisjointGenerated.mono ((SignedDigitExpansion.isAdapted_iff_of_relations_eq h h' y).1 hy) Finset.subset_union_left)

theorem isCone_and_isClosed_adapted (B : SignedDigitExpansion) : IsBoxCone {y | B.IsAdapted W y} ∧ IsClosed {y | B.IsAdapted W y} := by
  obtain ⟨cone, closed⟩ := steps_disjoint_generated_closed_cone (W := W) B.I
  refine ⟨⟨?_, fun c x hx => ?_, fun x hx y hy => ?_⟩,
    closed.preimage (isometry_smul W.M.F B.g⁻¹).continuous⟩
  · exact (action_zero (X := W.M.F) B.g⁻¹ ▸ cone.zero :)
  · exact (smul_nnreal_comm W B.g⁻¹ c x ▸ cone.smul c _ hx :)
  · exact (smul_box2 B.g⁻¹ x y ▸ cone.box _ hx _ hy :)

private theorem cancelsOnSteps_of_inv_smul2 {B : SignedDigitExpansion} {y : W.M.F}
    (h : Filtration2.CancelsOnSteps (partitionValue W (restrictTo B.I)) (indexElement W B.I) (B.g⁻¹ • y)) : Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) y := by
  have hSmulInv := cancelsOnSteps_smul B.g h
  rwa [smul_inv_smul, ← SignedDigitExpansion.decomposition_eq] at hSmulInv

theorem cancelsOnSteps_of_adapted {B : SignedDigitExpansion} {y : W.M.F} (h : B.IsAdapted W y) : Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) y :=
  cancelsOnSteps_of_inv_smul2 fun a => cellSplit_of_disjointGenerated (h a)

end SignedDigitExpansion

variable [W.IsDense]

theorem SignedDigitExpansion.Split2.adapted_left_of_on_right {B B₁ B₂ : SignedDigitExpansion} (h : B.Split2 B₁ B₂) {y : W.M.F} (hy : B₂.On2 y) :
    B₁.IsAdapted W y := by
  obtain ⟨g, I₁, I₂, hd, h₁, h₁', h₂, h₂', h, h'⟩ := h
  exact (SignedDigitExpansion.isAdapted_iff_of_relations_eq h₁ h₁' y).2 (SupportedOn.agreeOff ((SignedDigitExpansion.on_iff_of_relations_eq h₂ h₂' y).1 hy) hd)

theorem Invariant2.agreeOff {Z : SampleDomain → Γ} {y : W.M.F} (h : Invariant2 Z y) {B : SignedDigitExpansion} (hDataZ : B.isLocalOffBlock Z) : B.IsAdapted W y := by
  obtain ⟨⟨J, hJ⟩, hle⟩ := Locality.move_inv_eq_copySupport B ▸ Locality.depends_off_block_move hDataZ B.g⁻¹
  have dep : DependsOn (rename2 B.g⁻¹ Z) ((J \ B.I : Finset CoordSlot) : Set CoordSlot) :=
    dependsOn_iff_kerOn.2 (show agreeOn (J \ B.I) ≤ _ from
      agree_on_sdiff J B.I ▸ sup_le (dependsOn_iff_kerOn.1 hJ) hle)
  exact SupportedOn.agreeOff (fun k I' hr hdis =>
    Invariant2.smul h B.g⁻¹ k (Renaming.rename_eq_of_disjoint hr hdis.symm dep))
    (Finset.disjoint_sdiff : Disjoint B.I (J \ B.I))

theorem SignedDigitExpansion.cancelsOnSteps_of_on {B : SignedDigitExpansion} {y : W.M.F} (h : B.On2 y) : Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) y :=
  SignedDigitExpansion.cancelsOnSteps_of_inv_smul2 (SupportedOn.eval_pairing_cancels h)

theorem SignedDigitExpansion.gram_box_add {B : SignedDigitExpansion} {x y : W.M.F} (hx : B.On2 x) (hy : B.On2 y) :
    pairing2 (B.top W) (x ⊞₂ y) = pairing2 (B.top W) x + pairing2 (B.top W) y :=
  Filtration2.IsOpposite.inner_box_of_compatible (SignedDigitExpansion.of_equiv2 B) (SignedDigitExpansion.cancelsOnSteps_of_on hx) (SignedDigitExpansion.cancelsOnSteps_of_on hy)

theorem gram_box_add [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E) {x y : W.M.F} (hx : Invariant2 E x)
    (hy : Invariant2 E y) :
    pairing2 (partitionValue W E) (x ⊞₂ y) = pairing2 (partitionValue W E) x + pairing2 (partitionValue W E) y := by
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := Uniform2.exists_representative_of_blocks hE <| indep_of_disjoint_supports
    (Z' := fun _ => ()) (I' := ∅) hI (fun _ _ _ => rfl) I.disjoint_empty_right
  rw [← SignedDigitExpansion.Is.top hB]
  exact SignedDigitExpansion.gram_box_add (Invariant2.on hx hB.ge) (Invariant2.on hy hB.ge)

end AuxiliaryTheory.PrimeCoordinates
