/- Reading edition
Transports profile expansion data along finite index equivalences and preserves controlled
approximation when reindexing the first coordinate of a step family.
-/

module
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.E.EquivalenceReindexingTransport

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

variable {w : ZeroEstimates.Setup2}

theorem exists_profile_data_reindex {sc : InfiniteDepthScaling} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ' ≃ σ) {g : σ → ℤ → ℕ} {q : ℕ} [NeZero q] {D R o ε lo U δ : ℝ}
    (S : BandExpansionData w sc h η σ g q D R o ε lo U δ) :
    Nonempty (BandExpansionData w sc h η σ' (fun α => g (e α)) q D R o ε lo U δ) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr e]
  have hb : isBalancedMap (EquivalenceReindexing.boxCongrLeft e q) := TransferCertificate.uniform_fibers_equiv _
  refine ⟨⟨⟨fun α => S.st.ζ (e α), fun α => S.st.good (e α), comap2 (EquivalenceReindexing.boxCongrLeft e q) hb S.st.y,
    pathApprox_comap hb S.st.rat, ?_⟩, ?_⟩⟩
  · intro X hX
    have h2 : (StructuralData.stack fun k : σ => (S.st.ζ (e (e.symm k))).toStructuralData).Y (fun o => EquivalenceReindexing.boxCongrLeft e q (X o)) =
        (StructuralData.stack fun i : σ' => (S.st.ζ (e i)).toStructuralData).Y X :=
      StackReindexing.stack_eval_reindex e (fun i => (S.st.ζ (e i)).toStructuralData) X hX
    have hReindexEq2 : (fun k : σ => (S.st.ζ (e (e.symm k))).toStructuralData) = fun k => (S.st.ζ k).toStructuralData := by
      funext k
      rw [e.apply_symm_apply]
    rw [hReindexEq2] at h2
    have h1 := S.st.controlled_approx_of_same_point (fun o => EquivalenceReindexing.boxCongrLeft e q (X o)) (nondegenerate_comp_balanced hb _ hX)
    rw [hcard]
    calc _ = dist (S.st.y.Y fun o => EquivalenceReindexing.boxCongrLeft e q (X o))
          ((StructuralData.stack fun k : σ => (S.st.ζ k).toStructuralData).Y fun o => EquivalenceReindexing.boxCongrLeft e q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ hLogBound28 J'
    let J : ∀ k : σ, w.VanishingWeights sc (Q' (e.symm k)) ((WeightSystem.indicatorBelow (g k)).toBoundedStep h η) := fun k =>
      cast (congrArg (fun u => w.VanishingWeights sc (Q' (e.symm k)) ((WeightSystem.indicatorBelow (g u)).toBoundedStep h η)) (e.apply_symm_apply k))
        (J' (e.symm k))
    have hL := S.abv (fun k => Q' (e.symm k)) (fun k => hQ (e.symm k)) (fun k => hLogBound28 (e.symm k)) J
    have hL2 := EquivalenceReindexing.le_comap_of_equiv (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e) (EquivalenceReindexing.boxCongrLeft e q)
      (act' := liftAdd) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine EquivalenceReindexing.le_congr_left (fun A hA => ?_) hL2
    have hReindexEq2 : (fun k : σ => (J k).toRationalApproximantFamily.toStructuralData) = fun k => (J' (e.symm k)).toRationalApproximantFamily.toStructuralData := by
      funext k
      exact EquivalenceReindexing.to_graded_family_cast_index (a := fun u => WeightSystem.indicatorBelow (g u)) (e.apply_symm_apply k) (J' (e.symm k))
    show (StructuralData.stack fun k : σ => (J k).toRationalApproximantFamily.toStructuralData).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e (A o)) = _
    rw [hReindexEq2]
    exact StackReindexing.stack_eval_reindex e (fun i => (J' i).toRationalApproximantFamily.toStructuralData) A hA

def stepIndexEquiv {Φ Φ' : Type} (e : Φ' ≃ Φ) (r : ℕ) : Φ' × Fin (r + 1) ≃ Φ × Fin (r + 1) where
  toFun α := (e α.1, α.2)
  invFun α := (e.symm α.1, α.2)
  left_inv α := by simp
  right_inv α := by simp

theorem exists_step_data_reindex_approx {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ Φ' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype Φ']
    [DecidableEq Φ'] (e : Φ' ≃ Φ) {q q₁ : ℕ} [NeZero q] [NeZero q₁] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ em : ℝ} (I : BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ em) :
    ∃ I' : BlockApproximationData w sc h η β r Φ' q q₁ (fun α => stepFamily (e α.1, α.2)) k₀ D R o ν lo U δ δ₁ S Λ em,
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), CellStableFamily w sc q ((stepFamily α).toBoundedStep h η)) (e' : ℝ),
        ControlledApprox I.y (StructuralData.stack fun α => (ζ α).toStructuralData) e' →
          ControlledApprox I'.y (StructuralData.stack fun α : Φ' × Fin (r + 1) => (ζ (e α.1, α.2)).toStructuralData) e' := by
  have hcard : Real.sqrt (Fintype.card (Φ' × Fin (r + 1))) = Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Fintype.card_congr (stepIndexEquiv e r)]
  have hb : isBalancedMap (EquivalenceReindexing.boxCongrLeft (stepIndexEquiv e r) q) := TransferCertificate.uniform_fibers_equiv _
  refine ⟨⟨fun α j k => I.scaleBound2 (e α.1, α.2) j k, fun α j k => I.depthBound (e α.1, α.2) j k,
    fun α j k hk => I.componentBound (e α.1, α.2) j k hk, fun α j k hk => I.joinBound (e α.1, α.2) j k hk,
    comap2 (EquivalenceReindexing.boxCongrLeft (stepIndexEquiv e r) q) hb I.y, pathApprox_comap hb I.rat, ?_, ?_, ?_, asympMonotone_comap hb I.mod,
    I.qBound2⟩, ?_⟩
  · have h0 : 0 ≤ familyNorm I.y := by
      unfold familyNorm
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold familyNorm
    split_ifs with hx
    · exact (unselectedFactor_eq_normFromZero I.y _ (nondegenerate_comp_balanced hb _ hx.choose_spec)).symm.le.trans I.norm_le_of_boundedBy
    · exact h0.trans I.norm_le_of_boundedBy
  · intro Q' _ hQ hLogBound28 J'
    let J : ∀ k : Φ × Fin (r + 1), w.VanishingWeights sc (Q' ((stepIndexEquiv e r).symm k)) ((stepFamily k).toBoundedStep h η) := fun k =>
      cast (congrArg (fun u => w.VanishingWeights sc (Q' ((stepIndexEquiv e r).symm k)) ((stepFamily u).toBoundedStep h η))
        ((stepIndexEquiv e r).apply_symm_apply k)) (J' ((stepIndexEquiv e r).symm k))
    have hL := I.abv (fun k => Q' ((stepIndexEquiv e r).symm k)) (fun k => hQ ((stepIndexEquiv e r).symm k))
      (fun k => hLogBound28 ((stepIndexEquiv e r).symm k)) J
    have hL2 := EquivalenceReindexing.le_comap_of_equiv (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (stepIndexEquiv e r))
      (EquivalenceReindexing.boxCongrLeft (stepIndexEquiv e r) q) (act' := liftAdd) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine EquivalenceReindexing.le_congr_left (fun A hA => ?_) hL2
    have hReindexEq2 : (fun k : Φ × Fin (r + 1) => (J k).toRationalApproximantFamily.toStructuralData) =
        fun k => (J' ((stepIndexEquiv e r).symm k)).toRationalApproximantFamily.toStructuralData := by
      funext k
      exact EquivalenceReindexing.to_graded_family_cast_index (a := stepFamily) ((stepIndexEquiv e r).apply_symm_apply k) (J' ((stepIndexEquiv e r).symm k))
    show (StructuralData.stack fun k : Φ × Fin (r + 1) => (J k).toRationalApproximantFamily.toStructuralData).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (stepIndexEquiv e r) (A o)) = _
    rw [hReindexEq2]
    exact StackReindexing.stack_eval_reindex (stepIndexEquiv e r) (fun i => (J' i).toRationalApproximantFamily.toStructuralData) A hA
  · intro hFixAll hG'
    have hU := I.upper (fun k => hFixAll ((stepIndexEquiv e r).symm k)) (fun k => hG' ((stepIndexEquiv e r).symm k))
    have hJoinAux := EquivalenceReindexing.le_comap_of_equiv (EquivalenceReindexing.boxCongrLeft (stepIndexEquiv e r) q) (EquivalenceReindexing.boxCongrLeft (stepIndexEquiv e r) q₁)
      (act' := liftAdd) (fun _ _ => rfl) hU
    rw [← hcard] at hJoinAux
    refine EquivalenceReindexing.le_congr_right_of_nondegenerate (fun X hX => ?_) hJoinAux
    exact StackReindexing.stack_eval_reindex (stepIndexEquiv e r) (fun i => (hFixAll i).toStructuralData) X hX
  · intro ζ e' hN X hX
    have h2 : (StructuralData.stack fun k => (ζ ((stepIndexEquiv e r) ((stepIndexEquiv e r).symm k))).toStructuralData).Y
        (fun o => EquivalenceReindexing.boxCongrLeft (stepIndexEquiv e r) q (X o)) =
        (StructuralData.stack fun i => (ζ (stepIndexEquiv e r i)).toStructuralData).Y X :=
      StackReindexing.stack_eval_reindex (stepIndexEquiv e r) (fun i => (ζ (stepIndexEquiv e r i)).toStructuralData) X hX
    have hReindexEq2 : (fun k => (ζ ((stepIndexEquiv e r) ((stepIndexEquiv e r).symm k))).toStructuralData) =
        fun k => (ζ k).toStructuralData := by
      funext k
      rw [(stepIndexEquiv e r).apply_symm_apply]
    rw [hReindexEq2] at h2
    have h1 := hN (fun o => EquivalenceReindexing.boxCongrLeft (stepIndexEquiv e r) q (X o)) (nondegenerate_comp_balanced hb _ hX)
    calc _ = dist (I.y.Y fun o => EquivalenceReindexing.boxCongrLeft (stepIndexEquiv e r) q (X o))
          ((StructuralData.stack fun k => (ζ k).toStructuralData).Y fun o => EquivalenceReindexing.boxCongrLeft (stepIndexEquiv e r) q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1

end ZetaTheory.DefectVanishesOn.BlockApproximation
