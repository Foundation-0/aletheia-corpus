import AbcConjecture.NumberFields.Effective.SymmetryLemma.StatementPrerequisites
import AbcConjecture.Foundations.HadamardValuedLattices.ConeLemmas
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationOperations
import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationGeometry.StepIdentities
import AbcConjecture.Foundations.Places.Words
import AbcConjecture.Foundations.Places.VariableFiltrationPartyModel

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Spread.SymmetryLemma.Moves
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep AbcNumberFields.E.Spread

theorem mapVal_comp {L L' : Type*} [RkLat L] [RkLat L'] (f : L →o L') (hv) (ht : f ⊤ = ⊤)
    {φ : ℝ → ℝ} (h : Fil.Lev φ) (hc : Continuous φ) (x : Fil L) :
    Fil.mapVal f hv ht (Fil.comp φ h x) = Fil.comp φ h (Fil.mapVal f hv ht x) := by
  ext a
  rw [Fil.mapVal_step]
  by_cases h1 : ∀ b, a ≤ φ b
  · rw [Fil.FilGeometry.comp_step_of_forall h _ h1, Fil.FilGeometry.comp_step_of_forall h _ h1, ht]
  by_cases h2 : ∀ b, φ b < a
  · rw [Fil.FilGeometry.comp_step_of_forall_lt h _ h2, Fil.FilGeometry.comp_step_of_forall_lt h _ h2,
      Fil.map_bot_of_val f hv]
  push_neg at h1 h2
  obtain ⟨b0, hb0⟩ := h1
  obtain ⟨b1, hb1⟩ := h2
  have hbdd : BddBelow {b | a ≤ φ b} := ⟨b0, fun b hb => by
    by_contra hlt
    push_neg at hlt
    exact absurd ((show a ≤ φ b from hb).trans (h.mono hlt.le)) (not_le.2 hb0)⟩
  have hne : ({b | a ≤ φ b} : Set ℝ).Nonempty := ⟨b1, hb1⟩
  have hcl : IsClosed {b | a ≤ φ b} := isClosed_le continuous_const hc
  have hmem : a ≤ φ (sInf {b | a ≤ φ b}) := hcl.csInf_mem hne hbdd
  have hiff : ∀ b, a ≤ φ b ↔ sInf {b | a ≤ φ b} ≤ b := fun b =>
    ⟨fun hb => csInf_le hbdd hb, fun hb => hmem.trans (h.mono hb)⟩
  rw [Fil.FilGeometry.comp_step_of_iff h _ hiff, Fil.FilGeometry.comp_step_of_iff h _ hiff]
  all_goals exact rfl

theorem shapedOfTrk_of : ShapedOfTrackingOf := by
  intro hV _ _ A d n S σ _ _ τ _ _ F Z w y e p m m' Φ hT hw hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP hPB E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at hPB
    obtain ⟨hs, hc⟩ := hM P hP hPB.2
    have hE' := hH _ F E p Z (Φ P) hE hs hc
    refine ⟨w P fun β ω => Φ P (fun α => E α ω) β, fun g hg => ?_, hT P hP hPB.1 _ hE'⟩
    rw [hw P hP _ g hE'.1]
    congr 1
    funext β ω
    show Φ P (fun α => E α (g.1.symm ω)) β = Φ P (fun α => E α ω) β
    exact congrArg (fun v => Φ P v β) (funext fun α => congrFun (hg α) ω)

theorem shapedBox_of : ShapedBox_of := by
  intro _ _ hR A d n S σ _ _ F y y' e e' p m m' h h' hy hy'
  obtain ⟨-, -, -, hT, -⟩ := hR
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP hPB E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at hPB
    obtain ⟨⟨hP1, hP2⟩, hP3⟩ := hPB
    obtain ⟨u, hu, d1⟩ := hw P hP hP1 E hE
    obtain ⟨u', hu', d2⟩ := hw' P hP hP2 E hE
    refine ⟨u ⊞₂ u', fun g hg => ?_, ?_⟩
    · show (A.res P).mv g (u ⊞₂ u') = u ⊞₂ u'
      rw [LeveledPartitionPartyModel.mv_box]
      exact congrArg₂ (· ⊞₂ ·) (hu g hg) (hu' g hg)
    · have t := (hc P hP hP3).2.1
      have bx := AbcFoundations.HCone.dist_box (A.reduceFiltration P y) (A.reduceFiltration P y') u u'
      have tri := dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') (u ⊞₂ u')
      linarith

theorem shapedSmul_of : ShapedSmul_of := by
  intro _ _ A d n S σ _ _ F y e p m ξ h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP hPB E hE
  refine ⟨ξ • u, fun g hg => ?_, ?_⟩
  · show (A.res P).mv g (ξ • u) = ξ • u
    rw [LeveledPartitionPartyModel.mv_smul]
    exact congrArg (ξ • ·) (hu g hg)
  · rw [Arith.reduceFil_smul, AbcFoundations.HCone.dist_smul]
    exact mul_le_mul_of_nonneg_left d1 ξ.coe_nonneg

theorem shapedNear_of : ShapedNear_of := by
  intro _ _ A d n S σ _ _ F y y' e e' p m h hd
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP hPB E hE
  refine ⟨u, hu, ?_⟩
  have lip : dist (A.reduceFiltration P y') (A.reduceFiltration P y) ≤ dist y' y := by
    simpa using (AbcFoundations.Arith.lipschitz_reduceFil (A := A) P).dist_le_mul y' y
  have tri := dist_triangle (A.reduceFiltration P y') (A.reduceFiltration P y) u
  linarith

theorem shapedComp_of : ShapedComp_of := by
  intro _ _ A d n S σ _ _ F y e p m φ hφ hL h
  obtain ⟨B, hB, hw⟩ := h
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  obtain ⟨u, hu, d1⟩ := hw P hP hPB E hE
  refine ⟨Fil.comp φ hφ u, fun g hg => ?_, ?_⟩
  · have e0 := mapVal_comp (⟨((A.res P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
        (A.res P).M.Sub Unit →o (A.res P).M.Sub Unit) ((A.res P).act_length g Unit)
        (((A.res P).act.hom g).app Unit).map_top' hφ hL.continuous u
    exact e0.trans (congrArg (Fil.comp φ hφ) (hu g hg))
  · have e1 : A.reduceFiltration P (Fil.comp φ hφ y) = Fil.comp φ hφ (A.reduceFiltration P y) :=
      mapVal_comp (A.red P (ι := Unit)) (A.reduction_length P) (A.red_top_unit P) hφ hL.continuous y
    rw [e1]
    refine ((Fil.comp_lip hφ hL).dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul]
    exact d1

end AbcNumberFields.E.Spread.SymmetryLemma.Moves
