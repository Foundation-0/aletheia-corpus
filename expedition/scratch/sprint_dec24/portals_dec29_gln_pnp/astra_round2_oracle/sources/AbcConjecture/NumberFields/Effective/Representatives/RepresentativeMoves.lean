import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Rep.RepresentativeProofs.RepMoves
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E AbcNumberFields.E.Rep

theorem repCtr_of : RepresentativeCentredOf := by
  intro _ _ hT
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := hT S Z _ y e p m h
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  have h1 := hq P hP hPB E hE
  have hm : (S.ζ P E a).mean = 0 := (S.isZeta P hP).mean E a hE.1
  have hc : (S.ζ P E a).ctr = S.ζ P E a := by
    simp only [Fil.ctr, hm, neg_zero, Fil.addConst_zero]
  dsimp only at h1 ⊢
  rwa [hc] at h1

theorem repExt_of : RepExt_of := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  have hE' := hComp _ Z E p hE i
  have h1 := hq P hP hPB (E ∘ i) hE'
  dsimp only at h1 ⊢
  rwa [(S.isZeta P hP).sub E i a hE.1 ha]

theorem repSmul_of : RepSmul_of := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  have h1 := hq P hP hPB E hE
  dsimp only at h1 ⊢
  rw [Arith.reduceFil_smul, (S.isZeta P hP).smul E ξ a hE.1, HCone.dist_smul]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg

theorem repExact_of : RepExact_of := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  have h1 := hq P hP hPB E hE
  have h2 := S.near P hP E a hE.1
  dsimp only at h1 ⊢
  calc dist (A.reduceFiltration P y) (S.ζ' P E a)
      ≤ dist (A.reduceFiltration P y) (S.ζ P E a) + dist (S.ζ P E a) (S.ζ' P E a) := dist_triangle _ _ _
    _ ≤ e + S.eX * ∑ x, (a x : ℝ) := by rw [dist_comm (S.ζ P E a)]; linarith

end AbcNumberFields.E.Rep.RepresentativeProofs.RepMoves
