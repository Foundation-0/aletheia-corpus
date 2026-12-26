/- Reading edition
Combines chain expansions, the contracted skeleton and its invariants to build a premodel
with contractible components removed and residue counts updated accordingly
-/

import P.Arithmetic.C.ContractionOfRationalSubcomponents

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open scoped Classical

open Contraction in
theorem contracted_model_exists : ContractedModelExistsStep := by
  intro _ _ hDecomp hCover hDL L Ω F _ _ _ _ _ _ t hB X b S M hM T hT
  obtain ⟨D, hcov, hSplit⟩ := hCover L Ω F S T hT
  obtain ⟨sp, hSplit2⟩ := hSplit M
  obtain ⟨p, hp⟩ := hDecomp L Ω F t hB X b S M hM T hT
  obtain ⟨hLocal, hPar2⟩ := hDL L Ω F t hB X b S M hM T D sp p hT hcov (hSplit2 p)
  have hTower := hM.toIsReductionModel
  have hParEq2 : ∀ β : D.toSkeleton.ComponentPlace, (S.other4 (S.includeComplementPlace T β)).1 ∈ T → (M.exists_conjugating D sp p).par β = p (S.includeComplementPlace T β) :=
    fun β h => if_pos h
  have hParNotMem : ∀ β : D.toSkeleton.ComponentPlace, (S.other4 (S.includeComplementPlace T β)).1 ∉ T → (M.exists_conjugating D sp p).par β = M.par (S.includeComplementPlace T β) :=
    fun β h => if_neg h
  have hfv : ∀ η : S.ComponentPlace, η ∈ S.nodeSupport2 → (S.other4 η).1 ∈ T → S.proximity2 η ≠ η → ∃ c : Ω, M.v (S.proximity2 η).1 (p η) = b.1 c ∧
      c ≠ 0 ∧ b.1 c < 1 ∧ size2 (b.1 c) = M.branchLengthPairSum η ∧ p η * p (S.proximity2 η) = algebraMap Ω F c := by
    intro η hη hj hJ
    obtain ⟨c, hc0, hc1, hlg, hpc⟩ := (hp η hη hj).2 hJ
    have hMem : S.proximity2 η ∈ S.nodeSupport2 := (sibling_eq_self_or_mem_nodes S η).resolve_left hJ
    have hMemT : (S.other4 (S.proximity2 η)).1 ∈ T := by rw [partner_sibling_fst_eq]; exact hj
    have h1 : M.v (S.proximity2 η).1 (p (S.proximity2 η)) = 1 := ((hp _ hMem hMemT).1).2.1
    refine ⟨c, ?_, hc0, hc1, hlg, hpc⟩
    have := congrArg (M.v (S.proximity2 η).1) hpc
    rw [Valuation.map_mul, h1, mul_one, hTower.ext] at this
    exact this
  have hParEq : ∀ β : D.toSkeleton.ComponentPlace, (S.other4 (S.includeComplementPlace T β)).1 ∈ T →
      (β ∈ D.toSkeleton.nodeSupport2 ↔ S.proximity2 (S.includeComplementPlace T β) ≠ S.includeComplementPlace T β) := by
    intro β hj
    have hf : S.includeComplementPlace T (D.other4 β) = S.proximity2 (S.includeComplementPlace T β) := (D.spec β).trans (next_of_partner_mem hj)
    rw [D.toSkeleton.mem_int_image_iff]
    constructor
    · intro h e; apply h; apply outside_inclusion_injective; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.includeComplementPlace T) e
  have hBranchIff : ∀ β : D.toSkeleton.ComponentPlace, (S.other4 (S.includeComplementPlace T β)).1 ∉ T → (β ∈ D.toSkeleton.nodeSupport2 ↔ S.includeComplementPlace T β ∈ S.nodeSupport2) := by
    intro β hj
    have hf : S.includeComplementPlace T (D.other4 β) = S.other4 (S.includeComplementPlace T β) := (D.spec β).trans (next_of_partner_not_mem hj)
    rw [D.toSkeleton.mem_int_image_iff, S.mem_int_image_iff]
    constructor
    · intro h e; apply h; apply outside_inclusion_injective; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.includeComplementPlace T) e
  let e : (M.exists_conjugating D sp p).ModelEmbedding M :=
    { ι := ⟨Subtype.val, Subtype.val_injective⟩
      up := ⟨S.includeComplementPlace T, outside_inclusion_injective⟩
      fst := fun _ => rfl
      map_inl3 := by
        intro β' i h
        obtain ⟨j, P⟩ := β'
        obtain ⟨i, hi⟩ := i
        change j = i at h
        subst h
        exact ⟨⟨⟨_, hi⟩, P⟩, rfl⟩
      genus2 := fun _ => rfl
      v := fun _ => rfl
      ord := fun _ _ => rfl }
  have hTowerSpec : IsReductionModel b.1 (M.exists_conjugating D sp p).toReductionData5 :=
    { ext := fun i c => hTower.ext i.1 c
      inj := fun i j h => Subtype.ext (hTower.inj (h : M.v i.1 = M.v j.1))
      mulLe := fun i => hTower.mulLe i.1
      addLe := fun i => hTower.addLe i.1
      chartRegular := fun i => hTower.chartRegular i.1
      regularMem := fun i => hTower.regularMem i.1
      evaluate3 := fun i => hTower.evaluate3 i.1
      frame := fun i => hTower.frame i.1 }
  have hParMem2 : ∀ β : D.toSkeleton.ComponentPlace, (M.exists_conjugating D sp p).par β ∈ (M.exists_conjugating D sp p).CoordPolynomial β ∧
      β.2.order3 ((M.exists_conjugating D sp p).red β.1 ((M.exists_conjugating D sp p).par β)) = 1 ∧
      (β ∈ D.toSkeleton.nodeSupport2 → ∃ c, c ≠ 0 ∧ b.1 c < 1 ∧
        (M.exists_conjugating D sp p).par β * (M.exists_conjugating D sp p).par (D.toSkeleton.other4 β) = algebraMap Ω F c) := by
    intro β
    by_cases hj : (S.other4 (S.includeComplementPlace T β)).1 ∈ T
    · have hf : S.includeComplementPlace T (D.other4 β) = S.proximity2 (S.includeComplementPlace T β) := (D.spec β).trans (next_of_partner_mem hj)
      have hη := mem_nodes_of_partner_mem (η := S.includeComplementPlace T β) β.1.2 hj
      obtain ⟨⟨hs1, hParLe, hParMem3⟩, -⟩ := hp _ hη hj
      have hValLe : M.v (S.proximity2 (S.includeComplementPlace T β)).1 (p (S.includeComplementPlace T β)) ≤ 1 := by
        by_cases hJ : S.proximity2 (S.includeComplementPlace T β) = S.includeComplementPlace T β
        · rw [hJ, hParLe]
        · obtain ⟨c, hc, -, hc1, -⟩ := hfv _ hη hj hJ
          rw [hc]; exact hc1.le
      rw [hParEq2 β hj]
      refine ⟨⟨fun x hx => hs1 x (((hSplit2 p β x).trans (iff_of_eq (if_pos hj))).mp hx), hParLe.le, ?_⟩, hParMem3, ?_⟩
      · change M.v (S.includeComplementPlace T (D.other4 β)).1 (p (S.includeComplementPlace T β)) ≤ 1
        rw [hf]; exact hValLe
      · intro hb
        obtain ⟨c, -, hc0, hc1, -, hpc⟩ := hfv _ hη hj ((hParEq β hj).mp hb)
        have hj2 : (S.other4 (S.includeComplementPlace T (D.other4 β))).1 ∈ T := by rw [hf, partner_sibling_fst_eq]; exact hj
        refine ⟨c, hc0, hc1, ?_⟩
        change p (S.includeComplementPlace T β) * (M.exists_conjugating D sp p).par (D.other4 β) = _
        rw [hParEq2 _ hj2, hf]
        exact hpc
    · have hf : S.includeComplementPlace T (D.other4 β) = S.other4 (S.includeComplementPlace T β) := (D.spec β).trans (next_of_partner_not_mem hj)
      obtain ⟨⟨hs1, hParLe, hParMem3⟩, hNorm, hPar⟩ := hM.par (S.includeComplementPlace T β)
      rw [hParNotMem β hj]
      refine ⟨⟨fun x hx => hs1 x (((hSplit2 p β x).trans (iff_of_eq (if_neg hj))).mp hx), hParLe, ?_⟩, hNorm, ?_⟩
      · change M.v (S.includeComplementPlace T (D.other4 β)).1 (M.par (S.includeComplementPlace T β)) ≤ 1
        rw [hf]; exact hParMem3
      · intro hb
        obtain ⟨c, hc0, hc1, hpc⟩ := hPar ((hBranchIff β hj).mp hb)
        have hj2 : (S.other4 (S.includeComplementPlace T (D.other4 β))).1 ∉ T := by rw [hf, S.mapEq]; exact β.1.2
        refine ⟨c, hc0, hc1, ?_⟩
        change M.par (S.includeComplementPlace T β) * (M.exists_conjugating D sp p).par (D.other4 β) = _
        rw [hParNotMem _ hj2, hf]
        exact hpc
  refine ⟨D.toSkeleton, M.exists_conjugating D sp p, e, ⟨hTowerSpec, hLocal, hParMem2, hPar2⟩, ?_, ?_, fun β => D.spec β, ?_⟩
  · intro i
    constructor
    · intro h; exact ⟨⟨i, h⟩, rfl⟩
    · rintro ⟨i', rfl⟩; exact i'.2
  · show Fintype.card {i // i ∉ T} + T.ncard = Fintype.card S.ι
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Set.ncard_add_ncard_compl T, add_comm]
    congr 1
  · intro β hb
    change size2 (M.v (S.includeComplementPlace T (D.other4 β)).1 ((M.exists_conjugating D sp p).par β)) =
      if (S.other4 (S.includeComplementPlace T β)).1 ∈ T then M.branchLengthPairSum (S.includeComplementPlace T β) else M.branchLength (S.includeComplementPlace T β)
    by_cases hj : (S.other4 (S.includeComplementPlace T β)).1 ∈ T
    · have hf : S.includeComplementPlace T (D.other4 β) = S.proximity2 (S.includeComplementPlace T β) := (D.spec β).trans (next_of_partner_mem hj)
      have hη := mem_nodes_of_partner_mem (η := S.includeComplementPlace T β) β.1.2 hj
      obtain ⟨c, hc, -, -, hlg, -⟩ := hfv _ hη hj ((hParEq β hj).mp hb)
      rw [if_pos hj, hf, hParEq2 β hj, hc, hlg]
    · have hf : S.includeComplementPlace T (D.other4 β) = S.other4 (S.includeComplementPlace T β) := (D.spec β).trans (next_of_partner_not_mem hj)
      rw [if_neg hj, hf, hParNotMem β hj]
      rfl

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
