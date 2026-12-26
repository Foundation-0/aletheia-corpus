/- Reading edition
Introduces level points carrying a path and a real height, defines a shifted rank cost of
integer matrices, and proves subadditivity, block triangular, multiplication and vanishing
limit properties feeding an abstract rank structure.
-/

module
public import P.Auxiliary.S.SchemeComparisonAndShiftedUnitLimits

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory

variable {N : Type} [SizedIndex N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N} {ρ κ ρ' κ' : Type}

structure LevelPoint (Q : PartitionPath N → Prop) where
  x : PartitionPath N
  mem : Q x
  β : ℝ

namespace LevelPoint
instance : Preorder (LevelPoint Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def shift2 (ϑ : ℝ) (l : LevelPoint Q) : LevelPoint Q := ⟨l.x, l.mem, l.β + ϑ⟩
def rankStructure (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) : PathScheme N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def shiftedUnitCost (f : Functional N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) : ℝ :=
  f ((rankStructure v l).joinShiftedUnit φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem cost_eq [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) :
    shiftedUnitCost f φ v l = f ((rankStructure v l).joinShiftedUnit φ) + Fintype.card ρ * φ := by
  unfold shiftedUnitCost; congr!

variable (hz : Q PartitionPath.zeroPath) (h : IsAdmissibleFunctional Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem admissible_append_identity [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) : ((rankStructure v l).joinShiftedUnit φ).IsStandard Q :=
  PathScheme.admissible_append_identity hz (fun i => (l i).mem) φ
include h

theorem value_neg_diagonal [DecidableEq ρ] (φ : ℝ) :
    f (PathScheme.diagonal (fun _ : ρ => PartitionPath.zeroPath) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  rw [h.diag _ _ fun _ => hz]; simp

theorem rank_empty_columns (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) : shiftedUnitCost f φ v l = 0 := by
  classical
  rw [cost_eq, ← h.height_eq_of_reindex (admissible_append_identity hz φ v l) (PathScheme.isStandard_diagonal (fun _ => hz) fun _ : ρ => -φ)
    (Equiv.refl ρ) (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl),
    value_neg_diagonal hz h]
  ring

theorem rank_append_shifted_identity {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) :
    shiftedUnitCost f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => shift2 (-φ) ⟨PartitionPath.zeroPath, hz, 0⟩) =
      shiftedUnitCost f φ v l + Fintype.card ρ * (φ' - φ) := by
  have hs := admissible_append_identity hz φ v l
  have hs' := admissible_append_identity hz φ' (fromCols v (1 : Matrix ρ ρ ℤ))
    (Sum.elim l fun _ => shift2 (-φ) ⟨PartitionPath.zeroPath, hz, 0⟩)
  have h₁ := h.height_le_of_column_map hs' hs (Equiv.refl ρ) Sum.inl (fun _ i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> simp [PathScheme.joinShiftedUnit, rankStructure, shift2])
  have h₂ := h.height_le_of_column_map hs hs' (Equiv.refl ρ) (Sum.elim id Sum.inr)
    (fun _ i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> simp [PathScheme.joinShiftedUnit, rankStructure, shift2, hφ])
  rw [cost_eq, cost_eq, le_antisymm h₂ h₁]; ring

theorem rank_sub_shift (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) :
    shiftedUnitCost f (φ - ϑ) v (fun i => shift2 ϑ (l i)) = shiftedUnitCost f φ v l := by
  classical
  have e : (rankStructure v fun i => shift2 ϑ (l i)).joinShiftedUnit (φ - ϑ) =
      ((rankStructure v l).joinShiftedUnit φ).withShifts fun i => ((rankStructure v l).joinShiftedUnit φ).β i + ϑ := by
    simp only [PathScheme.joinShiftedUnit, rankStructure, shift2, PathScheme.withShifts, PathScheme.mk.injEq, true_and]
    funext i
    rcases i with i | i <;> simp
    ring
  rw [cost_eq, cost_eq, e, h.raise _ ϑ (admissible_append_identity hz φ v l)]; ring

theorem admissible_and_value_fromBlocks [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → LevelPoint Q) :
    (((rankStructure v l).joinShiftedUnit φ).glueWith (fromCols w 0) ((rankStructure v' l').joinShiftedUnit φ)).IsStandard Q ∧
    f ((rankStructure (fromBlocks v w 0 v') (Sum.elim l l')).joinShiftedUnit φ) =
      f (((rankStructure v l).joinShiftedUnit φ).glueWith (fromCols w 0) ((rankStructure v' l').joinShiftedUnit φ)) := by
  have hb : (((rankStructure v l).joinShiftedUnit φ).glueWith (fromCols w 0) ((rankStructure v' l').joinShiftedUnit φ)).IsStandard Q :=
    (admissible_append_identity hz φ v l).glueWith (admissible_append_identity hz φ v' l').1
      fun j => ⟨Sum.inr j, fun j' => by simp [PathScheme.joinShiftedUnit, one_apply], fun k => by simp⟩
  refine ⟨hb, h.height_eq_of_reindex hb (admissible_append_identity hz φ _ _) (Equiv.refl _)
    (Equiv.sumSumSumComm κ κ' ρ ρ') ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | i | i) <;> simp [PathScheme.joinShiftedUnit, PathScheme.glueWith, rankStructure, one_apply]
  · rintro ((i | i) | i | i) <;> rfl
  · rintro ((i | i) | i | i) <;> rfl

theorem rank_blockDiagonal (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → LevelPoint Q) :
    shiftedUnitCost f φ (fromBlocks v 0 0 v') (Sum.elim l l') = shiftedUnitCost f φ v l + shiftedUnitCost f φ v' l' := by
  classical
  have ha := h.add _ _ (admissible_append_identity hz φ v l) (admissible_append_identity hz φ v' l')
  rw [PathScheme.directSum, ← fromCols_zero] at ha
  rw [cost_eq, cost_eq, cost_eq, (admissible_and_value_fromBlocks hz h φ v l 0 v' l').2, ha, Fintype.card_sum]
  push_cast
  ring

theorem add_rank_le_blockTriangular (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → LevelPoint Q) : shiftedUnitCost f φ v l + shiftedUnitCost f φ v' l' ≤ shiftedUnitCost f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, hw⟩ := admissible_and_value_fromBlocks hz h φ v l w v' l'
  have ht := (h.add _ _ (admissible_append_identity hz φ v l) (admissible_append_identity hz φ v' l')).symm.trans_le
    (h.sum_le_glue _ (fromCols w 0) _ (admissible_append_identity hz φ v l) (admissible_append_identity hz φ v' l') hb)
  rw [cost_eq, cost_eq, cost_eq, hw, Fintype.card_sum]
  push_cast
  linarith

theorem rank_mul_right_le (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) (q : Matrix κ κ' ℤ) (l' : κ' → LevelPoint Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : shiftedUnitCost f φ (v * q) l' ≤ shiftedUnitCost f φ v l := by
  classical
  have := h.mono ((rankStructure v l).joinShiftedUnit φ) ((rankStructure (v * q) l').joinShiftedUnit φ) 1 1 (fromBlocks q 0 0 1)
    (admissible_append_identity hz φ v l) (admissible_append_identity hz φ _ _) (one_mul 1) (one_mul 1)
    (by simp [PathScheme.joinShiftedUnit, rankStructure, fromCols_mul_fromBlocks]) ?_
  · rw [cost_eq, cost_eq]; linarith
  rintro (i | i) (i' | i') hNonzero
  · obtain ⟨hx, hβ⟩ := hq i i' hNonzero; exact ⟨hx.symm, hβ⟩
  · exact (hNonzero rfl).elim
  · exact (hNonzero rfl).elim
  · exact ⟨rfl, le_rfl⟩

theorem rank_mul_left_le (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → LevelPoint Q) :
    shiftedUnitCost f φ (p * v) l ≤ shiftedUnitCost f φ v l := by
  classical
  have hd := PathScheme.isStandard_diagonal (Q := Q) (fun _ : ρ' => hz) fun _ => -φ
  have hd₀ := PathScheme.isStandard_diagonal (Q := Q) (fun _ : ρ => hz) fun _ => -φ
  have hs := admissible_append_identity hz φ v l
  have hs' := admissible_append_identity hz φ (p * v) l
  have hb : ((PathScheme.diagonal (fun _ : ρ => PartitionPath.zeroPath) fun _ => -φ).glueWith (fromCols v 0)
      ((rankStructure (p * v) l).joinShiftedUnit φ)).IsStandard Q :=
    hd₀.glueWith hs'.1 fun j => ⟨Sum.inr j, fun j' => by simp [PathScheme.joinShiftedUnit, one_apply], fun k => by simp⟩
  have h₁ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromRows (fromCols 1 0) 0) (-p) (fromCols 0 1)) (hs.directSum hd) hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
  · have h₂ := h.sum_le_glue _ (fromCols v 0) _ hd₀ hs' hb
    rw [PathScheme.directSum] at h₁ h₂
    rw [← PathScheme.directSum, h.add _ _ hs hd, value_neg_diagonal hz h] at h₁
    rw [← PathScheme.directSum, h.add _ _ hd₀ hs', value_neg_diagonal hz h] at h₂
    rw [cost_eq, cost_eq]; linarith
  · simp only [PathScheme.directSum, PathScheme.glueWith, PathScheme.joinShiftedUnit, PathScheme.diagonal, rankStructure, fromBlocks_multiply]
    ext (j | j) (j' | j' | j') <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
  · rintro ((k | j) | k) (j' | k' | k') hNonzero
    all_goals first | exact ⟨rfl, le_rfl⟩ | exact (hNonzero rfl).elim | skip
    rcases eq_or_ne k k' with rfl | hk
    · exact ⟨rfl, le_rfl⟩
    · simp [one_apply_ne hk] at hNonzero

theorem cost_single_eq (φ : ℝ) (l : LevelPoint Q) :
    shiftedUnitCost f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (PathScheme.pairOfPaths l.x PartitionPath.zeroPath (-φ - l.β)) - (-φ - l.β) := by
  have e := h.height_eq_of_reindex (PathScheme.admissible_weighted_pair l.mem hz l.β (-φ))
    (admissible_append_identity hz φ (of fun _ _ : Unit => 1) fun _ => l) (Equiv.refl Unit)
    Equiv.boolEquivPUnitSumPUnit.symm (fun _ i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl) (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
  rw [cost_eq, e, h.weighted_pair_eq_tower_add l.mem hz]
  simp
  ring
end LevelPoint

theorem IsAdmissibleFunctional.le_value_tower (h : IsAdmissibleFunctional Q f) {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (PathScheme.pairOfPaths x x' ϑ) := by
  have hp : (PathScheme.pairOfPaths x x' ϑ).IsStandard Q :=
    ⟨fun b => by cases b <;> simpa [PathScheme.pairOfPaths], fun _ => ⟨true, fun _ => by simp [PathScheme.pairOfPaths]⟩⟩
  have := h.height_le_of_column_map hp (PathScheme.isStandard_diagonal (fun _ : Unit => hx') fun _ => ϑ) (Equiv.refl Unit)
    (fun _ => true)
    (fun _ _ => by simp [PathScheme.pairOfPaths, PathScheme.diagonal]) (fun _ => by simp [PathScheme.pairOfPaths, PathScheme.diagonal])
    (fun _ => by simp [PathScheme.pairOfPaths, PathScheme.diagonal])
  simpa [h.diag _ _ fun _ => hx'] using this

variable [DecidableEq N]
theorem NestedPowerBound.tendsto_unit_rank_atBot (hQ : ChainClosure Q) (h : IsPartitionModel Q J Δ) (hf : NestedPowerBound Q J f) (l : LevelPoint Q) :
    Tendsto (fun φ => LevelPoint.shiftedUnitCost f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  have hg : Tendsto (fun φ : ℝ => -φ - l.β) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-l.β) tendsto_neg_atBot_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_gaussianHinge_atTop l.x.norm).comp hg) (fun φ => ?_) (fun φ => ?_) <;>
    simp only [Function.comp_apply]
  · exact (sub_nonneg.2 (hf.additionLawsExistIff.le_value_tower l.mem hQ.zero _)).trans_eq
      (LevelPoint.cost_single_eq hQ.zero hf.additionLawsExistIff φ l).symm
  · exact (LevelPoint.cost_single_eq hQ.zero hf.additionLawsExistIff φ l).trans_le (NestedPowerBound.tower_zero_bounds hQ h hf l.mem _).1

def NestedPowerBound.toLevelChain (hQ : ChainClosure Q) (h : IsPartitionModel Q J Δ) (hf : NestedPowerBound Q J f) : ShiftData (LevelPoint Q) where
  o := ⟨PartitionPath.zeroPath, hQ.zero, 0⟩
  sh := LevelPoint.shift2
  shift_monotone _ _ _ h := by
    obtain ⟨h₁, h₂⟩ := h
    exact And.intro h₁ (by simp only [LevelPoint.shift2]; linarith)
  shift_shift_equiv_shift_add _ _ _ := ⟨And.intro rfl (add_assoc _ _ _).le, And.intro rfl (add_assoc _ _ _).ge⟩
  shift_zero_le _ := And.intro rfl (add_zero _).le
  le_shift_of_nonneg _ h _ := And.intro rfl (le_add_of_nonneg_right h)
  r := LevelPoint.shiftedUnitCost f
  rank_empty_columns φ := LevelPoint.rank_empty_columns hQ.zero hf.additionLawsExistIff φ
  rank_append_shifted_identity _ _ hφ := LevelPoint.rank_append_shifted_identity hQ.zero hf.additionLawsExistIff hφ
  rank_sub_shift φ ϑ := LevelPoint.rank_sub_shift hQ.zero hf.additionLawsExistIff φ ϑ
  rank_blockDiagonal φ := LevelPoint.rank_blockDiagonal hQ.zero hf.additionLawsExistIff φ
  rank_mul_right_le φ := LevelPoint.rank_mul_right_le hQ.zero hf.additionLawsExistIff φ
  rank_mul_left_le φ := LevelPoint.rank_mul_left_le hQ.zero hf.additionLawsExistIff φ
  add_rank_le_blockTriangular φ := LevelPoint.add_rank_le_blockTriangular hQ.zero hf.additionLawsExistIff φ
  tendsto_unit_rank_atBot := NestedPowerBound.tendsto_unit_rank_atBot hQ h hf

end AuxiliaryTheory
