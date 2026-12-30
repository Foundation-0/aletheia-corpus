module

public import AbcConjecture.Foundations.Places.ModelTags.Laws

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace AbcFoundations

variable {N : Type} [Alphabet N] {Q : LeveledPartitionParty N → Prop} {J f : SysFun N} {Δ : ℕ → SysFun N} {ρ κ ρ' κ' : Type}

structure PartitionTag (Q : LeveledPartitionParty N → Prop) where
  x : LeveledPartitionParty N
  mem : Q x
  β : ℝ

namespace PartitionTag
instance : Preorder (PartitionTag Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def sh (ϑ : ℝ) (l : PartitionTag Q) : PartitionTag Q := ⟨l.x, l.mem, l.β + ϑ⟩
def sys (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q) : Sys N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def rank (f : SysFun N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q) : ℝ :=
  f ((sys v l).win φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem rank_eq [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q) :
    rank f φ v l = f ((sys v l).win φ) + Fintype.card ρ * φ := by
  unfold rank
  congr!

variable (hz : Q LeveledPartitionParty.zero) (h : Laws Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem valid_window_sys [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q) : ((sys v l).win φ).Valid Q :=
  Sys.valid_window hz (fun i => (l i).mem) φ
include h

theorem diag_zero [DecidableEq ρ] (φ : ℝ) :
    f (Sys.diag (fun _ : ρ => LeveledPartitionParty.zero) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  simp [h.diag _ _ fun _ => hz]

theorem r_empty (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q) : rank f φ v l = 0 := by
  classical
  have hd : (Sys.diag (fun _ : ρ => LeveledPartitionParty.zero) fun _ => -φ).Valid Q := Sys.valid_diag (fun _ => hz) _
  rw [rank_eq, ← h.eq_of_equiv (valid_window_sys hz φ v l) hd (.refl _)
    (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, diag_zero hz h, neg_add_cancel]

theorem r_window {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q) :
    rank f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => sh (-φ) ⟨LeveledPartitionParty.zero, hz, 0⟩) =
      rank f φ v l + Fintype.card ρ * (φ' - φ) := by
  rw [rank_eq, rank_eq, le_antisymm
    (h.le_of_cols (valid_window_sys hz φ v l) (valid_window_sys hz φ' _ _) (.refl _) (Sum.elim id .inr) ?_ ?_ ?_)
    (h.le_of_cols (valid_window_sys hz φ' _ _) (valid_window_sys hz φ v l) (.refl _) .inl ?_ ?_ ?_)]
  · ring
  · rintro j ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> simp [Sys.win, sys, sh, hφ]
  · rintro j (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> simp [Sys.win, sys, sh]

theorem r_shift (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q) :
    rank f (φ - ϑ) v (fun i => sh ϑ (l i)) = rank f φ v l := by
  classical
  have e : (sys v fun i => sh ϑ (l i)).win (φ - ϑ) =
      ((sys v l).win φ).withβ fun i => ((sys v l).win φ).β i + ϑ := by
    simp only [Sys.win, Sys.withβ, sys, sh]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · simp [neg_add_eq_sub]
  rw [rank_eq, rank_eq, e, h.raise _ _ (valid_window_sys hz φ v l)]
  ring

theorem window_block_eq_block_window [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → PartitionTag Q) :
    (((sys v l).win φ).block (fromCols w 0) ((sys v' l').win φ)).Valid Q ∧
    f ((sys (fromBlocks v w 0 v') (Sum.elim l l')).win φ) =
      f (((sys v l).win φ).block (fromCols w 0) ((sys v' l').win φ)) := by
  have hb : (((sys v l).win φ).block (fromCols w 0) ((sys v' l').win φ)).Valid Q :=
    (valid_window_sys hz φ v l).block (valid_window_sys hz φ v' l').1 fun j =>
      ⟨.inr j, fun j' => by simp [Sys.win, one_apply], fun _ => rfl⟩
  refine ⟨hb, h.eq_of_equiv hb (valid_window_sys hz φ _ _) (.refl _) (Equiv.sumSumSumComm _ _ _ _) ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | (i | i)) <;> simp [Sys.win, Sys.block, sys, one_apply]
  · rintro ((i | i) | (i | i)) <;> rfl
  · rintro ((i | i) | (i | i)) <;> rfl

theorem r_fromBlocks (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → PartitionTag Q) :
    rank f φ (fromBlocks v 0 0 v') (Sum.elim l l') = rank f φ v l + rank f φ v' l' := by
  classical
  have e := h.add _ _ (valid_window_sys hz φ v l) (valid_window_sys hz φ v' l')
  rw [rank_eq, rank_eq, rank_eq, (window_block_eq_block_window hz h φ v l 0 v' l').2, fromCols_zero, ← Sys.sum, e]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

theorem r_triangular (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → PartitionTag Q) : rank f φ v l + rank f φ v' l' ≤ rank f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, e⟩ := window_block_eq_block_window hz h φ v l w v' l'
  have := h.tri _ _ _ (valid_window_sys hz φ v l) (valid_window_sys hz φ v' l') hb
  rw [h.add _ _ (valid_window_sys hz φ v l) (valid_window_sys hz φ v' l')] at this
  rw [rank_eq, rank_eq, rank_eq, e, Fintype.card_sum, Nat.cast_add]
  linarith

theorem r_mul_right (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q) (q : Matrix κ κ' ℤ) (l' : κ' → PartitionTag Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : rank f φ (v * q) l' ≤ rank f φ v l := by
  classical
  rw [rank_eq, rank_eq, add_le_add_iff_right]
  refine h.mono _ _ 1 1 (fromBlocks q 0 0 1) (valid_window_sys hz φ v l) (valid_window_sys hz φ _ l') (by simp) (by simp) ?_ ?_
  · simp [Sys.win, sys, fromCols_mul_fromBlocks]
  · rintro (i | i) (i' | i') hi
    · exact ⟨(hq i i' hi).1.symm, (hq i i' hi).2⟩
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact ⟨rfl, le_rfl⟩

theorem r_mul_left (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → PartitionTag Q) :
    rank f φ (p * v) l ≤ rank f φ v l := by
  classical
  have hd : (Sys.diag (fun _ : ρ => LeveledPartitionParty.zero) fun _ => -φ).Valid Q := Sys.valid_diag (fun _ => hz) _
  have hd' : (Sys.diag (fun _ : ρ' => LeveledPartitionParty.zero) fun _ => -φ).Valid Q := Sys.valid_diag (fun _ => hz) _
  have hb := hd.block (u := fromCols v 0) (valid_window_sys hz φ (p * v) l).1 fun j =>
    ⟨.inr j, fun j' => by simp [Sys.win, one_apply], fun _ => rfl⟩
  have h₁ := h.tri _ _ _ hd (valid_window_sys hz φ (p * v) l) hb
  have h₂ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (-p) (fromCols 0 1)) ((valid_window_sys hz φ v l).sum hd') hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
    (by
      simp only [Sys.block, Sys.sum, Sys.diag, Sys.win, sys, fromBlocks_multiply, mul_fromCols, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      ext (j | j) (i | i | i) <;> simp)
    (by rintro ((i | i) | i) (i' | i' | i') <;>
      simp +contextual [Sys.block, Sys.sum, Sys.diag, Sys.win, sys, one_apply])
  rw [h.add _ _ hd (valid_window_sys hz φ _ l), diag_zero hz h] at h₁
  rw [h.add _ _ (valid_window_sys hz φ v l) hd', diag_zero hz h] at h₂
  rw [rank_eq, rank_eq]
  linarith

theorem rank_one (φ : ℝ) (l : PartitionTag Q) :
    rank f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (Sys.pair l.x LeveledPartitionParty.zero (-φ - l.β)) - (-φ - l.β) := by
  rw [rank_eq, ← h.eq_of_equiv (valid_window_sys hz φ _ fun _ => l) (Sys.valid_two l.mem hz l.β (-φ)) (.refl _)
    Equiv.boolEquivPUnitSumPUnit, h.two_eq_pair l.mem hz]
  · simp; ring
  · rintro _ (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
end PartitionTag

theorem Laws.le_pair (h : Laws Q f) {x x' : LeveledPartitionParty N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (Sys.pair x x' ϑ) := by
  have e := h.diag (fun _ : Unit => x') (fun _ => ϑ) fun _ => hx'
  rw [Fintype.sum_unique] at e
  exact e.ge.trans (h.le_of_cols (Sys.valid_two hx hx' 0 ϑ) (Sys.valid_diag (fun _ => hx') _) (.refl _)
    (fun _ => true) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

variable [DecidableEq N]
theorem Under.r_tendsto_zero (hQ : IsLeveledPartitionClass Q) (h : IsModel Q J Δ) (hf : Under Q J f) (l : PartitionTag Q) :
    Tendsto (fun φ => PartitionTag.rank f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  refine Tendsto.congr (fun φ => (PartitionTag.rank_one hQ.zero hf.laws φ l).symm) ?_
  refine squeeze_zero (fun φ => sub_nonneg.2 (hf.laws.le_pair l.mem hQ.zero _))
    (fun φ => (hf.pair_zero_le hQ h l.mem _).1) ((tendsto_normalExcess _).comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop

def Under.tagSys (hQ : IsLeveledPartitionClass Q) (h : IsModel Q J Δ) (hf : Under Q J f) : TagSys (PartitionTag Q) where
  o := ⟨LeveledPartitionParty.zero, hQ.zero, 0⟩
  sh := PartitionTag.sh
  sh_mono _ _ _ h := ⟨h.1, add_le_add_left h.2 _⟩
  sh_add _ _ _ := ⟨⟨rfl, (add_assoc _ _ _).le⟩, rfl, (add_assoc _ _ _).ge⟩
  sh_zero _ := ⟨rfl, (add_zero _).le⟩
  le_sh _ h _ := ⟨rfl, le_add_of_nonneg_right h⟩
  r := PartitionTag.rank f
  r_empty φ := PartitionTag.r_empty hQ.zero hf.laws φ
  r_window _ _ hφ := PartitionTag.r_window hQ.zero hf.laws hφ
  r_shift φ ϑ := PartitionTag.r_shift hQ.zero hf.laws φ ϑ
  r_fromBlocks φ := PartitionTag.r_fromBlocks hQ.zero hf.laws φ
  r_mul_right φ := PartitionTag.r_mul_right hQ.zero hf.laws φ
  r_mul_left φ := PartitionTag.r_mul_left hQ.zero hf.laws φ
  r_triangular φ := PartitionTag.r_triangular hQ.zero hf.laws φ
  r_tendsto_zero := hf.r_tendsto_zero hQ h

end AbcFoundations
