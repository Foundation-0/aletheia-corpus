import Continuum.ShiftBlocks

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Recurrence
variable {M H G F N V D x y z a b u I J K : Z}
    {i j k γ δ ε α β : Ord} {ι : Type}
local notation "ι₀" => i.toZFSet
local notation "ι₁" => j.toZFSet

theorem scale_le (i : Ord) : i ≤ 3 * i := by
  apply le_mul_of_one_le_left zero_le
  exact (show (0:Ord) + 1 ≤ 3 from succ_le_iff.mpr (pos_iff_ne_zero.mpr (NeZero.ne 3))) |>.trans' (by rw [zero_add])

theorem fixed (l : IsSuccLimit i) : 3 * i = i := by
  suffices upper : ∀ j : Ord, IsSuccLimit j → 3 * j ≤ j from le_antisymm (upper i l) (scale_le _)
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro h
    have below : ∀ k : Ord, k < j → 3 * k < j := by
      intro k
      induction k using Ordinal.limitRecOn with
      | zero => simp
      | add_one k rec =>
        intro r
        rw [next_block]
        exact h.succ_lt (h.succ_lt (h.succ_lt (rec ((lt_succ k).trans r))))
      | limit k l _ =>
        intro r
        exact (ih _ r l).trans_lt r
    by_contra! r
    obtain ⟨k,b,f⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit h).mp r
    exact (below k b).not_ge f.le

theorem succ_mem (m : ModelsZF M) (h : ι₀ ∈ M) : (i+1).toZFSet ∈ M := by
  rw [Ordinal.toZFSet_add_one]
  exact m.adjoin h h

theorem scale_mem (m : ModelsZF M) (h : ι₀ ∈ M) : (3*i).toZFSet ∈ M := by
  induction i using Ordinal.limitRecOn with
  | zero => rwa [mul_zero]
  | add_one i ih =>
    rw [next_block]
    exact succ_mem m (succ_mem m (succ_mem m
      (ih (m.trans _ h (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ _))))))
  | limit i l _ => rwa [fixed l]

def Step (x y : Z) := x ∈ y ∧ (∀ z ∈ x, z ∈ y) ∧ (∀ z ∈ y, z ∈ x ∨ z = x)

theorem step_iff : Step x y ↔ y = insert x x := by
  constructor
  · intro h
    ext z
    rw [mem_insert_iff]
    exact ⟨fun v => (h.2.2 z v).symm,fun v => v.elim (fun e => e.symm ▸ h.1) (h.2.1 z)⟩
  · rintro rfl
    exact ⟨mem_insert_iff.mpr (.inl rfl),fun _ e => mem_insert_of_mem _ e,fun _ h => (mem_insert_iff.mp h).symm⟩

theorem step_ordinal : Step ι₀ y ↔ y = (i+1).toZFSet := by rw [step_iff,Ordinal.toZFSet_add_one]

def tripleRule : Recurrence.Rule := fun M _ i H y =>
  ((Stages.Vacant i ∨ Limit.NoLast i) ∧ y = i) ∨
  ∃ j ∈ i, Stages.Last i j ∧ ∃ x ∈ M, pair j x ∈ H ∧
    ∃ a ∈ M, ∃ b ∈ M, Step x a ∧ Step a b ∧ Step b y

theorem triple_code : Recurrence.Code tripleRule := by
  intro ι z i h y
  unfold tripleRule Stages.Vacant Limit.NoLast Stages.Last Step
  firstOrder

end
end CanonicalContinuum.Flat.Shift
