import Continuum.ShiftSelect

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Recurrence
variable {M H G F N V D x y z a b u I J K : Z}
    {i j k γ δ ε α β : Ord} {ι : Type}
local notation "ι₀" => i.toZFSet
local notation "ι₁" => j.toZFSet
open UniversalDet.Stages (Series Data Background Table Over over_iff)
variable {S : Series} {φ : Form (Fin 1)} {P R Y t : Z}

def Path (M H I P R t K D : Z) (b : Ord) :=
  Moves M H I P R t K D b.toZFSet (3*b).toZFSet (3*b+1).toZFSet (3*b+1+1).toZFSet

theorem select_iff (m : ModelsZF M) (l : ι₀ ∈ M) :
    Select φ M H ι₀ P R t K D ↔
      (i = 0 ∧ Long.startAt φ M K ∧ Seed.Chosen M P R t K D) ∨
      (IsSuccLimit i ∧ Stages.StepOrdinal M H ι₀ P R t K ∧ Seed.Chosen M P R t K D) ∨
      ∃ b : Ord, Path M H ι₀ P R t K D b := by
  rw [Select,Stages.vacant_iff,Limit.noLast_iff]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨b,bm,x,xm,y,_,z,_,u,v,w,g⟩
    obtain ⟨a,rfl,rfl⟩ := (scale_iff m bm xm).mp u
    obtain rfl := step_ordinal.mp v
    obtain rfl := step_ordinal.mp w
    exact ⟨a,g⟩
  rintro ⟨b,v⟩
  have h : 3*b < i := by
    rcases v with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    · rw [Ordinal.toZFSet_injective e]; exact lt_succ _
    · rw [Ordinal.toZFSet_injective e]; exact (lt_succ _).trans (lt_succ _)
    rw [Ordinal.toZFSet_injective (step_ordinal.mp e)]
    exact ((lt_succ _).trans (lt_succ _)).trans (lt_succ _)
  have a := m.trans _ l (Ordinal.toZFSet_mem_toZFSet_iff.mpr ((scale_le _).trans_lt h))
  have u := scale_mem m a
  exact ⟨_,a,_,u,_,succ_mem m u,_,succ_mem m (succ_mem m u),
    (scale_iff m a u).mpr ⟨b,rfl,rfl⟩,step_ordinal.mpr rfl,step_ordinal.mpr rfl,v⟩

theorem Path.bounds (h : Path M H ι₀ P R t K D j) :
    3*j < i ∧ i ≤ 3*j+1+1+1 := by
  rcases h with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
  · rw [Ordinal.toZFSet_injective e]
    exact ⟨lt_succ _,(lt_succ _).le.trans (lt_succ _).le⟩
  · rw [Ordinal.toZFSet_injective e]
    exact ⟨(lt_succ _).trans (lt_succ _),(lt_succ _).le⟩
  rw [Ordinal.toZFSet_injective (step_ordinal.mp e)]
  exact ⟨((lt_succ _).trans (lt_succ _)).trans (lt_succ _),le_rfl⟩

theorem window_unique (lo : 3*j < i) (hi : i ≤ 3*j+1+1+1)
    (lo' : 3*k < i) (hi' : i ≤ 3*k+1+1+1) : k = j := by
  rcases lt_trichotomy k j with h|e|h
  · rw [← next_block] at hi'
    exact (lo.not_ge (hi'.trans (mul_le_mul_right (succ_le_iff.mpr h) _))).elim
  · exact e
  rw [← next_block] at hi
  exact (lo'.not_ge (hi.trans (mul_le_mul_right (succ_le_iff.mpr h) _))).elim

theorem in_window (m : ModelsZF M) (l : ι₀ ∈ M) (lo : 3*j < i) (hi : i ≤ 3*j+1+1+1) :
    Select φ M H ι₀ P R t K D ↔ Path M H ι₀ P R t K D j := by
  rw [select_iff m l]
  constructor
  · rintro (⟨rfl,_⟩|⟨lim,_⟩|⟨k,v⟩)
    · exact (lo.not_ge zero_le).elim
    · exact (hi.not_gt (lim.succ_lt (lim.succ_lt (lim.succ_lt lo)))).elim
    have h := v.bounds
    rwa [← window_unique lo hi h.1 h.2]
  exact fun v => .inr (.inr ⟨_,v⟩)

end
end CanonicalContinuum.Flat.Shift
