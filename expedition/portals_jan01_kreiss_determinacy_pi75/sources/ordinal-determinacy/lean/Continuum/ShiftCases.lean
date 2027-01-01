import Continuum.ShiftPaths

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

theorem select_zero (m : ModelsZF M) :
    Select φ M H (0 : Ord).toZFSet P R t K D ↔
      Long.startAt φ M K ∧ Seed.Chosen M P R t K D := by
  rw [select_iff m (by rw [Ordinal.toZFSet_zero]; exact m.empty)]
  constructor
  · rintro (⟨_,u⟩|⟨l,_⟩|⟨j,w⟩)
    · exact u
    · exact (lt_irrefl _ l.pos).elim
    exact (w.bounds.1.not_ge zero_le).elim
  exact fun u => .inl ⟨rfl,u⟩

theorem select_limit (m : ModelsZF M) (l : ι₀ ∈ M) (h : IsSuccLimit i) :
    Select φ M H ι₀ P R t K D ↔
      Stages.StepOrdinal M H ι₀ P R t K ∧ Seed.Chosen M P R t K D := by
  rw [select_iff m l]
  constructor
  · rintro (⟨u,_⟩|⟨_,v⟩|⟨j,w⟩)
    · exact (h.pos.ne' u).elim
    · exact v
    exact (w.bounds.2.not_gt (h.succ_lt (h.succ_lt (h.succ_lt w.bounds.1)))).elim
  exact fun u => .inr (.inl ⟨h,u⟩)

theorem select_first (c : Background M S i) (r : Table M S i H) (e : 3*j+1 = i) :
    Select φ M H ι₀ P R t K D ↔
      K = (S (3*j)).δ.toZFSet ∧ Seed.Chosen M P R t K D := by
  subst i
  have a : 3*j+1 < 3*j+1+1 := lt_succ _
  have b : 3*j+1+1 < 3*j+1+1+1 := lt_succ _
  rw [in_window c.model c.height (lt_succ _) (a.trans b).le,Path,Moves,step_ordinal]
  simp only [Ordinal.toZFSet_injective.eq_iff, a.ne,(a.trans b).ne,true_and,false_and,
    or_false,over_iff c r (lt_succ _)]

theorem select_second (c : Background M S i) (r : Table M S i H) (e : 3*j+1+1 = i) :
    Select φ M H ι₀ P R t K D ↔
      K = (S (3*j)).γ.toZFSet ∧
      D = (flag (Diagram.Bit M ι₁) (S (3*j+1)).δ).toZFSet := by
  subst i
  have a : 3*j+1 < 3*j+1+1 := lt_succ _
  have b : 3*j+1+1 < 3*j+1+1+1 := lt_succ _
  rw [in_window c.model c.height ((lt_succ _).trans a) b.le,Path,Moves,step_ordinal]
  simp only [Ordinal.toZFSet_injective.eq_iff,a.ne',b.ne,true_and,false_and,
    or_false,false_or,over_iff c r ((lt_succ _).trans a),over_iff c r a,tag_iff]

theorem select_third (c : Background M S i) (r : Table M S i H) (e : 3*j+1+1+1 = i) :
    Select φ M H ι₀ P R t K D ↔
      K = (S (3*j+1)).δ.toZFSet ∧ Seed.Chosen M P R t K D := by
  subst i
  have a : 3*j+1 < 3*j+1+1 := lt_succ _
  have b : 3*j+1+1 < 3*j+1+1+1 := lt_succ _
  rw [in_window c.model c.height ((lt_succ _).trans (a.trans b)) le_rfl,Path,Moves,step_ordinal]
  simp only [Ordinal.toZFSet_injective.eq_iff,(a.trans b).ne',b.ne',true_and,false_and,
    false_or,over_iff c r (a.trans b)]

end
end CanonicalContinuum.Flat.Shift
