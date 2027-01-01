import Goldberg.Agreement

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def slot (D A K S H O i x : Z) :=
  if item D i = natZ 0 then ev (ev O x) (width D i)
  else if width D (width D i) ∈ i then mark D A K S H (width D i) x else ∅

theorem observed (m : ModelsZF D) (h : i ∈ omegaZ) :
    slot D A K S H O (num D i (natZ 0)) x = ev (ev O x) i := by
  obtain ⟨a,b⟩ := Heights.decodes m h (natZ_in_omega 0)
  simp only [slot,item,width,a,b,ite_eq_left (natZ_in_omega _),ite_eq_left h,ite_true]

def tagMark (D i : Z) := num D i (insert (width D i) (width D i))

theorem tag_in (m : ModelsZF D) (h : i ∈ omegaZ) : tagMark D i ∈ omegaZ := by
  have v := width_nat D i
  obtain ⟨n,b⟩ := omegaZ_cases v
  unfold tagMark
  rw [← b,← natZ_step]
  exact num_mem m h (natZ_in_omega _)

theorem scored (m : ModelsZF D) (h : i ∈ omegaZ) :
    slot D A K S H O (tagMark D i) x = mark D A K S H i x := by
  have u := width_nat D i
  obtain ⟨n,b⟩ := omegaZ_cases u
  have v : insert (width D i) (width D i) ∈ omegaZ := by
    rw [← b,← natZ_step]
    exact natZ_in_omega _
  obtain ⟨f,g⟩ := Heights.decodes m h v
  have p : width D i ∈ tagMark D i := by
    unfold tagMark
    rw [← b,← natZ_step]
    obtain ⟨k,rfl⟩ := omegaZ_cases h
    rw [num_eq m,natZ_lt]
    exact Nat.lt_of_succ_le (Nat.right_le_pair k _)
  have r : insert (width D i) (width D i) ≠ natZ 0 := by
    intro t
    have e : width D i ∈ natZ 0 := t ▸ mem_insert _ _
    simp [natZ] at e
  unfold slot item width
  simp only [tagMark,g,f,ite_eq_left h,ite_eq_left v,ite_eq_right r]
  exact ite_eq_left p

theorem slot_fn (m : ModelsZF D) (d : K ∈ D) (a : A ∈ D) (s : S ∈ D) (o : O ∈ D) :
    Fn D fun v => slot D A K S (left v) O (left (right v)) (right (right v)) := by
  have q := table_mem m
  have w := m.omega_mem
  have z := natZ_mem m 0
  have y := m.empty
  have f : Fn D (width D) := by unfold width Heights.fst num; model
  have g : Fn D (item D) := by unfold item Heights.snd num; model
  have r : Fn D (viewAt D S) := by unfold viewAt; model
  have t : Fn D left := by unfold left; model
  have j : Fn D right := by unfold right; model
  have c := cantor_mem m
  have u := sequences_in m d
  have r' := line_fn m d
  unfold slot mark valueAt gameRank desk number plug
  repeat' first | apply score_term m a | apply score_term m u | apply (gaps_fn m a).use | modelStep

end
end VerificationMaster.Goldberg
