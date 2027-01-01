import Erdos1183.CleanTrail

/-!
Live positions have a fixed small total budget. Each late ignored site
is witnessed by a scheduled admission at a definite late height.
-/
namespace Erdos1183.Near.Schedule
open Finset
open scoped Classical
noncomputable section

variable {s i t n j : ℕ} {R : ℝ} {ι : Type*} {κ : ℕ → ℕ → Type*}
  {p : Epoch s κ}

theorem Epoch.live_charge (p : Epoch s κ) (i t n : ℕ) (R : ℝ) :
    liveCost (p.span i R t n) ≤ (i+live i+1-t)*trigger R i := by
  induction n generalizing t with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [span,liveCost]
    have hh := ih (t+1)
    by_cases he : t ≤ i + live i
    · have hb : (p.step i R t).liveCost = trigger R i := by simp [Step.liveCost,step,he]
      rw [hb,show i+live i+1-t = (i+live i+1-(t+1))+1 by omega,Nat.succ_mul,add_comm]
      exact Nat.add_le_add_right hh _
    · have hb : (p.step i R t).liveCost = 0 := by simp [Step.liveCost,step,he]
      rw [hb,zero_add]
      exact hh.trans (Nat.mul_le_mul_right _ (by omega))

theorem late_witness {j : Fin s} {k : ℕ} {L : List (Step s)}
    (hj : j ∈ lateUnion k L) :
    ∃ g ∈ L, g.live ≠ true ∧ j ∈ g.masks.through k := by
  induction L with
  | nil => simp [lateUnion] at hj
  | cons g gs ih =>
    rw [lateUnion,mem_union] at hj
    rcases hj with he|he
    · by_cases hh : g.live = true
      · simp [Step.late,hh] at he
      exact ⟨g,List.mem_cons_self,hh,by simpa [Step.late,hh] using he⟩
    obtain ⟨u,hu,he⟩ := ih he
    exact ⟨u,List.mem_cons_of_mem _ hu,he⟩

namespace Event
variable (r : Event s ι κ)

def times := Ioc (r.i+Schedule.live r.i) r.t

theorem live_cost (x : ι → Bool) :
    liveCost (r.moves x) ≤ Schedule.live r.i * trigger r.R r.i := by
  have he := (r.sample x).live_charge r.i (r.i+1) r.age r.R
  rw [show r.i+Schedule.live r.i+1-(r.i+1) = Schedule.live r.i by omega] at he
  exact he

theorem late {x : ι → Bool} {j : Fin s} (hj : j ∈ lateUnion (group r.i) (r.moves x)) :
    ∃ t ∈ r.times, j ∈ ((r.sample x).masks t).through (group r.i) := by
  obtain ⟨g,hg,hn,hj⟩ := late_witness hj
  obtain ⟨t,ht,hu,rfl⟩ := Epoch.in_span hg
  have hh : r.i+Schedule.live r.i < t := lt_of_not_ge fun he => hn (decide_eq_true he)
  have he := r.lower
  unfold age at hu
  exact ⟨t,mem_Ioc.mpr ⟨hh,by omega⟩,hj⟩

end Event
end
end Erdos1183.Near.Schedule
