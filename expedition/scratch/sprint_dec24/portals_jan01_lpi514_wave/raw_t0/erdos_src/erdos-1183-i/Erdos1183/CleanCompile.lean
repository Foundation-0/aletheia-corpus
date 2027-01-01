import Erdos1183.CleanEpochRead

/-!
Compile a row into one table-local test at every slot. Idle tests
always pass. The previous state and all eligibility conditions are
read before the table whose draw is being constrained.
-/
namespace Erdos1183.Near.Schedule.Epoch
open Finset
open scoped Classical
noncomputable section

variable {J t i s h d n : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*}
  {p q : Epoch s κ} {z : Word s}

def idle (p : Epoch s κ) (t h : ℕ) : Test (κ t h) :=
  ⟨s,p.key t h,fun _ => False⟩

def opening (p : Epoch s κ) (J : ℕ) (R : ℝ) (z : Word s) (t h : ℕ) : Test (κ t h) :=
  if h = group t then (p.origin J t R).finalTest z (quotaErrors R t) (p.key t h)
  else p.short J t R z h

def continuation (p : Epoch s κ) (i : ℕ) (R : ℝ) (z : Word s)
    (t h d : ℕ) (u : State s) : Test (κ t h) :=
  let g := p.step i R t
  let m := allowance (quotaErrors R i) d
  let m' := allowance (quotaErrors R i) (d+1)
  if h = group t then g.refreshTest u z m m' (p.key t h)
  else if h = u.level ∧ 0 < h then g.eraseTest u z m m' (p.key t h)
  else p.idle t h

def compiled (p : Epoch s κ) (J i : ℕ) (R : ℝ) (z : Word s) (t h : ℕ) : Test (κ t h) :=
  if i = t then p.opening J R z t h
  else if i < t then
    p.continuation i R z t h (t-(i+1)) (p.incoming J i R (t-(i+1)))
  else p.idle t h

theorem length : (p.compiled J i R z t h).length = s := by
  unfold compiled opening continuation
  dsimp only
  split_ifs <;> rfl

namespace Agrees

variable (a : p.Agrees q t h)
include a

theorem idle_eq : p.idle t h = q.idle t h := by
  unfold idle
  rw [a.key]

theorem opening_eq : p.opening J R z t h = q.opening J R z t h := by
  have hw : (p.origin J t R).word = (q.origin J t R).word := a.past le_rfl
  have he : (p.origin J t R).covered (h+1) = (q.origin J t R).covered (h+1) :=
    a.covered
  have hm : (p.origin J t R).mask h = (q.origin J t R).mask h := a.origin_mask le_rfl
  unfold opening
  split
  · next hh =>
    change (Test.settle _ ((p.origin J t R).mask (group t)) (p.origin J t R).word _ _).active
      ((p.origin J t R).covered (group t+1)) =
      (Test.settle _ ((q.origin J t R).mask (group t)) (q.origin J t R).word _ _).active
      ((q.origin J t R).covered (group t+1))
    rw [hh] at he hm
    rw [he,hm,hw,a.key]
  · change (Test.shortage _ ((p.origin J t R).mask h) (p.origin J t R).word _ _ _).active
      ((p.origin J t R).covered (h+1)) =
      (Test.shortage _ ((q.origin J t R).mask h) (q.origin J t R).word _ _ _).active
      ((q.origin J t R).covered (h+1))
    rw [he,hm,hw,a.key]
    rfl

theorem refresh_eq (hh : h = group t) (u : State s) :
    (p.step i R t).refresh u = (q.step i R t).refresh u := by
  unfold Step.refresh Step.promotes step
  dsimp only
  by_cases hu : u.level < group t
  · rw [a.below (by omega : u.level < h)]
  · simp [hu]

theorem continuation_eq (u : State s) :
    p.continuation i R z t h d u = q.continuation i R z t h d u := by
  unfold continuation
  dsimp only
  split
  · next hh =>
    have hm := a.below (by have := group_pos t; omega : group t-1 < h)
    rw [Step.refreshTest,Step.refreshTest,a.refresh_eq hh,a.key]
    exact congrArg (fun I => (Test.settle _ I _ _ _).active _) hm
  split
  · next hq =>
    have hm := a.below (by omega : u.level-1 < h)
    rw [Step.eraseTest,Step.eraseTest,a.key]
    exact congrArg (fun I => (Test.erase _ I _ _ _ _ _).active _) hm
  exact a.idle_eq

theorem compiled_eq : p.compiled J i R z t h = q.compiled J i R z t h := by
  unfold compiled
  split
  · exact a.opening_eq
  split
  · next hi =>
    rw [a.state hi (by omega : i+1+(t-(i+1)) ≤ t)]
    exact a.continuation_eq _
  exact a.idle_eq

end Agrees
end
end Erdos1183.Near.Schedule.Epoch
