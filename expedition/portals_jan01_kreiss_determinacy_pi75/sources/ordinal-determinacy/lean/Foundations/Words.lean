import Foundations.Partitions

/-! Binary words index nonempty open parts. Each further step resolves
at least one more place of the partial enumeration. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code
variable {M P F U V p q : Z} {b : Bool} {w v : List Bool}

def walk (P F U : Z) : List Bool → Z
  | [] => U
  | b :: w => walk P F (child P F U b) w

def node (P F : Z) := walk P F P

def Imposes (P U p : Z) := ∀ q ∈ U, ¬ conflict P p q

theorem imposed {r : Z} (h : Imposes P U p) (hr : r ∈ U) :
    ∃ z ∈ P, p ⊆ z ∧ r ⊆ z := by
  by_contra hn
  exact h _ hr (conflict_iff.mpr hn)

theorem walk_append (P F U : Z) (w v : List Bool) :
    walk P F U (w ++ v) = walk P F (walk P F U w) v := by
  induction w generalizing U with
  | nil => rfl
  | cons b w ih => exact ih _

theorem shrink (P F U : Z) (w : List Bool) : walk P F U w ⊆ U := by
  induction w generalizing U with
  | nil => exact fun _ h => h
  | cons b w ih => exact fun _ h => piece_sub _ _ _ _ (ih _ h)

theorem nested (P F : Z) (w v : List Bool) : node P F (w ++ v) ⊆ node P F w := by
  unfold node
  rw [walk_append]
  exact shrink _ _ _ _

theorem resolved (sub : U ⊆ P) (b : Bool) : ¬ Divides P (piece P U p b) p := by
  rintro ⟨⟨x,hx,l⟩,y,hy,k⟩
  cases b
  · exact (no.mp hx).2 ⟨x,sub (no.mp hx).1,fun _ e => l _ e,fun _ e => e⟩
  · exact k ⟨y,sub (yes.mp hy).1,fun _ e => (yes.mp hy).2 e,fun _ e => e⟩

theorem divides_up (sub : V ⊆ U) (d : Divides P V p) : Divides P U p := by
  obtain ⟨⟨x,hx,u⟩,y,hy,k⟩ := d
  exact ⟨⟨x,sub hx,u⟩,y,sub hy,k⟩

namespace Listing
variable (t : Listing M P F)
include t

theorem along (u : Part M P U) (w : List Bool) : Part M P (walk P F U w) := by
  induction w generalizing U with
  | nil => exact u
  | cons b w ih => exact ih (t.next u b)

theorem atNode (w : List Bool) : Part M P (node P F w) := t.along t.root w

omit t in
theorem step (u : Part M P U) (hp : p ∈ U) :
    ∃ b, ∃ r ∈ child P F U b, p ⊆ r := by
  by_cases h : Apart P (pivot P F U) p
  · exact ⟨false,p,no.mpr ⟨hp,h⟩,fun _ z => z⟩
  obtain ⟨r,hr,l,k⟩ := not_not.mp h
  exact ⟨true,r,yes.mpr ⟨u.lower _ hp _ hr k,l⟩,k⟩

theorem clears (u : Part M P U) (w : List Bool) (i : ℕ) (hi : i < w.length)
    (hp : p ∈ P) (e : pair (natZ i) p ∈ F) : ¬ Divides P (walk P F U w) p := by
  induction w using List.reverseRecOn generalizing i p with
  | nil => simp at hi
  | append_singleton w b ih =>
    have a := t.along u w
    obtain ⟨j,hj,k,hq,d,least⟩ := t.chosen a
    obtain ⟨j,rfl⟩ := omegaZ_cases hj
    have lb : w.length ≤ j := le_of_not_gt fun h => ih j h hq k d
    rw [walk_append]
    simp only [List.length_append,List.length_singleton] at hi
    rcases (Nat.le_of_lt_succ hi).trans lb |>.eq_or_lt with rfl|l
    · obtain rfl := t.unique e k
      exact resolved a.sub _
    intro bad
    exact least _ (natZ_lt.mpr l) _ hp e (divides_up (shrink _ _ _ _) bad)

theorem reach (u : Part M P U) (hp : p ∈ U) (n : ℕ) :
    ∃ w : List Bool, w.length = n ∧ ∃ r ∈ walk P F U w, p ⊆ r := by
  induction n generalizing U p with
  | zero => exact ⟨[],rfl,_,hp,fun _ z => z⟩
  | succ n ih =>
    obtain ⟨b,r,hr,l⟩ := step (F := F) u hp
    obtain ⟨w,h,s,hs,k⟩ := ih (t.next u b) hr
    exact ⟨b :: w,by simp [h],s,hs,fun _ z => k (l z)⟩

theorem refine_node (w : List Bool) (hp : p ∈ node P F w) :
    ∃ v, Imposes P (node P F (w ++ v)) p := by
  have a := t.atNode w
  obtain ⟨i,hi,e⟩ := t.covers _ (a.sub hp)
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  obtain ⟨v,hv,r,hr,k⟩ := t.reach a hp (n+1)
  refine ⟨v,?_⟩
  unfold node
  rw [walk_append]
  intro q hq bad
  exact t.clears a v n (by rw [hv]; omega) (a.sub hp) e
    ⟨⟨r,hr,fun _ h => k h⟩,q,hq,bad⟩

end Listing
end
end UniversalDet.Foundations
