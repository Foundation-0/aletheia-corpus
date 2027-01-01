import Erdos1183.CleanBoard

/-!
Pointwise agreement of the symbolic residual bits gives agreement
of the row masks. The assertions can be restricted to a single
height or to a proper initial prefix.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s u l : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*}
  {a : Board s ι κ} {x y : ι → Bool}

def EqualOn (x y : ι → Bool) (A : Finset ι) := ∀ k ∈ A, x k = y k

theorem EqualOn.passes {A : Finset ι} (h : EqualOn x y A) :
    x ∈ passes A ↔ y ∈ passes A :=
  forall_congr' (fun j => forall_congr' (fun hj => by rw [h _ hj]))

theorem opening_eq {k : κ u 0} (hz : EqualOn x y (a.openBits u k)) :
    a.opening x u k = a.opening y u k := by
  unfold opening
  simp only [hz.passes]

theorem cover_eq (hz : ∀ j, EqualOn x y (a.zbits a.i j)) :
    a.cover x = a.cover y := by
  unfold cover
  split
  · ext j
    simp only [draw,mem_filter,opening_eq (a := a) (u := a.i)
      (k := a.key a.i 0 j) (hz j)]
  · rfl

theorem table_eq {k : κ u l}
    (hz : ∀ j : κ u 0, l = 0 → a.listed u l → EqualOn x y (a.openBits u j))
    (hp : a.listed u l → x (a.pin u l k) = y (a.pin u l k)) :
    a.column x u l k = a.column y u l k := by
  cases l with
  | zero =>
    by_cases he : a.listed u 0
    · simp only [column,ite_eq_left he,hp he,opening_eq (hz k rfl he)]
    · simp only [column,ite_eq_right he]
  | succ l =>
    by_cases he : a.listed u (l+1)
    · simp only [column,ite_eq_left he,hp he]
    · simp only [column,ite_eq_right he]

theorem row_eq (j : Fin s)
    (hz : a.listed u 0 → EqualOn x y (a.zbits u j))
    (hp : a.listed u l → x (a.tag u l j) = y (a.tag u l j)) :
    a.column x u l (a.key u l j) = a.column y u l (a.key u l j) := by
  cases l with
  | zero =>
    by_cases he : a.listed u 0
    · have ho := opening_eq (a := a) (u := u) (k := a.key u 0 j) (hz he)
      unfold tag at hp
      simp only [column,ite_eq_left he,hp he,ho]
    · simp only [column,ite_eq_right he]
  | succ l => exact table_eq (fun _ h => by omega) hp

theorem masks_eq
    (hc : a.cover x = a.cover y)
    (hz : a.listed u 0 → ∀ j, EqualOn x y (a.zbits u j))
    (hp : ∀ k ≤ l, a.listed u k → ∀ j, x (a.tag u k j) = y (a.tag u k j)) :
    ((a.sample x).masks u).through l = ((a.sample y).masks u).through l := by
  ext j
  rw [Epoch.through_iff,Epoch.through_iff]
  refine and_congr (iff_of_eq (congrArg (fun I : Sites s => j ∈ I) hc)) ?_
  exact forall_congr' fun k => forall_congr' fun hk =>
    iff_of_eq (congrArg (· = true) (row_eq (l := k) j
      (fun h => hz h j) (fun h => hp k hk h j)))

theorem initial_eq (hb : a.base x = a.base y)
    (hs : ∀ j, x (a.sign j) = y (a.sign j)) :
    (a.sample x).word = (a.sample y).word := by
  have hd : draw a.sign x = draw a.sign y := by ext j; simp [draw,hs]
  simp only [sample,hb,hd]

end
end Erdos1183.Near.Schedule.Board
