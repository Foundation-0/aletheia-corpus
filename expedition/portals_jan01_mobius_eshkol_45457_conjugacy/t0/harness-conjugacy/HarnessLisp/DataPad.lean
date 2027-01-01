import HarnessLisp.DataFresh
import HarnessLisp.TreeFold

/-! Convert any uniform specializer into one whose parameter is
    recoverable. Record sizes grow strictly along a fixed enumeration.
    This proves the size and decoding conditions used by DataRoute. -/
namespace HarnessLisp.DataPad
open DataFlow DataCriterion RichTree RichTree.X TreeOrder TreeBound TreeSeek
noncomputable section

def boundary (f : X → X) (z : X) :=
  if bigger (cell (f (r z)) (l z)) = nil then cell nil nil else nil

theorem boundary_iff (f : X → X) (a b : X) :
    boundary f (cell a b) = nil ↔ sizeOf a ≤ sizeOf (f b) := by
  simp [boundary,bigger,l,r]

private theorem large {q : Nat → Nat} (h : ∀ n, q n < q (n+1)) (n) : n ≤ q n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (h n)

private theorem inc {q : Nat → Nat} (h : ∀ n, q n < q (n+1)) {i j} (k : i < j) : q i < q j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i = j
    · exact e ▸ h i
    exact Nat.lt_trans (ih (by omega)) (h j)

theorem inverse {table : X → X} (t : Total table)
    (step : ∀ x, sizeOf (table x) < sizeOf (table (next x))) :
    ∃ get, Total get ∧ ∀ x, get (table x) = x := by
  have check : Total (boundary table) :=
    .test ((Total.pair (.comp .snd t) .fst).comp bigger_total) (.lit nil)
      (.lit (cell nil nil)) (.lit nil)
  let q i := sizeOf (table (enum i))
  have mono (i) : q i < q (i+1) := step (enum i)
  have often : Often (boundary table) := by
    intro a i
    let n := i + sizeOf a
    exact ⟨n,by unfold n; omega,(boundary_iff ..).mpr
      (Nat.le_trans (Nat.le_add_left ..) (large mono n))⟩
  obtain ⟨get,ok,found⟩ := seek _ check often
  refine ⟨get,ok,?_⟩
  intro x
  obtain ⟨i,rfl⟩ := covers x
  obtain ⟨j,e,g,k⟩ := found (table (enum i))
  rw [e] at g ⊢
  have l : q i ≤ q j := (boundary_iff ..).mp g
  have m : ¬ i < j := fun a => k i a ((boundary_iff ..).mpr (Nat.le_refl _))
  have n : ¬ j < i := fun a => Nat.not_le_of_gt (inc mono a) l
  rw [show j = i by omega]

variable {R : Run}

theorem pad (c : Acceptable R) : DataFlow.Complete R := by
  obtain ⟨e,u,t,h⟩ := c
  obtain ⟨f,comp,ok⟩ := DataFresh.fresh e t h
  obtain ⟨tab,g,init,adv⟩ := TreeFold.fold (f := fun x y => f (cell x y))
    ((Total.pair .fst .snd).comp comp)
  have atPoint (x : X) : ∃ b, tab x = f (cell x b) := by
    obtain ⟨n,rfl⟩ := covers x
    cases n with
    | zero => exact ⟨nil,init⟩
    | succ n => exact ⟨_,adv (enum n)⟩
  have room (x : X) : sizeOf x < sizeOf (tab x) := by
    obtain ⟨b,eq⟩ := atPoint x
    rw [eq]
    exact Nat.lt_of_le_of_lt (by simp [X.cell.sizeOf_spec]; omega) (ok (cell x b)).1
  have grow (x : X) : sizeOf (tab x) < sizeOf (tab (next x)) := by
    rw [adv]
    exact Nat.lt_of_le_of_lt (Nat.le_add_left ..) (ok (cell (next x) (tab x))).1
  obtain ⟨get,d,back⟩ := inverse g grow
  let B : Field := {
    pack := fun k p => tab (cell k p)
    payload := fun z => r (get z)
    extract := fun k p => by rw [back]; rfl
    room := fun k p => Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_lt (room (cell k p)))
    make := (Total.pair .fst .snd).comp g
    get := d.comp .snd
  }
  refine ⟨e,B,?_⟩
  intro H k
  obtain ⟨m,j⟩ := h H k
  refine ⟨m,?_⟩
  intro s p x y v
  obtain ⟨b,eq⟩ := atPoint (cell m p)
  change R s (tab (cell m p)) x y v ↔ _
  rw [eq]
  exact ((ok _).2 s x y v).trans (j s p x y v)

theorem equivalence : Acceptable R ↔ DataFlow.Complete R := ⟨pad,erase⟩

end
end HarnessLisp.DataPad
