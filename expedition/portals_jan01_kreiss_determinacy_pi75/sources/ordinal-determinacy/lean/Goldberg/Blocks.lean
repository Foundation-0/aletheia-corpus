import Goldberg.Varying

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}

def rowNo (D x : Z) := numberOf (arg D x)
def blockKey (D B x : Z) := pair (rowNo D x) (ev (normAt B (rowNo D x)) (param D x))
def BlockLess (D B x y : Z) := Later (blockKey D B y) (blockKey D B x)

theorem lookup (book : File D A F K B) (a : Positive D A₀) (j : NaturalAt D A₀ h)
    (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g) :
    DecideOn D A₀ fun z => ev (normAt B (h z)) (f z) ∈ ev (normAt B (h z)) (g z) := by
  have m := book.bound.zf
  have b := book.old
  have l : Fn D (yesTree B) := by unfold yesTree left right; model
  have r : Fn D (noTree B) := by unfold noTree right; model
  have w (x) (i : x ∈ Cantor D) (t : A₀ x) :=
    (book.data _ (j.2.1 _ i t)).2.2.2.2 _ (u.2.1 _ i t) _ (v.2.1 _ i t)
  exact ⟨(varying m a book.bound l (fun _ e => book.yes e) j u v).iff
    (fun _ i t => (w _ i t).1.symm),
    (varying m a book.bound r (fun _ e => book.no e) j u v).iff
    (fun _ i t => (w _ i t).2.symm)⟩

theorem compare_blocks (book : File D A F K B) : Cross D (BlockLess D B) := by
  have m := book.bound.zf
  have u := arg_cont (A₀ := fun _ => True) m
  apply crossed m
  apply piecewise_number m (top m) (u.col_k m 1)
  intro R a _ l
  apply piecewise_number m a ((param_cont (A₀ := R) m).col_k m 1)
  intro S b sub t
  have x := l.smaller (B₀ := S) sub
  have lt := read_digit m b (t.real m) x
  have eq := decide_eq m b (x.real m) (t.real m)
  have z := lookup book b x (arg_cont (A₀ := S) m |>.col_k m 2)
    (param_cont (A₀ := S) m |>.col_k m 2)
  apply DecideOn.iff (lt.or m (eq.and m z))
  intro x i j
  simp only [BlockLess,Later,blockKey,left_pair,right_pair,rowNo,arg,param]
  apply or_congr_right
  apply and_congr_right
  intro e
  rw [e]

end
end VerificationMaster.Goldberg
