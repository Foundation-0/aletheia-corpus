import Erdos1183.ScalarCount
import Erdos1183.Regular

/-! A joint reading consists of the rotated bins and both fine scalar
bins. The rough bin is determined because the widths are nested. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {α ι : Type*} {s : Finset α} {M : ℕ} {r : Chart ι M}
    {U V : α → ℤ} {b : Choice p} {q L B C : ℤ} {k l R : ℕ}


def joint (b : Choice p) (L B : ℤ) := main b L B B

theorem joint_aux {u v : ℤ} (he : joint b L B u = joint b L B v) :
    aux b B u = aux b B v := congrArg Prod.snd he

theorem joint_main {u v : ℤ} (hp : 0 < B) (hw : C = (R:ℤ)*B)
    (he : joint b L B u = joint b L B v) : main b L B C u = main b L B C v := by
  have hc := congrArg Prod.fst he
  have ht := same_phase he
  refine Prod.ext hc (Prod.ext ht ?_)
  have hh := congrArg (fun x : ℤ => x/(R:ℤ)) (same_rough he)
  dsimp only [main,modBin] at hh ⊢
  rw [Int.ediv_ediv_of_nonneg hp.le,Int.ediv_ediv_of_nonneg hp.le,mul_comm B,← hw] at hh
  exact hh

def words (r : Chart ι M) (b : Choice p) (L B : ℤ) (U V : α → ℤ) (x : α) (i : ι) :=
  joint b L B (r.atSite U V x i)

theorem datum_coord (hu : Row.Fixed s (fun x => joint b L B (U x))) (j : Fin m) :
    Row.Fixed s (fun x => modBin (p j) L (amp b j * U x)) :=
  fun x hx y hy => congrFun (congrArg Prod.fst (hu x hx y hy)) j

theorem datum_first (hu : Row.Fixed s (fun x => joint b L B (U x))) :
    Row.Fixed s (fun x => modBin (radix p) B (phaseNum b*U x)) :=
  fun x hx y hy => same_phase (hu x hx y hy)

theorem datum_second (hu : Row.Fixed s (fun x => joint b L B (U x))) :
    Row.Fixed s (fun x => modBin (radix p) B (phaseNum b*U x^2)) :=
  fun x hx y hy => same_rough (hu x hx y hy)

variable [Fintype ι]

theorem Tame.count_words (H : Tame b M q L B C)
    (hu : Row.Fixed s (fun x => joint b L B (U x)))
    (cost : Fin m → ℕ)
    (hv : ∀ j, Few s (fun x => modBin (p j) L (amp b j * V x)) (cost j))
    (hs : Few s (r.scalar (radix p) B (phaseNum b) U V) k) :
    Few s (words r b L B U V)
      (((∏ j, cost j) * (linCost (Fintype.card ι) M)^m)*k) := by
  have hh := few_pi (fun j => r.lin (p j) L (amp b j) U V)
    (fun j => cost j * linCost (Fintype.card ι) M)
    (fun j => r.linear_words H.lpos (H.narrow j) (datum_coord hu j) (hv j))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh
  refine (hh.pair hs).of_fibers ?_
  intro x _ y _ he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  obtain ⟨h3,h4⟩ := Prod.mk.inj h2
  funext i
  exact Prod.ext (funext (fun j => congrFun (congrFun h1 j) i))
    (Prod.ext (congrFun h3 i) (congrFun h4 i))

end
end Erdos1183.Slot
