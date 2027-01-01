import Erdos1183.TerminalConicForm
import Erdos1183.TerminalConicLattice

/-! Compare two vertical restrictions of one integral quadratic.
If the common levels are numerous, the restrictions agree up to
one of two affine changes of time. -/

namespace Erdos1183.Terminal.Conic
open Finset
open scoped Classical

variable {ι : Type*} {S : Finset ι} {u v w : ι → ℤ}
variable {s k : ℕ} {x y z : ℤ} {Q : Form} {i j : ι}

def Times (S : Finset ι) (u : ι → ℤ) (s : ℕ) :=
  Set.InjOn u S ∧ ∀ i ∈ S, |u i| ≤ (s:ℤ)

namespace Form

def along (Q : Form) (x : ℤ) := Q.B*x+Q.E
def price (Q : Form) (x : ℤ) := (Q.along x)^2 - 4*Q.C*(Q.A*x^2+Q.D*x)
def norm (Q : Form) (x t : ℤ) := (2*Q.C)*t+Q.along x
def branch (Q : Form) (x y u v : ℤ) := decide (Q.norm x u = Q.norm y v)

theorem pair {u v : ℤ} (hh : Q.val x u = Q.val y v) :
    (Q.norm x u)^2 - (Q.norm y v)^2 = Q.price x-Q.price y := by
  simp only [norm,price,along,val,pure] at *
  linear_combination 4*Q.C*hh

theorem price_eq (hq : Q.C ≠ 0) (hk : 0 < k) (hc : 4*budgetArc s k < S.card)
    (hu : Times S u s) (hv : Times S v s)
    (he : ∀ i ∈ S, Q.val x (u i) = Q.val y (v i)) :
    Q.price x = Q.price y := by
  by_contra hne
  let f : ι → Point := fun i => (u i,v i)
  have hf : Set.InjOn f S := fun i hi j hj he => hu.1 hi hj (congrArg Prod.fst he)
  apply hc.not_ge
  rw [← card_image_iff.mpr hf]
  refine lattice (b := Q.along x) (c := Q.along y)
    (mul_ne_zero (show (2:ℤ) ≠ 0 by decide) hq) (sub_ne_zero.mpr hne) hk ?_ ?_
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨hu.2 i hi,hv.2 i hi⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact pair (he i hi)

theorem paired {u v : ℤ} (hp : Q.price x = Q.price y) (he : Q.val x u = Q.val y v)
    (hn : ¬ Q.norm x u = Q.norm y v) :
    Q.norm x u + Q.norm y v = 0 := by
  have := pair he
  rw [hp,sub_self,sq_sub_sq] at this
  exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hn)

theorem along_branch {u v u' v' : ℤ} (hq : Q.C ≠ 0) (hp : Q.price x = Q.price y)
    (he : Q.val x u = Q.val y v) (he' : Q.val x u' = Q.val y v')
    (hb : Q.branch x y u v = Q.branch x y u' v') :
    v'-v = u'-u ∨ v'-v = -(u'-u) := by
  have hz := mul_ne_zero (show (2:ℤ) ≠ 0 by decide) hq
  by_cases ht : Q.norm x u = Q.norm y v
  · have ht' : Q.norm x u' = Q.norm y v' := by
      simpa [branch,ht] using hb.symm
    left
    apply mul_left_cancel₀ hz
    unfold norm at ht ht'
    linear_combination ht - ht'
  · have ht' : ¬ Q.norm x u' = Q.norm y v' := by
      simpa [branch,ht] using hb.symm
    right
    apply mul_left_cancel₀ hz
    have h1 := paired hp he ht
    have h2 := paired hp he' ht'
    unfold norm at h1 h2
    linear_combination h2 - h1

end Form
end Erdos1183.Terminal.Conic
