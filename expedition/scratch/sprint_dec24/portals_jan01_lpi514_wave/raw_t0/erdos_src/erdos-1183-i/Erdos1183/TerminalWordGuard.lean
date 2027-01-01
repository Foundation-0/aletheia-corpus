import Erdos1183.TerminalWordBox
import Erdos1183.TerminalFibreInput

/-! A separated vertical square in a short horizontal window forces
pairwise disjoint slow keys across all its rows, including all temporal
positions on each one. -/

namespace Erdos1183.Terminal

open Finset Neighbourhood
open scoped Classical

def SquareLaw {β : Type*} (F : ℤ → β) (S : Finset ℕ) (k M d : ℕ) : Prop :=
  ∀ a X Y, (X : Finset ℕ).card = k → (Y : Finset ℕ).card = k →
    (∀ x ∈ X, ∀ y ∈ Y, a+x+y ∈ S) →
    (∀ x ∈ X, ∀ y ∈ Y, ∀ x' ∈ X, ∀ y' ∈ Y, ∀ i : ℕ, i ≤ M → ∀ j : ℕ, j ≤ M →
      F (((a+x+y:ℕ):ℤ)+i*d) = F (((a+x'+y':ℕ):ℤ)+j*d) → x=x' ∧ y=y') → False

theorem vertical_diameter {x y d d₀ i j M : ℕ} (hx : ((x:ℤ)-y).natAbs ≤ d)
    (hd : d ≤ d₀) (hi : i ≤ M) (hj : j ≤ M) :
    |((x:ℤ)+i*d)-(y+j*d)| ≤ ((M+1:ℕ):ℤ)*d₀ := by
  have hi' : (i:ℤ)*d ≤ (M:ℤ)*d := by exact_mod_cast Nat.mul_le_mul_right d hi
  have hj' : (j:ℤ)*d ≤ (M:ℤ)*d := by exact_mod_cast Nat.mul_le_mul_right d hj
  have h1 : 0 ≤ (i:ℤ)*d := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have h2 : 0 ≤ (j:ℤ)*d := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  refine le_trans ?_ (show ((M+1:ℕ):ℤ)*d ≤ ((M+1:ℕ):ℤ)*d₀ by
    exact_mod_cast Nat.mul_le_mul_left (M+1) hd)
  rw [abs_le,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  omega

end Erdos1183.Terminal

namespace Erdos1183.Word.Layout

open Finset Erdos1183.Terminal Erdos1183.Terminal.Neighbourhood
open scoped Classical

variable {U : Layout} {a b c e H M d k : ℕ} {S : Finset ℕ}

theorem guard_square (ha : a ≤ c) (hc : c < H)
    (hr : M+1+1 < U.R c) (hg : U.P c ≠ 1 → (U.slot c).Separate (M+1+1))
    (hd : d ≤ U.D c)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ((x:ℤ)-y).natAbs ≤ d)
    (h : SquareLaw (U.key H a b e) S k M d) :
    (U.differenceBox a c d M).Guard S k := by
  intro t X Y hX hY hj hs
  refine h t X Y hX hY hs ?_
  intro x hx y hy x' hx' y' hy' i hi j hj' he
  have hl := vertical_diameter (hdiam _ (hs _ hx _ hy) _ (hs _ hx' _ hy')) hd hi hj'
  have hm := Agree.differenceBox ha hc hi hj' hr hg hl (key_eq.mp he)
  apply hj _ hx _ hy _ hx' _ hy'
  have heq : ((x:ℤ)+y)-(x'+y') = ((t+x+y:ℕ):ℤ)-((t+x'+y':ℕ):ℤ) := by omega
  rwa [heq]

end Erdos1183.Word.Layout
