import Erdos1183.TreeSites
import Erdos1183.CrossDrift

/-! One-dimensional angular tests in physical position coordinates.
A lifted integral strip permits an arbitrary signed displacement and
an integer multiplier for the two-match projection. -/

namespace Erdos1183.Tree.Angle
open Finset
open scoped Classical BigOperators

structure Key where
  slope : ℤ
  constant : ℤ
  deriving DecidableEq

namespace Key

variable {k : Key} {P E W x x' y z b c A M : ℤ}

def Fits (k : Key) (P E x : ℤ) : Prop := ∃ j : ℤ, |k.slope*x + k.constant - P*j| ≤ E

def scale (k : Key) (b : ℤ) : Key := ⟨b*k.slope,b*k.constant⟩

def shifted (k : Key) (A : ℤ) : Key := ⟨k.slope,k.slope*A+k.constant⟩

theorem Fits.mono (h : k.Fits P E x) (hew : E ≤ W) : k.Fits P W x := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,hj.trans hew⟩

theorem Fits.move (h : k.Fits P E x) (hy : |y-x| ≤ M) (hew : E + |k.slope| * M ≤ W) :
    k.Fits P W y := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,?_⟩
  rw [show k.slope*y + k.constant - P*j =
    k.slope*x + k.constant - P*j + k.slope*(y-x) by ring]
  refine (abs_add_le _ _).trans (le_trans ?_ hew)
  rw [abs_mul]
  exact add_le_add hj (mul_le_mul_of_nonneg_left hy (abs_nonneg _))

theorem Fits.shifted (h : k.Fits P E (x+A)) : (k.shifted A).Fits P E x := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,by unfold Key.shifted; dsimp; rw [mul_add,add_assoc] at hj; exact hj⟩

theorem Fits.scale (h : k.Fits P E x) (b : ℤ) : (k.scale b).Fits P (|b| * E) x := by
  obtain ⟨j,hj⟩ := h
  refine ⟨b*j,?_⟩
  change |b*k.slope*x+b*k.constant-P*(b*j)| ≤ _
  rw [show b*k.slope*x+b*k.constant-P*(b*j) =
    b*(k.slope*x+k.constant-P*j) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)

/-- Match the same displacement at x and x'. A second site on the
source line can be moved to without guessing its common step. -/
theorem Fits.transport (h : k.Fits P E x) (h' : k.Fits P E x')
    (hrel : b*(y-x) = c*(x'-x)) :
    (k.scale b).Fits P ((|b-c|+|c|)*E) y := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨j',hj'⟩ := h'
  refine ⟨(b-c)*j+c*j',?_⟩
  change |b*k.slope*y+b*k.constant-P*((b-c)*j+c*j')| ≤ _
  have he : b*k.slope*y+b*k.constant-P*((b-c)*j+c*j') =
      (b-c)*(k.slope*x+k.constant-P*j) + c*(k.slope*x'+k.constant-P*j') := by
    linarith only [congrArg (k.slope * ·) hrel]
  rw [he,add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hj (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hj' (abs_nonneg _))

variable {N T : ℕ}

structure Good (k : Key) (P E W : ℤ) (T D : ℕ) : Prop where
  positive : 0 < P
  gap : P ≤ |k.slope| * T
  small : |k.slope| ≤ W
  width : W ≤ P
  pad : E + |k.slope| * D ≤ W

theorem Good.span (h : k.Good P E W T N) : 0 < |k.slope| :=
  pos_of_mul_pos_left (h.positive.trans_le h.gap) (Int.natCast_nonneg _)

theorem strip {F : Finset ℤ} {L D : ℕ} (h : k.Good P E W T D) (hl : T ≤ L)
    (hb : ∀ x ∈ F, ∀ y ∈ F, |x-y| ≤ (L : ℤ)) (hf : ∀ x ∈ F, k.Fits P W x) :
    (F.card : ℤ)*P ≤ 12*L*W := by
  choose! f hfit using hf
  have hu := h.span
  have hw := hu.le.trans h.small
  have hp := h.gap.trans (mul_le_mul_of_nonneg_left
    (show (T : ℤ) ≤ L by exact_mod_cast hl) hu.le)
  have hs : Row.Strip F k.slope k.constant P W L f := ⟨hb,hfit,hw,by positivity,h.positive⟩
  have h1 : |k.slope| * L + 2*W + P ≤ 4*|k.slope| * L := by linarith only [h.width,hp]
  have h2 : 2*W+|k.slope| ≤ 3*W := by linarith only [h.small]
  have h3 := hs.count.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  apply le_of_mul_le_mul_left _ hu
  linarith only [h3]

theorem Good.interval (h : k.Good P E W T N) (a L : ℕ) (hl : T ≤ L) :
    ((((range L).filter fun z => k.Fits P W (↑(a+z : ℕ))).card : ℤ)*P) ≤ 12*L*W := by
  let U := (range L).filter fun z => k.Fits P W (↑(a+z : ℕ))
  let v (x : ℕ) := ((a+x : ℕ) : ℤ)
  have he : (U.image v).card = U.card :=
    card_image_of_injOn fun _ _ _ _ he => Nat.add_left_cancel (Int.ofNat_inj.mp he)
  change (U.card : ℤ)*P ≤ _
  rw [← he]
  refine strip h hl ?_ ?_
  · intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v',hv,rfl⟩ := mem_image.mp hy
    have h1 := mem_range.mp (mem_filter.mp hu).1
    have h2 := mem_range.mp (mem_filter.mp hv).1
    dsimp [v]
    rw [abs_le]
    omega
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hu).2

end Key
end Erdos1183.Tree.Angle

