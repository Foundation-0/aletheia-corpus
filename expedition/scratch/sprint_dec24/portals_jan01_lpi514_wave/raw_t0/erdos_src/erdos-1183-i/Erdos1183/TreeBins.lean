import Erdos1183.TreeCarry
import Erdos1183.TreeProject

/-! Round projected weights down to the crossing length. A single
eligible descendant suffices to bound the full list for the segment:
every trace on its projected subset extends to an incoming trace of
that descendant. Inside one descendant shift the rounded values
occupy at most A+2 bins. -/

namespace Erdos1183.Tree
open Finset Segment
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P Q : Node α} {wt : α → ℕ} {X Y : Finset α}
    {A T x y z s t a : ℕ} {U : Tile} {S : Axis}

def bins (T : ℕ) (X : Finset ℕ) := X.image fun x => (x/T)*T

theorem rounding (ht : 0 < T) (x : ℕ) : x/T*T ≤ x ∧ x < x/T*T+T := by
  refine ⟨Nat.div_mul_le_self x T,?_⟩
  rw [← Nat.succ_mul]
  exact (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)

theorem inside_bin (ht : 0 < T) (hi : S.Inside a A T t y x) :
    S.Inside a (A+1) T t (y/T*T) x := by
  obtain ⟨h₁,h₂⟩ := rounding ht y
  unfold Axis.Inside at hi ⊢
  rw [Nat.succ_mul (A+1)]
  omega

theorem bin_range (ht : 0 < T) (hi : S.Inside a A T t y x) :
    ∃ i ∈ range (A+2), ((x - (a+S.shift t))/T - i)*T = y/T*T := by
  let w := x - (a + S.shift t)
  have hl : y ≤ w := by unfold Axis.Inside at hi;unfold w;omega
  have hh : w/T < y/T+(A+2) := by
    apply (Nat.div_lt_iff_lt_mul ht).mpr
    rw [Nat.add_mul]
    have h : x < a+S.shift t+y/T*T+(A+2)*T := (inside_bin ht hi).2
    have hlo := hi.1
    unfold w
    omega
  have hu : y/T ≤ w/T := Nat.div_le_div_right hl
  exact ⟨w/T-y/T,mem_range.mpr (by omega),by rw [Nat.sub_sub_self hu]⟩

theorem trace_extends (hs : X ⊆ Y) {I : Finset α} (hi : I ∈ traces X) :
    ∃ J ∈ traces Y, J ∩ X = I := by
  obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hi
  refine ⟨Z ∩ Y,trace_of_ideal Y (mem_ideals.mp hZ),?_⟩
  rw [inter_assoc,inter_eq_right.mpr hs]

namespace Node

def rounded (P : Node α) (wt : α → ℕ) (T t : ℕ) :=
  bins T ((traces (P.projected wt T t)).image (weight wt))

def label (P : Node α) (wt : α → ℕ) (T t : ℕ) (I : Finset α) :=
  (P.projWt wt T t I)/T*T

theorem rounded_eq (he : groupAt (P.subwt wt) T s = groupAt (P.subwt wt) T t) :
    P.rounded wt T s = P.rounded wt T t := by
  rw [rounded,rounded,Node.projected_eq he]

theorem label_mem {I : Finset α} (hi : I ∩ P.projected wt T t ∈ traces (P.projected wt T t)) :
    P.label wt T t I ∈ P.rounded wt T t :=
  mem_image_of_mem _ (mem_image_of_mem _ hi)

end Node

structure Bridge (P Q : Node α) (wt : α → ℕ) (U : Tile) (T A : ℕ) : Prop where
  parent : Parent (P.child wt U) Q wt
  small : (P.child wt U).length wt < T
  clean : U.Clean ↥P.active
  whole : U.Whole ↥P.active
  cap : Cap ↥P.active A



namespace Bridge
variable (B : Bridge P Q wt U T A)
include B

theorem pos : 0 < T := (Nat.zero_le _).trans_lt B.small

theorem sub : P.projected wt T U.b ⊆ Q.carry :=
  (Node.projected_sub B.pos B.small (show U.Contains U.b from ⟨le_rfl,U.ordered⟩)).trans B.parent.sub

theorem listed (hi : X ∈ traces Q.carry) : P.label wt T U.b X ∈ P.rounded wt T U.b :=
  Node.label_mem (trace_restrict B.sub hi)

theorem inside (hi : X ∈ traces Q.carry) (hz : Q.Copy wt X z) :
    (axis (P.subwt wt) T).Inside P.base (A+1) T U.b (P.label wt T U.b X) z :=
  inside_bin B.pos (B.parent.inside B.small B.pos B.clean B.whole B.cap hi hz)

theorem count : (P.rounded wt T U.b).card ≤ (Q.shifts wt).card*(A+2) := by
  let a := P.base + (axis (P.subwt wt) T).shift U.b
  let f (p : ℕ × ℕ) := ((Q.base+p.1-a)/T-p.2)*T
  have hs : P.rounded wt T U.b ⊆ (Q.shifts wt ×ˢ range (A+2)).image f := by
    intro y hy
    obtain ⟨_,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨I,hI,rfl⟩ := mem_image.mp hi
    obtain ⟨J,hj,rfl⟩ := trace_extends B.sub hI
    have hx : Q.Copy wt J (Q.base+weight wt J) :=
      ⟨0,Nat.succ_pos _,Nat.add_zero _⟩
    obtain ⟨i,hi,he⟩ := bin_range B.pos (B.parent.inside B.small B.pos B.clean B.whole B.cap hj hx)
    exact mem_image.mpr ⟨(weight wt J,i),mem_product.mpr ⟨mem_image_of_mem _ hj,hi⟩,he⟩
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_product,card_range]

theorem item_count (hp : ∀ x, 0 < wt x) :
    (P.projected wt T U.b).card ≤ (Q.shifts wt).card := by
  have hc := Q.carry_le hp
  rw [Fintype.card_coe] at hc
  exact (card_le_card B.sub).trans ((Nat.le_succ _).trans hc)

end Bridge
end
end Erdos1183.Tree



