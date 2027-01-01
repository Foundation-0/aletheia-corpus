import Erdos1183.TreeVertical
import Erdos1183.TreeCarry

/-! Horizontal accounting on arbitrary subsets of the attained levels.
All clearance, deficit and multiplicity allowances are integer powers. -/

namespace Erdos1183.Tree.Incoming
open Finset Terminal Terminal.Neighbourhood
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ}
    {X Y Z E : Finset ℕ} {B C F R D s g q k n l d : ℕ}

noncomputable def observed (P : Node α) (wt : α → ℕ) (X : Finset ℕ) :=
  (traces P.active).filter fun I => weight wt I ∈ X

noncomputable def subtotal (P : Node α) (wt : α → ℕ) (X : Finset ℕ) :=
  P.copies*(observed P wt X).card

theorem total (P : Node α) (wt : α → ℕ) :
    subtotal P wt (P.levels wt) = P.score := by
  have he : observed P wt (P.levels wt) = traces P.active :=
    filter_eq_self.mpr fun _ hi => mem_image_of_mem _ hi
  rw [subtotal,he,Node.score]

theorem subtotal_le (h : X ⊆ Y ∪ Z) :
    subtotal P wt X ≤ subtotal P wt Y + subtotal P wt Z := by
  have hh : observed P wt X ⊆ observed P wt Y ∪ observed P wt Z := by
    intro I hi
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    rcases mem_union.mp (h hx) with hy|hz
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hy⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,hz⟩)
  unfold subtotal
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left _ ((card_le_card hh).trans (card_union_le _ _))

theorem subtotal_split (X : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
    subtotal P wt X ≤ subtotal P wt (X.filter f) + subtotal P wt (X.filter (¬f ·)) := by
  exact subtotal_le (by rw [filter_union_filter_not_eq])

def budget (C F : ℕ) := C*(F+1)

theorem combine {m c t x y : ℕ} (he : m ≤ x*F+y*R)
    (hx : x*2^(s+g) ≤ C*t*2^D)
    (hy : y*R*2^(s+c) ≤ C*t*2^D) (hgc : g ≤ c) :
    m*2^(s+g) ≤ budget C F*t*2^D := by
  calc
    m*2^(s+g) ≤ (x*F+y*R)*2^(s+g) := Nat.mul_le_mul_right _ he
    _ = x*2^(s+g)*F + y*R*2^(s+g) := by rw [Nat.add_mul,Nat.mul_right_comm x]
    _ ≤ C*t*2^D*F + C*t*2^D :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hx)
        ((Nat.mul_le_mul_left _ (Dyadic.two_mono (by omega))).trans hy)
    _ = budget C F*t*2^D := by unfold budget;ring

theorem import_filter {x a : ℕ} (hx : x*2^s ≤ C*a*2^D) (ha : a*2^g ≤ n) :
    x*2^(s+g) ≤ C*n*2^D := by
  rw [pow_add,← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ hx).trans ?_
  rw [Nat.mul_right_comm, Nat.mul_assoc C]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)

theorem cost_of_bits {m a : ℕ} (hm : m*2^s ≤ C*n*2^D)
    (ha : a ≤ 2^(k+1)) (hs : k+1+D ≤ s+l) : a*m ≤ C*n*2^l := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < (2:ℕ)) (n := s))
  calc
    a*m*2^s = a*(m*2^s) := by rw [Nat.mul_assoc]
    _ ≤ 2^(k+1)*(C*n*2^D) := Nat.mul_le_mul ha hm
    _ = C*n*2^(k+1+D) := by rw [pow_add];ring
    _ ≤ C*n*2^(s+l) := Nat.mul_le_mul_left _ (Dyadic.two_mono hs)
    _ = C*n*2^l*2^s := by rw [Nat.add_comm s,pow_add,← Nat.mul_assoc]

structure Horizontal (P : Node α) (wt : α → ℕ) (E : Finset ℕ) (F R : ℕ) : Prop where
  count : ∀ X : Finset ℕ, (observed P wt X).card ≤ X.card*F + (E ∩ X).card*R

theorem horizontal {S : Finset ℕ} {v : RunRow} {U : Neighbourhood} {w : ℕ}
    (h : AllStarts S wt P.active v)
    (hg : U.Guard (verticalPositions S (weight wt P.active) v) k) (hk : 0 < k)
    (hpos : ∀ x, 0 < wt x) (hq : ∀ i, 0 < i → i ≤ k*k*k → i ∣ q)
    (hw : WidthLE ↥P.active w)
    (hr : U.FibreInput (verticalPositions S (weight wt P.active) v) q
      (latticeRadius w (U.errorSize k)) R ↥P.active) :
    Horizontal P wt (rareCenters U S (weight wt P.active) v q (pairRadius (U.errorSize k)))
      (fibreCost k 1) (fibreCost k R) :=
  ⟨h.filtered_count hg hk hpos hq hw hr⟩

theorem Horizontal.pay (H : Horizontal P wt E F R)
    (hc : P.copies ≤ 2^(k+1))
    (hx : X.card*2^(s+g) ≤ C*n*2^D)
    (hy : (E ∩ X).card*R*2^(s+d) ≤ C*n*2^D)
    (hg : g ≤ d) (hs : k+1+D ≤ s+g+l) :
    subtotal P wt X ≤ budget C F*n*2^l :=
  cost_of_bits (combine (H.count X) hx hy hg) hc hs

end Erdos1183.Tree.Incoming


