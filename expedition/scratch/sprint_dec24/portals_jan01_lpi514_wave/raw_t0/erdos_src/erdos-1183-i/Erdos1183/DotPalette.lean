import Erdos1183.MetricTags
import Mathlib.Data.Int.Interval

/-! The complete list of possible dot products on same-colour rectangles. -/
namespace Erdos1183.Metric
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row

open Erdos1183.Slot
variable {m : ℕ} {p : Fin m → ℕ} {b : Choice p} {v w : Fin m → ℤ}
    {q H W : ℤ}

open Erdos1183.Terminal
variable {S : Finset ℕ} {G u e : ℕ → ℤ} {A : ℕ → Fin m → ℤ}
    {d D E J B L : ℤ} {Q Q' : Quad} {P : ℕ}

variable {β : Type*} {C : ℕ → β} {k : ℕ}

def Same (C : ℕ → β) (Q : Quad) := C Q.x = C Q.y ∧ C Q.x = C Q.z ∧ C Q.x = C Q.t

def corners (S : Finset ℕ) (C : ℕ → β) :=
  (((S ×ˢ S) ×ˢ S ×ˢ S).image
    (fun x => Quad.mk x.1.1 x.1.2 x.2.1 x.2.2)).filter (fun Q => Q.In S ∧ Same C Q)

theorem mem_corners : Q ∈ corners S C ↔ Q.In S ∧ Same C Q := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨?_,h⟩
    exact mem_image.mpr ⟨((Q.x,Q.y),(Q.z,Q.t)),mem_product.mpr
      ⟨mem_product.mpr ⟨h.1.1,h.1.2.1⟩,mem_product.mpr ⟨h.1.2.2.1,h.1.2.2.2.1⟩⟩,rfl⟩

theorem few_four {γ : Type*} {f : ℕ → γ} (h : Few S f k) (C : ℕ → β) :
    Few (corners S C) (four f) (k^4) := by
  obtain ⟨T,hT,h⟩ := h
  refine ⟨(T ×ˢ T) ×ˢ (T ×ˢ T),?_,?_⟩
  · simp only [card_product]
    exact (show T.card*T.card*(T.card*T.card) = T.card^4 by ring).le.trans
      (Nat.pow_le_pow_left hT 4)
  · intro R hR
    obtain ⟨hx,hy,hz,ht,_⟩ := (mem_corners.mp hR).1
    exact mem_product.mpr ⟨mem_product.mpr ⟨h _ hx,h _ ht⟩,mem_product.mpr ⟨h _ hy,h _ hz⟩⟩

def dotList (S : Finset ℕ) (C : ℕ → β) (A : ℕ → Fin m → ℤ) :=
  (corners S C).image (vdot A)

theorem Rounding.card (h : Rounding p q H W D E B) (hd : |d| ≤ D) (hn : 0 ≤ E)
    (he : ∀ x ∈ S, |e x| ≤ E)
    (ha : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |A x i-A y i| ≤ W)
    (hu : Few S (fun x => joint b L B (u x)) k)
    (hc : ∀ Q, Q.In S → Same C Q → Charted Q b A d u e) :
    (dotList S C A).card ≤ (k*(2*E.toNat+1))^4 := by
  have herr : Few S e (2*E.toNat+1) := by
    apply few_int
    intro x hx y hy
    have hx' := (abs_le.mp (he x hx)).2
    have hy' := (abs_le.mp (he y hy)).1
    omega
  have hs : Few S (site b L B u e) (k*(2*E.toNat+1)) := hu.pair herr
  apply Few.card
  refine (few_four hs C).of_fibers ?_
  intro R hR T hT ht
  obtain ⟨h1,h2⟩ := mem_corners.mp hR
  obtain ⟨h3,h4⟩ := mem_corners.mp hT
  exact h.exact_dot hd he ha h1 h3 (hc _ h1 h2) (hc _ h3 h4) ht

theorem height (ha : ∀ x ∈ S, ∀ y ∈ S, ∀ i, |A x i-A y i| ≤ W)
    {n : ℤ} (hn : n ∈ dotList S C A) : |n| ≤ (m:ℤ)*W^2 := by
  obtain ⟨R,hr,rfl⟩ := mem_image.mp hn
  obtain ⟨hx,hy,hz,_⟩ := (mem_corners.mp hr).1
  unfold vdot dotProduct
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin m, W^2 := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,Pi.sub_apply,Pi.sub_apply,sq]
      exact mul_le_mul (ha _ hy _ hx i) (ha _ hz _ hx i) (abs_nonneg _)
        ((abs_nonneg _).trans (ha _ hy _ hx i))
    _ = _ := by simp

end
end Erdos1183.Metric
