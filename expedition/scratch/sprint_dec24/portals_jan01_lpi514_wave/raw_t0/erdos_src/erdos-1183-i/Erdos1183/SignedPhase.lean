import Erdos1183.MomentTag

/-! Bounded signed representatives and a calculus for interpolation. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}


def ShortMod (P : ℕ) (W x : ℤ) : Prop :=
  ∃ v : ℤ, |v| ≤ W ∧ (x : ZMod P) = v

namespace ShortMod
variable {P : ℕ} {A B D d x y : ℤ}

theorem direct (P : ℕ) (h : |x| ≤ A) : ShortMod P A x := ⟨x,h,rfl⟩

theorem congr (h : ShortMod P A x) (he : (x : ZMod P) = (y : ZMod P)) :
    ShortMod P A y := by
  obtain ⟨v,hv,he'⟩ := h
  exact ⟨v,hv,he.symm.trans he'⟩

theorem mono (h : ShortMod P A x) (ha : A ≤ B) : ShortMod P B x := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv.trans ha,he⟩

theorem neg (h : ShortMod P A x) : ShortMod P A (-x) := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨-v,by rwa [abs_neg],by rw [Int.cast_neg,he,Int.cast_neg]⟩

theorem add (h : ShortMod P A x) (h' : ShortMod P B y) : ShortMod P (A+B) (x+y) := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv,he'⟩ := h'
  exact ⟨u+v,(abs_add_le _ _).trans (add_le_add hu hv),by rw [Int.cast_add,he,he',Int.cast_add]⟩

theorem sub (h : ShortMod P A x) (h' : ShortMod P B y) : ShortMod P (A+B) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem mul (h : ShortMod P A x) (hd : |d| ≤ D) : ShortMod P (D*A) (d*x) := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨d*v,by rw [abs_mul]; exact mul_le_mul hd hv (abs_nonneg _) ((abs_nonneg _).trans hd),
    by rw [Int.cast_mul,he,Int.cast_mul]⟩

theorem of_bin (hp : 0 < A) (he : modBin P A x = modBin P A y) : ShortMod P A (x-y) :=
  ⟨delta P x y,delta_bound hp he,by rw [Int.cast_sub,delta_cast]⟩

end ShortMod

theorem bin_eq_of_cast {P : ℕ} {x y : ℤ}
    (he : (x : ZMod P) = (y : ZMod P)) (W : ℤ) : modBin P W x = modBin P W y := by
  have hh : x ≡ y [ZMOD (P:ℤ)] :=
    Int.modEq_iff_dvd.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he)
  exact congrArg (fun z => z/W) hh

theorem few_bin {P : ℕ} {W : ℤ} (f : α → ℤ) (hp : 0 < P) (hw : 0 < W) :
    Few s (fun x => modBin P W (f x)) (P/W.toNat+1) := by
  apply few_int
  intro x _ y _
  have h1 := (bin_bounds (by exact_mod_cast hp : (0:ℤ) < P) hw (f x)).2
  have h2 := (bin_bounds (by exact_mod_cast hp : (0:ℤ) < P) hw (f y)).1
  have he : ((P/W.toNat:ℕ) : ℤ) = (P:ℤ)/W := by
    rw [Int.natCast_ediv,Int.toNat_of_nonneg hw.le]
  rw [he]
  omega

variable {P : ℕ} {W : ℤ} {f : α → ℤ}

theorem few_near_bins (hw : 0 < W) (hp : W ≤ P)
    (hf : ∀ x ∈ s, ∀ y ∈ s, ShortMod P (k*W) (f x - f y)) :
    Few s (fun x => modBin P W (f x)) (2*(2*k)+2+1) := by
  rcases s.eq_empty_or_nonempty with hs|⟨a,ha⟩
  · exact ⟨∅,by simp,by simp [hs]⟩
  have h : ∀ x ∈ s, ∃ v : ℤ, |v| ≤ (k:ℤ)*W ∧
      ((f x - f a : ℤ) : ZMod P) = v := fun x hx => hf x hx a ha
  choose! v hv he using h
  let tag := fun x => counter P W (v x + f a)
  have ht : Few s tag (2*(2*k)+2+1) := by
    apply few_int
    intro x hx y hy
    apply counter_range (hw.trans_le hp) hw hp
    push_cast
    linarith only [(abs_le.mp (hv x hx)).2,(abs_le.mp (hv y hy)).1]
  have hb (x : α) (hx : x ∈ s) : modBin P W (f x) = modBin P W (v x+f a) := by
    apply bin_eq_of_cast
    rw [Int.cast_add,← he x hx,Int.cast_sub,sub_add_cancel]
  refine ht.of_fibers ?_
  intro x hx y hy eq
  rw [hb x hx,hb y hy]
  exact bin_of_counter (hw.trans_le hp) hw eq

end
end Erdos1183.Row
