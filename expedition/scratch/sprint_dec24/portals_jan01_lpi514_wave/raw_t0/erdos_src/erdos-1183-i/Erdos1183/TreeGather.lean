import Erdos1183.TreeSwift
import Erdos1183.TreeExtract

/-! A single list of incoming scalar ranks pays fast events at every
clock label of one band. The source and comparison step may differ. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Remote
open scoped Classical BigOperators
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Erdos1183.Angle.Frame ι M key} {Y : ι → ℕ} {i : ι}
    {N d J Z x a b j z w : ℕ} {R : Finset ℕ}

structure Reserve (U : Erdos1183.Angle.Frame ι M key) (Y : ι → ℕ) (J Z : ℕ) : Prop where
  positive : 0 < Z
  nonempty : 1 ≤ J
  room : 128*(Z:ℤ)*J ≤ M
  broad : ∀ i, 128*(Z:ℤ)*J*(U.data i).Z+1 ≤ Y i

def Rapid (U : Erdos1183.Angle.Frame ι M key) (Y : ι → ℕ) (N d J : ℕ)
    (i : ι) (a b x : ℕ) :=
  ∃ z w, Signal U d i z w ∧ ¬Slow (U.data i) (Y i) N (reading z w) ∧
    x+a ≤ z ∧ z ≤ x+a+J*d ∧ x+b ≤ w ∧ w ≤ x+b+J*d

def events (U : Erdos1183.Angle.Frame ι M key) (Y : ι → ℕ) (N d J : ℕ) (R : Finset ℕ) :=
  ((univ : Finset ι) ×ˢ R ×ˢ R).biUnion fun z =>
    (range N).filter (Rapid U Y N d J z.1 z.2.1 z.2.2)

theorem Rapid.mark (hr : Rapid U Y N d J i a b x) (hx : x < N)
    (ha : a ∈ R) (hb : b ∈ R) : x ∈ events U Y N d J R :=
  mem_biUnion.mpr ⟨(i,a,b),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨ha,hb⟩⟩,
    mem_filter.mpr ⟨mem_range.mpr hx,hr⟩⟩

theorem Rapid.swift (hr : Rapid U Y N d J i a b x) :
    Swift (U.data i) (Y i) N J ((b:ℤ)-a) (J*d) ((x+a:ℕ):ℤ) := by
  obtain ⟨z,w,hs,hf,h₁,h₂,h₃,h₄⟩ := hr
  refine ⟨_,_,hs.seen,hf,?_,?_⟩
  · change |((w:ℤ)-z)-(b-a)| ≤ _
    rw [abs_le]
    omega
  · change |((x+a:ℕ):ℤ)-z| ≤ _
    rw [mul_add]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [abs_le]
    push_cast at *
    omega

namespace Reserve
variable (H : Reserve U Y J Z)
include H

theorem error (d : ℕ) : 2*((J:ℤ)*d) ≤ 3*M^2*d := by
  have hz : 1 ≤ (Z:ℤ) := by exact_mod_cast H.positive
  have h₁ := mul_le_mul_of_nonneg_right hz (Int.natCast_nonneg J)
  have hm := H.room
  have h₂ : 1 ≤ (J:ℤ) := by exact_mod_cast H.nonempty
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg _)
  nlinarith only [h₁,hm,h₂,sq_nonneg (M-1)]

theorem one (i : ι) (a b N d : ℕ) :
    ((range N).filter (Rapid U Y N d J i a b)).card ≤ N/Z := by
  let S := (range N).filter (Rapid U Y N d J i a b)
  rcases S.eq_empty_or_nonempty with he|⟨x,hx⟩
  · change S.card ≤ _
    rw [he,card_empty];exact Nat.zero_le _
  let f := fun x : ℕ => x+a
  have hf : Function.Injective f := fun _ _ he => Nat.add_right_cancel he
  apply (Nat.le_div_iff_mul_le H.positive).mpr
  change S.card*Z ≤ _
  rw [← card_image_of_injective _ hf]
  obtain ⟨z,w,hs,_⟩ := (mem_filter.mp hx).2
  refine swift_size H.nonempty H.positive H.room (H.broad i) (hs.seen.fits (H.error d)) ?_
    (W := (b:ℤ)-a) ?_
  · intro x hx y hy
    obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hy
    have := mem_range.mp (mem_filter.mp hx₁).1
    unfold f;omega
  · intro x hx
    obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hx
    exact Rapid.swift (mem_filter.mp hx₁).2

theorem total (N d : ℕ) (R : Finset ℕ) :
    (events U Y N d J R).card ≤ (Fintype.card ι*(R.card*R.card))*(N/Z) := by
  unfold events
  refine (Tree.union_cost _ _ (fun z _ => H.one z.1 z.2.1 z.2.2 N d)).trans ?_
  rw [card_product,card_product,card_univ]

end Reserve
end
end Erdos1183.Tree.Compare

