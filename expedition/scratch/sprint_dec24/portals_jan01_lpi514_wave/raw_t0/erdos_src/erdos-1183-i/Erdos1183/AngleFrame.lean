import Erdos1183.AngleChannel

/-! A complete colour key can only collide when every channel agrees.
The displacement is the sum of the changes of actual digits. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {ι β : Type*} [Fintype ι] {key : ℤ → β} {d X N H Z : ℤ}


structure Frame (ι : Type*) [Fintype ι] (M : ℤ) (key : ℤ → β) where
  data : ι → Channel M
  agree : ∀ a : Pair, key a.u = key a.v → ∀ i, (data i).Agrees a
  sum : ∀ a : Pair, key a.u = key a.v → a.offset = ∑ i, (data i).weight a

namespace Frame

variable (U : Frame ι M key) {a a' a'' : Pair} {A A' : ℤ}

def ok (d : ℤ) (a : Pair) := ∀ i, ¬ (U.data i).Bad d a

theorem close (hd : 0 ≤ d) (he : key a.u = key a.v) (ho : U.ok d a)
    (hh : |a.offset| ≤ 3*M^2*d) : a.u = a.v := by
  have h0 : a.offset = 0 := by
    rw [U.sum a he]
    apply sum_eq_zero
    intro i _
    let C := U.data i
    have hn : |a.u-a.u| ≤ M*d := by
      have hm := C.control.mpos
      rw [sub_self,abs_zero]; positivity
    have hz := (C.reliable (U.agree a he i) hn (ho i)).close C.control hd C.pos hh
    change (C.D:ℤ)*a.p C.D (radix C.p) = 0
    rw [hz,mul_zero]
  exact (sub_eq_zero.mp h0).symm

theorem aligned (h : Gaps M r s) (hd : 0 ≤ d)
    (ha : |a.u-X| ≤ M*d) (hb : |a'.u-X| ≤ M*d) (hc : |a''.u-X| ≤ M*d)
    (he : key a.u = key a.v) (he' : key a'.u = key a'.v) (he'' : key a''.u = key a''.v)
    (ho : U.ok d a) (ho' : U.ok d a') (ho'' : U.ok d a'')
    (hs : |Gaps.form r s a.offset a'.offset a''.offset| ≤ 3*M^2*d) :
    a.offset = a'.offset ∧ a.offset = a''.offset := by
  have hh (i : ι) : (U.data i).weight a = (U.data i).weight a' ∧
      (U.data i).weight a = (U.data i).weight a'' := by
    let C := U.data i
    have h0 := U.agree a he i
    have h1 := U.agree a' he' i
    have h2 := U.agree a'' he'' i
    obtain ⟨hx,hy⟩ := h.same_digit C.control hd C.pos C.gap
      (C.reliable h0 ha (ho i)) (C.reliable h1 hb (ho' i)) (C.reliable h2 hc (ho'' i))
      h0.2 h1.2 h2.2 hs
    exact ⟨congrArg (fun z => (C.D:ℤ)*z) hx,congrArg (fun z => (C.D:ℤ)*z) hy⟩
  rw [U.sum a he,U.sum a' he',U.sum a'' he'']
  exact ⟨sum_congr rfl (fun i _ => (hh i).1),sum_congr rfl (fun i _ => (hh i).2)⟩


def safe (d : ℤ) (pairs : Finset (ℤ × ℤ)) (x : ℤ) :=
  ∀ v ∈ pairs, U.ok d (shifted v.1 v.2 x)

theorem rare {T : Finset ℤ} (pairs : Finset (ℤ × ℤ))
    (hn : 0 ≤ N) (hh : 0 ≤ H) (hd : d ≤ H*N)
    (hu : ∀ i, Z ≤ (U.data i).Z)
    (hspan : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ N)
    (ht : ∀ x ∈ T, ¬ U.safe d pairs x) :
    (T.card : ℤ)*Z ≤ (pairs.card:ℤ)*Fintype.card ι*((16+112*H)*N) := by
  rcases T.eq_empty_or_nonempty with e | ⟨x,hx⟩
  · rw [e,card_empty,Nat.cast_zero,zero_mul]; positivity
  have hw (x : ℤ) (hx : x ∈ T) :
      ∃ v ∈ pairs ×ˢ (univ : Finset ι), (U.data v.2).Bad d (shifted v.1.1 v.1.2 x) := by
    have h := ht x hx
    unfold safe ok at h
    push Not at h
    obtain ⟨v,hv,i,hi⟩ := h
    exact ⟨(v,i),mem_product.mpr ⟨hv,mem_univ _⟩,hi⟩
  obtain ⟨tag,_,_⟩ := hw x hx
  have : Nonempty ((ℤ × ℤ) × ι) := ⟨tag⟩
  choose! f hf hf' using hw
  have hb : ((T.image f).card:ℤ) ≤ (pairs.card:ℤ)*Fintype.card ι := by
    have hc := card_le_card (image_subset_iff.mpr hf)
    rw [card_product,card_univ] at hc
    exact_mod_cast hc
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (show 0 ≤ (16+112*H)*N by positivity))
  apply fiber_count f
  intro v _
  apply le_trans (mul_le_mul_of_nonneg_left (hu v.2) (Int.natCast_nonneg _))
  apply (U.data v.2).rare (A := v.1.1) (A' := v.1.2) hn hh hd
  · exact fun _ ha _ hb => hspan _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    rw [← he]
    exact hf' y hy

end Frame
end
end Erdos1183.Angle
