import Erdos1183.TreeDistant

/-! Integer coordinates shared by every ideal of an incoming source.
The coefficient is bounded by the number of items times the fixed
compatibility parameter. -/

namespace Erdos1183.Tree.Remote
open Finset Terminal Incoming
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {wt : α → ℕ} {d Q h s k x y u v : ℕ} {I J Z : Finset α}

theorem coordinate (hd : 0 < d) (hQ : 0 < Q) (hi : I ∈ source wt d Q h Z) :
    ∃ c ≤ Fintype.card α*h, Q*weight wt I = Q*weight wt Z + c*d := by
  have he := (mem_source.mp hi).2
  have hz : Z ⊆ I := by rw [← he];exact inter_subset_right
  have hm (x : α) (hx : x ∈ I \ Z) :
      d ∣ Q*wt x ∧ Q*(Q*wt x) ≤ h*d := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    by_contra hh
    exact hn (he ▸ mem_inter.mpr ⟨mem_incompatible.mpr hh,hx⟩)
  have hc : ∀ x ∈ I \ Z, ∃ c ≤ h, Q*wt x = c*d := by
    intro x hx
    obtain ⟨⟨c,hc⟩,hl⟩ := hm x hx
    refine ⟨c,?_,hc.trans (Nat.mul_comm _ _)⟩
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.mul_comm c,← hc]
    exact (Nat.le_mul_of_pos_left _ hQ).trans hl
  choose! c hb hc using hc
  refine ⟨∑ x ∈ I \ Z, c x,?_,?_⟩
  · refine (sum_le_sum hb).trans ?_
    rw [sum_const,Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  · have hh : weight wt (I \ Z) + weight wt Z = weight wt I := by
      rw [weight,weight,weight,← sum_union sdiff_disjoint,sdiff_union_of_subset hz]
    rw [← hh,Nat.mul_add,Nat.add_comm,add_right_inj,weight,mul_sum,sum_mul]
    exact sum_congr rfl hc

theorem difference (hd : 0 < d) (hQ : 0 < Q) (hi : I ∈ source wt d Q h Z)
    (hj : J ∈ source wt d Q h Z) :
    ∃ c : ℤ, |c| ≤ (Fintype.card α:ℤ)*h ∧
      (Q:ℤ)*((weight wt I:ℤ)-weight wt J) = c*d := by
  obtain ⟨a,ha,he⟩ := coordinate hd hQ hi
  obtain ⟨b,hb,hf⟩ := coordinate hd hQ hj
  refine ⟨(a:ℤ)-b,?_,?_⟩
  · rw [abs_le];omega
  · have he' : (Q:ℤ)*weight wt I = Q*(weight wt Z:ℤ)+a*(d:ℤ) := by exact_mod_cast he
    have hf' : (Q:ℤ)*weight wt J = Q*(weight wt Z:ℤ)+b*(d:ℤ) := by exact_mod_cast hf
    rw [mul_sub,he',hf',sub_mul]
    omega

theorem stride {b i : ℕ} (hx : x ∈ row b d k) (hy : y ∈ row b d k)
    (hn : x ≠ y) (hk : k ≤ i) : ∃ c : ℤ, c ≠ 0 ∧ |c| ≤ i ∧ (y:ℤ)-x = c*d := by
  obtain ⟨t,ht,rfl⟩ := mem_row.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_row.mp hy
  refine ⟨(q:ℤ)-t,?_,?_,?_⟩
  · exact fun hh => hn (by rw [show q=t by omega])
  · rw [abs_le];omega
  · push_cast
    ring

end Erdos1183.Tree.Remote

