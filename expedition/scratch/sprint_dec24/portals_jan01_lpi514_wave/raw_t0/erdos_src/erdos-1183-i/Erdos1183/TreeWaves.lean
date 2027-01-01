import Erdos1183.TreePressure
import Erdos1183.TreeWordTests

/-! The finite layout identifies the self-deficit band for every
step bigger than the local window. Arithmetic room in that band
follows from the same floor used to pay the crossing. -/

namespace Erdos1183.Tree.Remote
open Finset Filter Growth Growth.Design Word Terminal Incoming
open scoped Classical BigOperators
noncomputable section

variable {H n i m e c a l C F g r k d : ℕ} {v : RunRow} {U : Layout}

theorem locate (hc : c+1 < m)
    (hl : U.D c ≤ v.step) (hu : v.step < U.D (m-1)) :
    ∃ i, c ≤ i ∧ i+1 < m ∧ U.Band i v.step := by
  let X := (range (m-1)).filter fun j => U.D j ≤ v.step
  have hm : c ∈ X := mem_filter.mpr ⟨mem_range.mpr (by omega),hl⟩
  let i := X.max' ⟨_,hm⟩
  have hh : i ∈ X := X.max'_mem _
  have hi := mem_range.mp (mem_filter.mp hh).1
  refine ⟨i,le_max' X _ hm,by omega,by exact_mod_cast (mem_filter.mp hh).2,?_⟩
  have he : v.step < U.D (i+1) := by
    by_cases ht : i+1 = m-1
    · rwa [ht]
    by_contra! h
    have : i+1 ≤ i := le_max' X _ (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
    omega
  exact_mod_cast he

theorem sufficient (hn : 0 < n) (hk : 2*(k+2) ≤ lg n) :
    2*(Nat.sqrt n+1)*2^k ≤ n := by
  have h₁ : 2^(k+2) ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt',← pow_mul,Nat.mul_comm]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk).trans (lg_lo hn)
  have h₂ : 0 < Nat.sqrt n := (Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le h₁
  have hh : 2*(Nat.sqrt n+1)*2^k ≤ Nat.sqrt n*2^(k+2) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (show 2*(Nat.sqrt n+1) ≤ Nat.sqrt n*4 by omega)).trans_eq
      (by ring)
  exact hh.trans ((Nat.mul_le_mul_left _ h₁).trans (by rw [← sq];exact Nat.sqrt_le' _))

theorem Floor.phase_room (u : Floor n C F g r e) (hi : e ≤ i)
    (hk : k ≤ lg n) (hd : d ≤ 319*stretch i) :
    256*(k+1)^2*2^(r+d) ≤ scaleY i := by
  have h₁ := u.leash_bound hi
  unfold demand leash at h₁
  have ht : Bits k (lg (lg n)+1) := hk.trans (lg_hi _).le
  have hu := (((show Bits 256 8 by unfold Bits;decide).mul (ht.succ.pow 2)).mul
    (Bits.refl (r+d)))
  unfold scaleY seed size
  rw [← pow_mul,← pow_mul]
  exact hu.mono (by omega)


theorem Floor.gaps (u : Floor n C F g r e) (hi : e ≤ i)
    (hk : k ≤ lg n) : Bits k (leash i) := by
  have h₁ := u.leash_bound hi
  unfold demand at h₁
  have ht : Bits k (lg (lg n)+1) := hk.trans (lg_hi _).le
  exact ht.mono (by omega)

variable (p : Kit H)

structure Horizon (p : Kit H) (m e a l n : ℕ) : Prop where
  room : max H (max e (max a l)) + 1 < m
  starts : p.book.D (max H (max e (max a l))) ≤ n

theorem Horizon.travel (u : Floor n C F g r e) (t : Horizon p m e a l n)
    (hn : n ≤ v.step) (hu : v.step < p.book.D (m-1))
    (hk : 0 < v.gaps) (hl : v.gaps ≤ lg n) :
    ∃ i, Travel p.book m a l e i v.gaps v := by
  obtain ⟨i,hi,hm,hb⟩ := locate t.room (t.starts.trans hn) hu
  have h₁ : H ≤ i+1 := by omega
  have h₂ := u.gaps (by omega : e ≤ i+1) hl
  refine ⟨i,⟨hm,((p.large (i+1) h₁).short h₂).trans_le (p.tall h₁).1,
    fun ht => p.separate ht h₂,fun ht => p.valid ht hk (u.gaps (by omega) hl)⟩,
    by omega,by omega,by omega,le_rfl,hb⟩

end
end Erdos1183.Tree.Remote

