import Erdos1183.TreeKitMenu

/-! An optional cap with polynomially many log-log bits suffices at
every crossing. Only the minimum node size needs to be increased,
independently of the word or its initial arithmetic cutoff. -/

namespace Erdos1183.Tree.Remote
open Finset Filter Growth Growth.Design Word
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {e₀ : ℕ → ℕ} {L m c i H n A d : ℕ}

def ceiling (A d n : ℕ) := 2^(A*(lg (lg n)+1)^d)

theorem reserve_large (hc : c ≤ i) :
    Remote.reserve c i ≤ 2^(20*(i+1)) := by
  have h := ((Bits.nat 16).mul (Bits.nat c)).mul (Bits.refl i).succ
  exact h.succ.succ.mono (by omega)

theorem overlap_cap (A d : ℕ) :
    ∀ᶠ L in atTop, ∀ n ≥ L, ∀ i, lg n ≤ 2^(20*(i+1)) → ceiling A d n ≤ roomCap i := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (stretch_large (64*(A*21^d+3)) d)
  filter_upwards [(lg_large.comp lg_large).eventually (eventually_ge_atTop (20*(k+1)))]
    with L hL
  intro n hn i hi
  have hm : lg (lg n) ≤ 20*(i+1) := lg_le
    (hi.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have h₁ : 20*(k+1) ≤ lg (lg n) := hL.trans (lg_mono (lg_mono hn))
  have h₂ := hk i (by omega)
  have h₃ : A*(lg (lg n)+1)^d ≤ A*21^d*(i+1)^d := by
    rw [Nat.mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  rw [Nat.mul_assoc,add_mul] at h₂
  have h₄ : 0 < (i+1)^d := Nat.pow_pos (Nat.succ_pos _)
  rw [roomCap,Nat.le_div_iff_mul_le (by decide : 0 < 8),ceiling,
    show (8:ℕ) = 2^3 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (show A*(lg (lg n)+1)^d+3 ≤ leash i by
    unfold leash;omega)

def Small (R : Board α β κ Ω ι) (e₀ : ℕ → ℕ) (L A d : ℕ) :=
  ∀ s, R.Pending e₀ L s → Cap ↥s.P.active (ceiling A d (s.P.length R.wt))

theorem caps (v : Kit H) (h : Small R e₀ L A d)
    (hL : ∀ n ≥ L, ∀ i, lg n ≤ 2^(20*(i+1)) → ceiling A d n ≤ roomCap i) :
    CapAt (global v m R.F.c) R e₀ L := by
  intro s hs i ho t ht
  have hi := Layout.mem_hidden.mp i.property
  obtain ⟨hl,hu⟩ := band_place v hi.2.2
  have h₁ := (overlap_range R.F.positive.2.2.1 hl hu ho).2
  have h₂ := (Nat.le_add_right _ _).trans (h₁.trans (reserve_large hi.2.1))
  exact (h s hs t ht).trans (hL _ hs.big i.val h₂)

end
end Erdos1183.Tree.Remote

