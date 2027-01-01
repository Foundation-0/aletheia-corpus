import Erdos1183.WorldBatch

/-! Uniform enumeration of physical class headers. The huge step
is charged via the exponent of its tier alone. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}

abbrev Header := ℕ × ℕ × (ℕ × Cut) × ℕ × Role

def headers (t : ℕ) : Finset Header :=
  range (t+1) ×ˢ range (pad t+1) ×ˢ labels t ×ˢ range (pad t+1) ×ˢ univ

theorem role_price : Bits (univ : Finset Role).card 3 := by
  have hu : (univ : Finset Role) = {.fresh,.shortage,.coarse,.current,.promoted} := rfl
  rw [hu]
  unfold Bits
  decide

theorem headers_price (ht : 100 ≤ t) : Bits (headers t).card ((t+1)^6) := by
  have h : Bits (range (pad t+1)).card (t+3) := by
    rw [card_range]
    exact (length_bits (le_refl _)).succ
  have h₁ : Bits (univ : Finset Bool).card 1 := by rw [card_univ,Fintype.card_bool]; exact Bits.refl 1
  have h₂ : Bits (range (t+1)).card (t+1) := by rw [card_range];exact Bits.nat _
  have hr : t+1+(t+3+(t+3+(t+3+(t+3+1))+(t+3+3))) ≤ (t+1)^6 := by
    have hp : (t+1)^2 ≤ (t+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith only [hp,ht]
  simpa only [headers,labels,cuts,card_product] using
    (h₂.mul (h.mul ((h.mul (h.mul (h.mul h₁))).mul (h.mul role_price)))).mono hr

def octave (P : World) (r : Ray) := lg (r.d/P.book.D r.i)

theorem octave_eq (P : World) (r : Ray) : r.tier P = 2^(P.octave r+1) := rfl

theorem octave_bound {r : Ray} (hr : r.Fits P S) : P.octave r ≤ pad r.i := by
  have hd : r.d < P.book.D (r.i+1) := by exact_mod_cast hr.band.high
  have hl := lg_le (hd.trans (P.kit.place (Nat.succ_pos r.i)).2)
  rw [pow_succ] at hl
  exact (lg_mono (Nat.div_le_self _ _)).trans (hl.trans (by unfold pad;omega))

theorem pad_mono (h : i ≤ t) : pad i ≤ pad t :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
end World
end
end Erdos1183
