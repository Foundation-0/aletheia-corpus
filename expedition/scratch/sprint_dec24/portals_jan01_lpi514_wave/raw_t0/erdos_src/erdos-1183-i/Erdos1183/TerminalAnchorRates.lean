import Erdos1183.TerminalAnchorWindow

/-! A fixed fair letter plus four prescribed fast-channel matches
costs at most the inverse of the complete class denominator, up
to a fee paid strictly inside the cap margin. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open Word.Layout.Rows
open scoped Classical
noncomputable section

variable {P : World} {i n d t q : ℕ} {J : Finset ℕ}

def tagCount (n q : ℕ) := (n*(q*n))^4
def basicCost (U : Layout) (i : ℕ) := U.invoice (back i) i * 2
def fourCost (U : Layout) (i n : ℕ) :=
  U.invoice (back i) i * (2*(channels (group i)).massLoss n*(U.slot (prior i)).q^2)*2

def Cheap (i d n y : ℕ) := y*2^n*2^(budget i/128) ≤ d

structure Fees (P : World) (i : ℕ) : Prop where
  chosen : On P.H (prior i)
  low : back i ≤ prior i
  divides : (channels (group i)).period ∣ periodSize (prior i)
  full : ∀ d, coeff i d ≤ 2^(budget i*i)
  basic : basicCost P.book i ≤ 2^(budget i/256)
  four : ∀ n ≤ pad i, ∀ q ≤ 2^(4*i),
    tagCount n q * fourCost P.book i n ≤ 2^(budget i/256)

theorem paid {y : ℕ} (h : y*2^n*2^bits i ≤ 2^(budget i/256)*d) :
    Cheap i d n y := by
  unfold Cheap
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(budget i/256) from Nat.pow_pos (by decide))
  refine le_trans ?_ h
  rw [mul_left_comm,← pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold bits;omega))

namespace FixedAt
variable (h : FixedAt P i d t J) (f : Fees P i)
include h

theorem basic : J.card * slow P i d ≤ basicCost P.book i * d := by
  have hh := h.window.plain
  rw [Layout.footprint_card,fast_card] at hh
  unfold basicCost
  rw [mul_assoc]
  exact hh.trans (Nat.mul_le_mul_left _ (Layout.tier_spec h.band).charge)

include f

theorem refined {u : Fin 4 → Fin n} (hu : StrictMono u)
    (hc : (channels (group i)).Matches u d (fast P J)) :
    J.card * coeff i d * slow P i d ≤ fourCost P.book i n * d := by
  have hh := Layout.incidence (Growth.valid _) f.divides hu hc h.window
    (prior_lt (P.ready i h.active).pos) f.low
    (P.kit.place_unit _ (group (fund (prior i)))) (P.kit.mixes f.chosen)
  rw [fast_card] at hh
  unfold fourCost
  rw [mul_assoc _ 2 d]
  exact hh.trans (Nat.mul_le_mul_left _ (Layout.tier_spec h.band).charge)

theorem distant (hn : n + budget i*i ≤ length P i d) : Cheap i d n J.card := by
  apply paid
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(budget i*i) from Nat.pow_pos (by decide))
  have hs := (Nat.mul_le_mul_right (2^bits i)
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn)).trans h.sized.lower
  calc
    _ = J.card * (2^(n+budget i*i)*2^bits i) := by rw [pow_add];ring
    _ ≤ J.card * (slow P i d * coeff i d) := Nat.mul_le_mul_left _ hs
    _ = J.card * slow P i d * coeff i d := by ring
    _ ≤ _ := Nat.mul_le_mul (h.basic.trans (Nat.mul_le_mul_right _ f.basic)) (f.full _)

end FixedAt
end
end Erdos1183.Terminal.Run.Anchor
