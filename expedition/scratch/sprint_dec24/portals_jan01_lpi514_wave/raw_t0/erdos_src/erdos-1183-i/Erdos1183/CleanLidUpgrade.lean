import Erdos1183.CleanLidPrice
import Erdos1183.CleanLidList

/-!
Disclosure transport for a literal list. Given any old code that
determines the old W observations on the requested sites, only
the extra exact digits and the choice of anchor need be counted.
-/
namespace Erdos1183.World.Lid
open Finset Filter Near Near.Schedule Growth Growth.Time Growth.Design
open Word Erdos1183.Row
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {T : Finset Ray} {J i e m : ℕ}
    {w : P.phase.Alphabet S J 0} {r q : Ray} {β γ : Type*}

def paid (P : World) (i : ℕ) :=
  ∀ e, Bits ((pad i+1)*Layout.Rows.supplement P.book e i (border i) (pad i+1) (pad i))
    (extraBits i)

theorem paid_eventually {H : ℕ} (v : Kit H) :
    ∀ᶠ B in atTop, ∀ P : World, P.B = B → P.book = v.book → ∀ i > B, paid P i := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp v.supplement_price
  filter_upwards [eventually_ge_atTop a] with B h
  intro P _ he i hi e
  rw [he]
  exact ha _ (h.trans hi.le) _

theorem downgrade (he : raw P e i r = raw P e i q) (j : ℕ) :
    raw P 0 i r j = raw P 0 i q j :=
  Layout.w_eq.mpr ((Layout.w_eq.mp (congrFun he j)).mono le_rfl le_rfl (Nat.zero_le _))

namespace Anchor
variable (h : Anchor P S J i w T)
include h

theorem upgrade {C : Ray → β} {F : Ray → γ} (hp : paid P i)
    (hc : Few T C (2^m))
    (hf : ∀ r ∈ T, ∀ q ∈ T, C r = C q →
      (∀ j, raw P 0 i r j = raw P 0 i q j →
        raw P (P.phase.exacted J) i r j = raw P (P.phase.exacted J) i q j) → F r = F q) :
    Few T F (2^(m+extraBits i)) := by
  rcases T.eq_empty_or_nonempty with ht|hn
  · exact ⟨∅,by simp,by simp [ht]⟩
  let X := fun r : Ray => P.atPos r.x
  let Y := fun r : Ray => (r.d:ℤ)
  let e := P.phase.exacted J
  let B := Layout.Rows.supplement P.book e i (border i) (pad i+1) (pad i)
  have hh : Few T F ((range (pad i+1)).card * (2^m * B)) := by
    refine few_cases _ (fun r j => raw P e i r j = w.val.1) ?_ ?_
    · intro r hr
      obtain ⟨j,hj,he⟩ := h.hit r hr
      exact ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),he⟩
    intro k hk U hu hu'
    have hm := Nat.le_of_lt_succ (mem_range.mp hk)
    have ha : Fixed U (fun r => P.book.W P.top e (Layout.start X Y k r)) := by
      intro r hr q hq
      have hv := (hu' r hr).trans (hu' q hq).symm
      simpa only [raw,Layout.line,min_eq_left hm,Layout.start,X,Y] using hv
    have rows := ((h.lines hn).restrict hu).rows hm ha
    have he := rows.upgrade_exact (F := F) (hc.restrict hu)
    rw [Fintype.card_fin] at he
    apply he
    intro r hr q hq hq' more
    apply hf r (hu hr) q (hu hq) hq'
    intro j
    let z : Fin (pad i+1) := ⟨min j (pad i),Nat.lt_succ_of_le (min_le_right ..)⟩
    have hz := more z
    rw [Layout.shift,Layout.shift] at hz
    exact hz
  rw [card_range] at hh
  refine hh.mono ?_
  rw [pow_add,mul_left_comm]
  exact Nat.mul_le_mul_left _ (hp e)

end Anchor
end
end Erdos1183.World.Lid
