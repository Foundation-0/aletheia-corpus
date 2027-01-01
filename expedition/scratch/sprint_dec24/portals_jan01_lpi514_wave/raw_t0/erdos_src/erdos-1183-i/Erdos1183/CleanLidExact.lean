import Erdos1183.WorldPorts
import Erdos1183.WordLoad

/-!
The exact lower digits at a supermask epoch separate all physical
sites in a sufficiently short interval. Different epochs are
already independent before reading the lower digits.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word
open scoped Classical
noncomputable section

variable {P : World} {H : Finset ℕ} {u x y t : ℕ}

theorem early_digits {U : Layout} {A e : ℕ} {r s : ℤ}
    (he : U.W A e r = U.W A e s) (ht : t ≤ e)
    (hd : |r-s| < (U.D t:ℤ)) : r = s := by
  have h := Layout.w_eq.mp he
  rcases le_total A t with ha|ha
  · exact Layout.restore le_rfl he h.top
      (fun j hj => h.val _ (Nat.zero_le _) hj (hj.trans_le (ha.trans ht)))
  have hs := Layout.telescope (fun j hj => h.raw j (Nat.zero_le _) (lt_of_lt_of_le hj ha))
  have hz : (∑ j ∈ range t, U.diff r s j) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    rw [Layout.diff,h.val _ (Nat.zero_le _) (hj'.trans_le ha) (hj'.trans_le ht),sub_self,mul_zero]
  rw [hz,zero_add] at hs
  by_contra hn
  have hv : U.Q t r - U.Q t s ≠ 0 := by
    intro hq
    rw [hq,mul_zero] at hs
    exact hn (sub_eq_zero.mp hs)
  have hp : 1 ≤ |U.Q t r-U.Q t s| := by
    have := abs_pos.mpr hv
    omega
  rw [hs,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at hd
  exact hd.not_ge (le_mul_of_one_le_right (Int.natCast_nonneg _) hp)

theorem stamps (sel : ℕ → ℕ) (ht : ∀ x ∈ H, t ≤ exacted (epoch P.B (sel x)))
    (hd : ∀ x ∈ H, ∀ y ∈ H, |(x:ℤ)-y| < (P.book.D t:ℤ)) :
    Set.InjOn (fun x => (epoch P.B (sel x),P.phase.name (sel x) 0 x)) ↑H := by
  intro x hx y hy he
  obtain ⟨hu,hw⟩ := Prod.mk.inj he
  have hs := (Prod.mk.inj hw).1
  change P.book.W P.top (exacted (epoch P.B (sel x))) (P.atPos x) =
    P.book.W P.top (exacted (epoch P.B (sel y))) (P.atPos y) at hs
  rw [← hu] at hs
  have hv : P.atPos x = P.atPos y := early_digits hs (ht x hx) (by
    simpa only [atPos,Phase.place,add_sub_add_left_eq_sub] using hd x hx y hy)
  simpa [atPos,Phase.place] using hv

end
end Erdos1183.World.Lid
