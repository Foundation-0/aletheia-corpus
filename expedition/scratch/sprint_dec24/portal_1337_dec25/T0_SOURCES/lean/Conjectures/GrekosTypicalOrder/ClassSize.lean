import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Set.Basic
import Conjectures.GrekosTypicalOrder.Modular

/-!
# Class-and-size obstruction to a four-term sum

Let `F ⊆ [0, Φ]` be a finite-range set in which `b` is alone in its class modulo `q`, let
`I ⊆ [0, Z]` consist of elements in the class `c` modulo `q`, and let `n ≡ b + 3c` with
`c ≢ b` and `2Z + 2Φ < n`.  Then `n` is not a sum of four elements of `(F ∪ I) \ {b}`.

Reason: with at most two terms from `I` (and `Φ ≤ Z`) the sum is at most `2Z + 2Φ < n`; with three terms
from `I` the fourth is in the class of `b`, hence equals `b`; four terms from `I` would give
`c ≡ b`.  (This is the counting step behind `gap.md`, "Why replacements are needed".)
-/

namespace GrekosTypicalOrder

/-- Class-and-size obstruction. -/
theorem not_four_sum_of_class_size {F I : Set ℕ} {q b c n Φ Z : ℕ}
    (hF : ∀ x ∈ F, x ≤ Φ) (hI : ∀ x ∈ I, x ≤ Z ∧ x ≡ c [MOD q])
    (halone : ∀ e ∈ F, e ≡ b [MOD q] → e = b) (hbc : ¬ b ≡ c [MOD q])
    (hn : n ≡ b + 3 * c [MOD q]) (hΦZ : Φ ≤ Z) (hsize : 2 * Z + 2 * Φ < n)
    {x y z w : ℕ} (hx : x ∈ (F ∪ I) \ {b}) (hy : y ∈ (F ∪ I) \ {b})
    (hz : z ∈ (F ∪ I) \ {b}) (hw : w ∈ (F ∪ I) \ {b}) :
    x + y + z + w ≠ n := by
  intro hs
  -- each term is either in `I` (class `c`, `≤ Z`) or in `F` (`≤ Φ`, and `≠ b`)
  have key : ∀ t ∈ (F ∪ I) \ {b}, (t ∈ I) ∨ (t ∈ F ∧ t ≠ b) := by
    intro t ht
    rcases ht with ⟨h1 | h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl h1
  rcases key x hx with hx' | hx' <;> rcases key y hy with hy' | hy' <;>
    rcases key z hz with hz' | hz' <;> rcases key w hw with hw' | hw'
  · -- four in `I`: `4c ≡ b + 3c`
    have h1 := (hI x hx').2; have h2 := (hI y hy').2
    have h3 := (hI z hz').2
    have := fourth_in_class hn hs h1 h2 h3
    have h4 := (hI w hw').2
    exact hbc (h4.symm.trans this |>.symm)
  · -- x y z in I, w in F
    have := fourth_in_class hn hs (hI x hx').2 (hI y hy').2 (hI z hz').2
    exact hw'.2 (halone w hw'.1 this)
  · have hs' : x + y + w + z = n := by omega
    have := fourth_in_class hn hs' (hI x hx').2 (hI y hy').2 (hI w hw').2
    exact hz'.2 (halone z hz'.1 this)
  · have := hI x hx'; have := hI y hy'
    have := hF z hz'.1; have := hF w hw'.1
    omega
  · have hs' : x + z + w + y = n := by omega
    have := fourth_in_class hn hs' (hI x hx').2 (hI z hz').2 (hI w hw').2
    exact hy'.2 (halone y hy'.1 this)
  · have := hI x hx'; have := hI z hz'
    have := hF y hy'.1; have := hF w hw'.1
    omega
  · have := hI x hx'; have := hI w hw'
    have := hF y hy'.1; have := hF z hz'.1
    omega
  · have := hI x hx'
    have := hF y hy'.1; have := hF z hz'.1; have := hF w hw'.1
    omega
  · have hs' : y + z + w + x = n := by omega
    have := fourth_in_class hn hs' (hI y hy').2 (hI z hz').2 (hI w hw').2
    exact hx'.2 (halone x hx'.1 this)
  · have := hI y hy'; have := hI z hz'
    have := hF x hx'.1; have := hF w hw'.1
    omega
  · have := hI y hy'; have := hI w hw'
    have := hF x hx'.1; have := hF z hz'.1
    omega
  · have := hI y hy'
    have := hF x hx'.1; have := hF z hz'.1; have := hF w hw'.1
    omega
  · have := hI z hz'; have := hI w hw'
    have := hF x hx'.1; have := hF y hy'.1
    omega
  · have := hI z hz'
    have := hF x hx'.1; have := hF y hy'.1; have := hF w hw'.1
    omega
  · have := hI w hw'
    have := hF x hx'.1; have := hF y hy'.1; have := hF z hz'.1
    omega
  · have := hF x hx'.1; have := hF y hy'.1; have := hF z hz'.1; have := hF w hw'.1
    omega

end GrekosTypicalOrder
