import Erdos1183.TimeEpoch
import Erdos1183.TimeBorder

/-! An actual first exposure for each sign table. Every earlier
edit uses at most the fast prefix through the inverse cutoff. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Time
variable {B J : ℕ}

theorem assign_top (B : ℕ) : Tendsto (fun p => assign (first B p)) atTop atTop := by
  apply front_large.comp
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n] with p hp
  exact (hp.trans ((first_strict B).id_le p)).trans (Nat.le_add_right _ _)

theorem reveals (B i : ℕ) : ∃ p, i < assign (first B p) :=
  ((assign_top B).eventually (eventually_gt_atTop i)).exists

def reveal (B i : ℕ) := Nat.find (reveals B i)
def sign (B i : ℕ) := first B (reveal B i)

theorem assigned_here (B i : ℕ) : i < assign (sign B i) :=
  Nat.find_spec (reveals B i)

theorem reveal_iff : reveal B i ≤ p ↔ i < assign (first B p) :=
  ⟨fun h => (assigned_here B i).trans_le (assign_mono ((first_strict B).monotone h)),
    fun h => Nat.find_min' (reveals B i) h⟩

theorem reveal_mono (B : ℕ) : Monotone (reveal B) :=
  fun _ _ h => reveal_iff.mpr (h.trans_lt (assigned_here _ _))

theorem sign_mono (B : ℕ) : Monotone (sign B) :=
  (first_strict B).monotone.comp (reveal_mono B)

theorem sign_gt (B i : ℕ) : B < sign B i := first_ge .. 
theorem epoch_sign (B i : ℕ) : epoch B (sign B i) = sign B i := epoch_first ..

theorem old_cut (hb : 100 ≤ B) (hi : 0 < i) (ht : B < t) (hs : t < sign B i) :
    t < back i := by
  unfold sign at hs
  cases he : reveal B i with
  | zero =>
    rw [he,first] at hs
    omega
  | succ p =>
    rw [he,first] at hs
    have h1 : ¬ i < assign (first B p) := fun h => by have := reveal_iff.mpr h;omega
    have h2 := mt (assigned (x := first B p+first B p/10) hi).mpr h1
    have h3 := next_small (hb.trans (first_ge B p).le)
    have h4 := first_ge B p
    omega

theorem signed_before : ∀ᶠ B in atTop, ∀ i > B, sign B i ≤ epoch B i := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 epoch_before
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 100] with B hb hh
  intro i _
  have h0 := epoch_gt B i
  have h1 := hk _ (hb.trans h0.le)
  have h2 := next_small (hh.trans h0.le)
  have h3 := epoch_end B i
  have ht : i < assign (epoch B i) := by omega
  exact (first_strict B).monotone (reveal_iff.mpr ht)
end Time
end
end Erdos1183.Growth
