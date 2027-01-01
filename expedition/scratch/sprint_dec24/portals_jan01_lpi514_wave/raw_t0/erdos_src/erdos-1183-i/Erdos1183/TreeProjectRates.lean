import Erdos1183.TreeFinalTransfer
import Erdos1183.CleanPlusBits
import Erdos1183.TerminalMenuCost
import Erdos1183.TerminalFlavor
import Erdos1183.CleanSiteSeed

/-! Uniform price of projecting all sign labels through the common,
coarser observation at band idx n + 3. -/

namespace Erdos1183.Tree.Compare.Clock.Labels
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Recipe.Tuning
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {H n i j a B m R τ : ℕ} {v : Kit H} {U : Layout} {F : Profile B}

theorem raw (U : Layout) (a : ℕ) : (∏ j ∈ range a, U.R j) ≤ U.D a := by
  induction a with
  | zero => simp [U.first]
  | succ a ih =>
    rw [prod_range_succ,U.next]
    exact Nat.mul_le_mul_right _ (ih.trans (Nat.le_mul_of_pos_right _ (U.ppos a)))

def load (v : Kit H) (i : ℕ) := Layout.signLoad v.book (back (i+3)) (i+1)

theorem charge (v : Kit H) :
    ∀ᶠ i in atTop, Bits (load v i) (Layout.trialCost (cost (i+3)) (i+1)) := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Layout.book_size_back v)
  filter_upwards [eventually_ge_atTop k] with i hi
  let b := cost (i+3)
  have ha := hk (i+1) (by omega) _ le_rfl (i+1) (by omega)
  have hh : Bits (∏ j ∈ range (i+1), v.book.P j) (b*(i+1)) := by
    have hv := Bits.uniform (S := range (i+1)) (f := v.book.P)
      (fun j hj => ha.slots j (mem_range.mp hj))
    rwa [card_range] at hv
  have hc := ((Bits.refl 1).mul hh).mul (ha.base.sub (raw ..))
  refine hc.mono ?_
  have hy : b*(i+1) ≤ Layout.aliasCost b (i+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  change 1+b*(i+1)+b ≤ Layout.trialCost b (i+1)
  unfold Layout.trialCost Layout.poolCost
  omega

theorem trial_low (R : ℕ) :
    ∀ᶠ i in atTop, Layout.trialCost (cost (i+3)) (i+1)*R ≤ 2^i := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Layout.trialCost_small (by decide : 0 < 2))
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (2*R+1)] with i hi hr
  have hh := hk (i+1) (by omega) (i+1)
    ((show i+1 ≤ i+1+2 by omega).trans (Layout.index_cost _))
  exact ((show Bits (Layout.trialCost (cost (i+3)) (i+1)) ((i+1)/2)
    from hh).mul (Bits.nat R)).mono (by omega)

theorem seed_low (τ : ℕ) : ∀ᶠ i in atTop, seedEpoch τ i ≤ i := by
  filter_upwards [Time.power_order (2*τ+2) 0 2 (by decide),rank_weak 1 1] with i h₀ h₁
  rw [pow_zero,mul_one] at h₀
  rw [pow_one,one_mul] at h₁
  exact (epoch_le (by unfold powerIndex;omega : τ < powerIndex i/2)).trans
    ((Nat.div_le_self _ _).trans ((powerIndex_low i).trans (by omega)))

structure Scale (v : Kit H) (τ R n : ℕ) : Prop where
  large : 3 ≤ lg n
  digits : 2*(idx n+4)+4 ≤ units (lg n) R
  room : load v (idx n) ≤ 2^units (lg n) R
  early : seedEpoch τ (idx n) ≤ idx n

theorem scales (v : Kit H) (τ : ℕ) (hr : 0 < R) :
    ∀ᶠ n in atTop, Scale v τ R n := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [hi.eventually (trial_low R),hi.eventually (charge v),
    hi.eventually (pow_small (12*R) 1),hi.eventually (seed_low τ),
    lg_large.eventually (eventually_ge_atTop 3)] with n hu hv hj he hl
  have hh : 2^(idx n) ≤ lg n := lg_lo (by omega)
  have hd : ∀ x, x*R ≤ 2^(idx n) → x ≤ units (lg n) R := fun x hx =>
    ((Nat.le_div_iff_mul_le hr).mpr (hx.trans hh)).trans (Nat.le_succ _)
  refine ⟨hl,hd _ ?_,(hv.mono (hd _ hu)).le,he⟩
  rw [pow_one] at hj
  refine le_trans ?_ hj
  rw [show 12*R*(idx n+1) = 12*(idx n+1)*R by ring]
  exact Nat.mul_le_mul_right _ (by omega)

end
end Erdos1183.Tree.Compare.Clock.Labels
