import Erdos1183.CleanLidEvent
import Erdos1183.CleanSitePanel
import Erdos1183.TreeMixed

/-! A late mask on an interval pays a charge at that interval
alone. No count of possible address shapes enters the estimate. -/

namespace Erdos1183.World.Scan
open Finset Filter Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {B H a i j r D R N L m n t C x τ : ℕ} {F : Profile B}
    {A : Setup F} {v : Kit H} {P : World} {S : Finset ℕ}

open Erdos1183.Tree.Defect Law
variable {C₀ : ℕ} {r : Address}

structure GuardRoom (B C₀ n : ℕ) : Prop where
  low : 5 ≤ idx n-C₀
  bits : n^(exponent B+5) ≤ 2^(2^(4*(idx n-C₀)))

theorem guard_room (B C₀ : ℕ) : ∀ᶠ n in atTop, GuardRoom B C₀ n := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [hi.eventually (eventually_ge_atTop (2*C₀+exponent B+10))] with n hn
  have hl : Bits (lg n+1) (idx n+1) := lg_hi _
  have hp : Bits n (lg n+1) := (lg_hi _).le
  refine ⟨by omega,(hp.pow _).mono ?_⟩
  exact (hl.mul (Bits.nat (exponent B+5))).mono (by omega)

def guardHit (z : P.State S C (t+1)) (N L C₀ x n : ℕ) :=
  {ω | L ≤ n ∧ x+n ≤ N+1 ∧ ω ∈ Lid.affected P 5 (P.day (t+1))
    (idx n-C₀) (interval x n) z.read}

def guardBill (z : P.State S C (t+1)) (N L B C₀ : ℕ)
    (ω : z.sample) (x n : ℕ) : ℝ :=
  penalty n (exponent B) (guardHit z N L C₀ x n) ω

theorem guard_nn (z : P.State S C (t+1)) (N L B C₀ : ℕ) :
    ∀ ω x n, 0 ≤ guardBill z N L B C₀ ω x n :=
  fun _ _ _ => penalty_nn ..

theorem guard_price (z : P.State S C (t+1)) (hs : range (N+1) ⊆ S)
    (hr : ∀ n ≥ L, GuardRoom B C₀ n) (x n : ℕ) :
    z.law.P (guardHit z N L C₀ x n) * (n:ℝ)^(exponent B+4) ≤ 2 := by
  by_cases hw : L ≤ n ∧ x+n ≤ N+1
  · have hh := Lid.late_set z.ledger ((window_sub hw.2).trans hs)
      (idx n-C₀) 5
    rw [interval_card] at hh
    have hp := z.law.P_mono (A := guardHit z N L C₀ x n)
      (B := Lid.affected P 5 (P.day (t+1)) (idx n-C₀) (interval x n) z.read)
      (fun _ h => h.2.2)
    refine (mul_le_mul_of_nonneg_right (hp.trans hh) (by positivity)).trans ?_
    rw [mul_comm (n:ℝ),mul_assoc,← pow_succ']
    have hm : (n:ℝ)^(exponent B+5) ≤ 2^(2^(4*(idx n-C₀)):ℕ) := by
      exact_mod_cast (hr _ hw.1).bits
    exact ((mul_le_mul_of_nonneg_left hm
      (by unfold Lid.lateCost; positivity : 0 ≤ Lid.lateCost 5 (idx n-C₀))).trans
      (Lid.lateCost_scaled (hr _ hw.1).low 4)).trans (by norm_num)
  have he : guardHit z N L C₀ x n = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => hw ⟨h.1,h.2.1⟩
  simp [he,Law.P,Law.E,Law.ind,Law.cut]

theorem guard_fixed (z : P.State S C (t+1)) (hs : range (N+1) ⊆ S)
    (hr : ∀ n ≥ L, GuardRoom B C₀ n) :
    Fixed z.law (guardBill z N L B C₀) N 4 := by
  rw [show (4:ℝ) = 2*2 by norm_num]
  exact Budget.penalties (bad := fun _ => guardHit z N L C₀) (k := exponent B)
    (fun _ x _ n _ _ => guard_price z hs hr x n)

end
end Erdos1183.World.Scan
