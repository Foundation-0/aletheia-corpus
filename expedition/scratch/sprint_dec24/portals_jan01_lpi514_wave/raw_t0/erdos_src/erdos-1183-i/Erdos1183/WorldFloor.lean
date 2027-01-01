import Erdos1183.TerminalFlavor
import Erdos1183.WorldSupply

/-! Uniform lower clock threshold for all terminal votes. -/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open scoped Classical
noncomputable section

variable {H B τ C L N U i n t : ℕ} {v : Kit H} {F : Profile B} {A : Setup F}

open Terminal.Run Terminal.Run.Recipe.Tuning
variable {C₀ : ℕ} {b : Bool} {P : World} {S : Finset ℕ}

structure VoteRoom (τ C₀ n : ℕ) : Prop where
  mixed : τ < idx n-C₀
  cost : 32*(idx n-C₀) ≤ horizon (idx n-C₀)+1
  seed : τ < powerIndex (idx n)/2

theorem vote_room (τ C₀ : ℕ) : ∀ᶠ n in atTop, VoteRoom τ C₀ n := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  obtain ⟨k,hk⟩ := eventually_atTop.mp (rank_large.eventually (eventually_ge_atTop 32))
  filter_upwards [hi.eventually (eventually_ge_atTop (k+τ+C₀+1)),
    hi.eventually (power_order (2*(τ+1)) 0 2 (by decide))] with n hn hp
  rw [pow_zero,mul_one] at hp
  refine ⟨by omega,?_,by unfold powerIndex;omega⟩
  have hh := hk (idx n-C₀) (by omega)
  rw [Nat.mul_comm 32]
  exact le_trans (Nat.mul_le_mul_left _ (hh.trans ((Nat.le_succ _).trans
    (Nat.le_self_pow (by decide : (30:ℕ) ≠ 0) _)))) (Nat.le_succ _)

theorem vote_bound (hn : n ≤ N+1) (ht : idx (N+1)+3 < t) :
    idx n+3 < t := (Nat.add_le_add_right (lg_mono (lg_mono hn)) 3).trans_lt ht

theorem seed_bound (hr : VoteRoom τ C₀ n) (hn : n ≤ N+1) (ht : Scan.treeEnd N < t) :
    seedEpoch τ (idx n) < t := by
  exact (epoch_le hr.seed).trans_lt (Scan.before_end hn (max_lt_iff.mp ht).2).2.2

end
end Erdos1183.World
