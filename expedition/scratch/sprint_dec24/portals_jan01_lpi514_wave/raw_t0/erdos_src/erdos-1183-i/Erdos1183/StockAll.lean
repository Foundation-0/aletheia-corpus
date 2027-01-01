import Erdos1183.StockGrouping
import Erdos1183.StockMenu

/-! A uniform per-anchor tail, independent of all earlier error tags. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type} [Fintype α] {R : α → Record} {μ : Law α} {G : Finset Ray} {A B D U e w h q Q g : ℕ} {c : ℝ}
    {M : Finset ℕ} {r : Ray}
variable {C : ℕ} {o : ℕ} {b : P.phase.Alphabet S (P.day n) 0}
    (hc : P.Conditions C)
    (hb : P.Batch (P.day n) S (Lid.bands P (P.day n)))
    (hl : P.Ledger S (n+1) (P.beginSign (n+1)) (P.day (n+1)) (P.day (n+1)) R μ)
    (hi : i ∈ Lid.bands P (P.day n)) (h₀ : Rates i)

include hc hb hl
theorem per_key (hr : Ready P.B) (b : P.phase.Alphabet S (P.day n) 0) :
    μ.P {a | ¬ fits P S (P.day n) b R a} ≤ Levy.prune (P.day n) := by
  let F (q : Check) := overflow P S (P.day n) q.1.1 q.1.2.1 q.1.2.2 b q.2 R
  have he (a) (ha : a ∈ {a | ¬ fits P S (P.day n) b R a}) :
      ∃ q ∈ menu P (P.day n), a ∈ F q := by
    change ¬ fits P S (P.day n) b R a at ha
    unfold fits at ha
    push Not at ha
    obtain ⟨i,hi,m,hm,h,hh,t,ht,hb'⟩ := ha
    exact ⟨⟨(i,m,h),t⟩,mem_sigma.mpr ⟨(triple hb).mpr ⟨hi,hm,hh⟩,ht⟩,hb'⟩
  have hu (q) (hq : q ∈ menu P (P.day n)) :
      μ.P (F q) ≤ Real.exp (-((2*moment (P.day n):ℕ):ℝ)) := by
    obtain ⟨hw,ht⟩ := mem_sigma.mp hq
    have hi := ((triple hb).mp hw).1
    exact bill hc hb hl hi (hr _ (high_bands _ _ _ hi)).1 ht b
  refine ((μ.union_bound _ F he).trans (sum_le_sum hu)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hm : ((menu P (P.day n)).card:ℝ) ≤ 2^(moment (P.day n)) := by
    exact_mod_cast (menu_count hb).le
  exact (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans
    (Levy.balance (t := moment (P.day n)) (by omega))
end Stock
end World
end
end Erdos1183
