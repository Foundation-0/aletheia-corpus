import Erdos1183.CleanEpochTrace
import Erdos1183.CleanRepeated

/-!
Current and private-copy prices for the concrete first occurrence
of an epoch row. The same original-mask data are used at activation
and in every later role, with a common repeated-term credit.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {J s i h : ℕ} {R : ℝ}
    {κ : ℕ → ℕ → Type*} {p : Epoch s κ} {z : Word s}

theorem gate_positive (J i h : ℕ) (R : ℝ) (hh : 0 < h) :
    gate J i R h = rate i (group i) h := by
  cases h with
  | zero => omega
  | succ _ => rfl

theorem last_gate (J i : ℕ) (R : ℝ) :
    gate J i R (group i) = 1 / root4 i := by
  rw [gate_positive _ _ _ _ (group_pos i), rate,divisor,ite_eq_left (Nat.le_succ _)]

namespace Epoch

theorem short_price [Fintype (κ i h)] [DecidableEq (κ i h)]
    (v : Scale J i s R) (hh : h < group i) (hd : Double (p.key i h)) :
    (p.short J i R z h).demand (v.gate_valid h) ≤ Real.exp (-R*i^2/32) := by
  refine Test.active_bound _ _ _ (Real.exp_pos _).le ?_
  intro hc
  have hs := slope_bounds v.large.1
  have h₀ := (p.origin J i R).prior_support hc
  have hu := v.quota_rate hh.le h₀
  refine le_trans ?_ (v.short_risk hh.le)
  exact Test.demand_shortage _ hd hs.1 hs.2 hu (v.quota_drop hh)

theorem finish_price [Fintype (κ i (group i))] [DecidableEq (κ i (group i))]
    (v : Scale J i s R) (hd : Double (p.key i (group i))) :
    (p.finish J i R z).demand (v.gate_valid (group i)) ≤ Real.exp (-R*i^2/32) := by
  refine Test.active_bound _ _ _ (Real.exp_pos _).le ?_
  intro hc
  have h₀ : quota J i s R (group i) ≤ ((p.origin J i R).mask (group i)).card :=
    hc _ (Nat.lt_succ_self _)
  have hp : gate J i R (group i) ≤ 1/2 := by
    rw [gate_positive _ _ _ _ (group_pos i)]
    exact (rate_bounds v.large.sixteen _ _).2
  have hs : R*i^2 ≤ ((p.origin J i R).mask (group i)).card * gate J i R (group i) := by
    linarith only [v.support_area h₀,v.area]
  have he := v.error_credit
  unfold originCredit at he
  have hm : (quotaErrors R i:ℝ) ≤ R*i^2 / 2 := by linarith only [he,v.area]
  rw [neg_mul]
  exact Test.demand_settle _ hp hd hs hm

end Epoch

namespace Scale

theorem origin_paid (v : Scale J i s R) :
    originCredit R i ≤ ((quota J i s R (group i)-4:ℕ):ℝ) *
        (gate J i R (group i)/2) := v.support_credit le_rfl

theorem retained_margin (v : Scale J i s R) :
    R / (4096*i) ≤ (quotaErrors R i:ℝ)/2 := by
  have hi : (0:ℝ) < i := by exact_mod_cast v.large.1
  have h₁ : 4 ≤ R / (1024*i) := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [v.mass])
  have h₂ : R / (1024*i) < (quotaErrors R i:ℝ) + 1 := Nat.lt_floor_add_one _
  have he : R / (4096*i) = R / (1024*i) / 4 := by field_simp; ring
  linarith only [h₁,h₂,he]

end Scale
end
end Erdos1183.Near.Schedule
