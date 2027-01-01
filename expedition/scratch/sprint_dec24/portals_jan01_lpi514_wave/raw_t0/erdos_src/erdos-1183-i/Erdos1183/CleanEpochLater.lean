import Erdos1183.CleanEpochCost

/-!
At an ordinary later gate the only possibilities are a same-prefix
actual comparison, erasure, and a one-group live promotion. The last
case has its own independent support price.
-/
namespace Erdos1183.Near.Schedule.Epoch
open Finset Law
open scoped Classical
noncomputable section

variable {J s i t d : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*}
    {p : Epoch s κ} {z : Word s} {q : State s}

def later (p : Epoch s κ) (i : ℕ) (R : ℝ) (d : ℕ) :=
  p.step i R (i+(d+1))

def currentRate (i d h : ℕ) := rate (i+(d+1)) (group (i+(d+1))) h

def oldTest (p : Epoch s κ) (i : ℕ) (R : ℝ) (z : Word s) (d : ℕ) (q : State s) :=
  (p.later i R d).eraseTest q z (allowance (quotaErrors R i) d)
    (allowance (quotaErrors R i) (d+1)) (p.key (i+(d+1)) q.level)

def newTest (p : Epoch s κ) (i : ℕ) (R : ℝ) (z : Word s) (d : ℕ) (q : State s) :=
  (p.later i R d).refreshTest q z (allowance (quotaErrors R i) d)
    (allowance (quotaErrors R i) (d+1)) (p.key (i+(d+1)) (group (i+(d+1))))

def laterPrice (R : ℝ) (i d : ℕ) :=
  Real.exp (-(quotaErrors R i:ℝ)/(64 * (((d+1:ℕ):ℝ)+1)^2))

theorem rate_ok (v : Scale J i s R) (d h : ℕ) : currentRate i d h ∈ Set.Icc (0:ℝ) 1 :=
  rate_valid (v.large.sixteen.trans (Nat.le_add_right _ _)) _ _

theorem old_price [Fintype (κ (i+(d+1)) q.level)] [DecidableEq (κ (i+(d+1)) q.level)]
    (v : Scale J i s R) (hw : q.level ≤ group i+1)
    (hd : Double (p.key (i+(d+1)) q.level)) :
    (p.oldTest i R z d q).demand (rate_ok v d q.level) ≤ laterPrice R i d := by
  have hm : 1 ≤ quotaErrors R i := le_trans (by decide) v.error_min
  exact (Step.erase_risk _ hd (v.large.later_gap hw hm)).trans (drop_risk _ _)

variable [Fintype (κ (i+(d+1)) (group (i+(d+1))))]
    [DecidableEq (κ (i+(d+1)) (group (i+(d+1))))]

theorem same_price (v : Scale J i s R) (hw : q.level ≤ group i + 1)
    (he : q.level = group (i+(d+1))) (hd : Double (p.key (i+(d+1)) (group (i+(d+1))))) :
    (p.newTest i R z d q).demand (rate_ok v d (group (i+(d+1)))) ≤ laterPrice R i d := by
  have hm : 1 ≤ quotaErrors R i := le_trans (by decide) v.error_min
  exact (Step.same_risk (g := p.later i R d) (q := q) (z := z) (rate_ok v d (group (i+(d+1)))) hd (v.large.later_gap (show group (i+(d+1)) ≤ group i+1 by rw [← he]; exact hw) hm)).trans (drop_risk _ _)

theorem promoted_price (v : Scale J i s R) (ha : group i ≤ q.level)
    (he : q.level < group (i+(d+1))) (hl : i+(d+1) ≤ i + live i)
    (hd : Double (p.key (i+(d+1)) (group (i+(d+1))))) :
    (p.newTest i R z d q).demand (rate_ok v d (group (i+(d+1)))) ≤
      Real.exp (-(promotionCredit R (i+(d+1)))/32) := by
  let t := i+(d+1)
  have ht : i ≤ t := Nat.le_add_right _ _
  have hs := rate_bounds (v.large.sixteen.trans ht) (group t) (group t)
  have h₀ : currentRate i d (group t) = 1 / root4 t := by
    change rate t (group t) (group t) = _
    rw [rate,divisor,ite_eq_left (Nat.le_succ _)]
  have h₁ : promotionCredit R t ≤ trigger R i * currentRate i d (group t) := by
    rw [h₀]
    refine (promotion_credit ht v.root).trans ?_
    exact mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) (half_le_self
      (div_nonneg zero_le_one (root4_pos _).le)) (by positivity) (by positivity)
  have h₂ : (allowance (quotaErrors R i) (d+1):ℝ) ≤
      trigger R i * currentRate i d (group t) / 2 :=
    (promotion_fits v.large.sixteen ht (hl.trans v.large.live_le) v.pos.le).trans
      (div_le_div_of_nonneg_right h₁ (by norm_num))
  have hw : (p.later i R d).last ≤ q.level+1 :=
    (live_width hl).trans (Nat.succ_le_succ ha)
  refine (Step.promotion_risk (g := p.later i R d) (q := q) _ hs.2 hd he
    (fun _ => hw) h₂).trans ?_
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h₁) (by norm_num))

end
end Erdos1183.Near.Schedule.Epoch
