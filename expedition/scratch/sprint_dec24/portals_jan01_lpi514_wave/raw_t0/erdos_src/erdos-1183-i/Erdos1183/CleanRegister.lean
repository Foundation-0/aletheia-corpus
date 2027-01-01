import Erdos1183.CleanBoardFresh

/-!
An old process is priced by its individual selected-hit bounds. A
residual supermask probability multiplied by its corresponding old
bound can exceed the nominal supermask density by a factor i.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Register (γ Y : Type*) where
  origin : γ → ℕ
  stop : ℕ
  startOf : ℕ → ℕ
  A : ℕ → ℝ
  hit : γ → ℕ → Set Y
  mass : γ → ℕ → ℝ
  residual : γ → ℕ → ℝ
  nn : ∀ u, 0 ≤ A u
  basic : ∀ j u, 0 ≤ residual j u ∧ 0 ≤ mass j u
  restored : ∀ j u, residual j u * mass j u ≤ origin j * Zrate (startOf u)

variable {s : ℕ} {ι γ Y : Type*} {κ : ℕ → ℕ → Type*}

theorem all_density_nn {R : ℝ} (h : 0 ≤ R) (u l : ℕ) : 0 ≤ density R u l := by
  unfold density inflate finalRate
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => Nat.cast_nonneg _)

namespace Register
variable (c : Register γ Y)

def fees : Fees γ Y where
  times j := Ioc (c.origin j + live (c.origin j)) c.stop
  hit := c.hit
  weight j u := c.residual j u *
    (density (c.A u) u (group (c.origin j)) / Zrate (c.startOf u))
  mass := c.mass
  weight_nn j u _ := mul_nonneg (c.basic j u).1
    (div_nonneg (all_density_nn (c.nn _) _ _) (Zrate_pos _).le)
  mass_nn j u _ := (c.basic j u).2

theorem combined (j : γ) (u : ℕ) :
    c.fees.weight j u * c.mass j u ≤
      c.origin j * density (c.A u) u (group (c.origin j)) := by
  rw [fees]
  dsimp only
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (c.restored j u)
    (div_nonneg (all_density_nn (c.nn _) _ _) (Zrate_pos _).le)).trans_eq ?_
  rw [mul_assoc,mul_div_cancel₀ _ (Zrate_pos _).ne']

end Register

namespace Board

variable [DecidableEq ι] {a : Board s ι κ} {p : Bank ι} {S : Sites s}
    {c : Register γ Y} {y : Y} {key : Fin s → γ}

structure Recorded (a : Board s ι κ) (p : Bank ι) (c : Register γ Y)
    (y : Y) (key : Fin s → γ) (S : Sites s) : Prop where
  stop : c.stop = a.t
  schedule : c.A = a.A
  growth : ∀ u ∈ a.event.times, a.A u ≤ a.A a.i * 2^(1+(u-a.i)/64)
  unique : Set.InjOn key ↑(univ \ S)
  origin : ∀ j ∉ S, c.origin (key j) = a.i
  occurs : ∀ j ∉ S, ∀ u ∈ a.event.times, a.allowed u j → y ∈ c.hit (key j) u
  price : ∀ j ∉ S, ∀ u ∈ a.event.times,
    (∏ i ∈ a.zbits u j, (p i).1) ≤ c.residual (key j) u

variable [Fintype ι] [DecidableEq γ] {old : Finset ι}

def Recorded.allocated (r : a.Recorded p c y key S) (w : a.Wired p c.startOf)
    (h : a.MainFree old S) (ha : a.actual) :
    (w.actual_term h ha).Allocated c.fees y ((univ \ S).image key) := by
  refine ⟨key,rfl,r.unique,?_,r.occurs,?_,?_,?_,r.growth⟩
  · intro j hj
    change Ioc (c.origin (key j)+live (c.origin (key j))) c.stop =
      Ioc (a.i+live a.i) a.t
    rw [r.stop,r.origin _ hj]
  · intro j hj u hu
    change (∏ i ∈ a.route j u, (p i).1) ≤
      c.residual (key j) u * (density (c.A u) u (group (c.origin (key j))) / Zrate (c.startOf u))
    rw [w.route_value hu,r.origin _ hj,← r.schedule]
    exact mul_le_mul_of_nonneg_right (r.price _ hj _ hu)
      (div_nonneg (all_density_nn (c.nn _) _ _) (Zrate_pos _).le)
  · intro j hj u _
    have he := c.combined (key j) u
    rw [r.origin _ hj,r.schedule] at he
    exact he
  · intro u _
    change 0 ≤ a.A u
    rw [← r.schedule]
    exact c.nn u

end Board
end
end Erdos1183.Near.Schedule
