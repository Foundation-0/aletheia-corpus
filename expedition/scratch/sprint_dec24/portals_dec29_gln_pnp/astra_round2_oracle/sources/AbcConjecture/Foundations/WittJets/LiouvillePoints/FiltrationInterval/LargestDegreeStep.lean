module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationInterval.ClassSplitting
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Heights.LimitSpace.CrossDefect

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights.FiltrationInterval
open HCone Fil Setup
variable {R : Regime} {S : Setup R} {x xm z : S.X} {y : ℕ → S.A.M.F} {T : S.SubobjectSeq}

theorem bν_sub_le (x x' z : S.X) : S.bν x z - S.bν x' z ≤ dist x x' * Heights.nrm z :=
  (S.data.lipschitz_busemann_sub_le_dist_mul infinitePlace_admissible_and_depth_eq_one.1 x x' _).trans_eq (congrArg _ (S.data.ν_nrm _ z infinitePlace_admissible_and_depth_eq_one.1))

theorem bν_smul (t : ℝ≥0) (x z : S.X) : S.bν (t • x) z = t * S.bν x z := S.data.b_smul _ t x _ infinitePlace_admissible_and_depth_eq_one.1

theorem tendsto_level {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  have lim := (TameOperations.tendsto_div_lam S (.of_forall h)).add_const β
  rw [zero_add] at lim
  refine lim.congr' (S.one_le_lam.mono fun i hi => ?_)
  field_simp
  ring

theorem tm_and_neg_mul_dg_le_height (h : S.Adm y) {ϱ : ℝ} (hϱ : 0 < ϱ) (word : ∀ i, S.A.Word (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) : S.Tm T ∧ -(ϱ * S.dg T) ≤ S.ht y := by
  have quot : ∀ᶠ i in (R.U : Filter ℕ), 0 < S.lam i * R.J i ∧ -(ϱ * (S.d.deg (T i) / (S.lam i * R.J i))) ≤
      S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [S.one_le_lam, TameOperations.one_le_J R] with i h₁ h₂
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le i) (by positivity))⟩
    field_simp
  have tm : S.Tm T := by
    refine ⟨word, (S.ht y + 1) / ϱ, ?_⟩
    filter_upwards [quot, (Adm.tendsto_ht h).1.eventually_le_const (lt_add_one _)] with i ⟨pos, hi⟩ bound
    rw [← neg_mul, ← le_div_iff₀ pos, neg_le, le_div_iff₀ hϱ]
    linarith
  exact ⟨tm, le_of_tendsto_of_tendsto (tm.tendsto_deg_div_limitDeg.const_mul ϱ).neg (Adm.tendsto_ht h).1
    (quot.mono fun _ => And.right)⟩

theorem dist_window_le {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0} (hm : S.Rep (fun i => centeredMid (a i) (k i) (y i)) xm.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.Tm fun i => (y i).step (j i)) :
    dist xm (ϱ • S.cl fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.cls fun i => (y i).step (a i)) - val (S.cls fun i => (y i).step (a i + k i))) := by
  have bound := ((tendsto_level hk).mul ((S.ultra.tendsto_val fun i => (y i).step (a i)).sub
    (S.ultra.tendsto_val fun i => (y i).step (a i + k i))).sqrt).add
    (TameOperations.tendsto_div_lam S (f := fun _ => 1) (c := 1) (.of_forall fun _ => by simp))
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto' (tendsto_dist_centered_div_lam hm tm.rep_cl ϱ) bound fun i => ?_
  rw [centeredIndicator, centered_addConst (TameOperations.mass_one S.A), ← centering_smul, ← mul_smul, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_centered_window_le _ _ _ (TameOperations.mass_one S.A) ?_ ?_ _).trans
    (add_le_add le_rfl (hk i))) (Nat.cast_nonneg _)
  · exact_mod_cast (hj i).1
  · rw [NNReal.coe_natCast]
    exact_mod_cast (hj i).2

end AbcFoundations.Heights.FiltrationInterval
