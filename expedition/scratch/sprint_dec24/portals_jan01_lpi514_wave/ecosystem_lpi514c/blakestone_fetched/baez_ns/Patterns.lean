import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory Real Set Filter
open scoped BigOperators ENNReal Topology
namespace PatternTests

/-!
The coefficient-to-ball comparison is a deterministic inequality. In the
application the maps give the L² errors on pairwise disjoint balls. The
probability lemmas below take the Gaussian tail inequality as input.
-/

def score (L r : ℝ) := max (1-L*r) 0

/-- Norm of the nonnegative local scores, with no loss in the number of balls. -/
def hits {ι : Type*} [Fintype ι] (L : ℝ) (x : ι → ℝ) :=
  Real.sqrt (∑ i, (score L (x i))^2)

theorem score_change (L x y : ℝ) :
    (score L x - score L y)^2 ≤ L^2 * (x-y)^2 := by
  have H := abs_max_sub_max_le_abs (1-L*x) (1-L*y) 0
  have h := sq_le_sq.mpr H
  unfold score
  exact h.trans_eq (by ring)

variable {ι : Type*} [Fintype ι]

theorem hits_sq (L : ℝ) (x : ι → ℝ) :
    (hits L x)^2 = ∑ i, (score L (x i))^2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem hits_change (L : ℝ) (x y : ι → ℝ) :
    (hits L x - hits L y)^2 ≤ L^2 * ∑ i, (x i - y i)^2 := by
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => score L (x i)) (fun i => score L (y i))
  have h : ∑ i, score L (x i) * score L (y i) ≤ hits L x * hits L y := by
    have nonneg (v : ι → ℝ) : 0 ≤ hits L v := Real.sqrt_nonneg _
    apply le_of_sq_le_sq _ (mul_nonneg (nonneg x) (nonneg y))
    rw [mul_pow, hits_sq, hits_sq]
    exact c
  calc
    _ ≤ ∑ i, (score L (x i) - score L (y i))^2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum, ← hits_sq]
      linarith
    _ ≤ ∑ i, L^2 * (x i - y i)^2 :=
       Finset.sum_le_sum (fun i _ => score_change L (x i) (y i))
    _ = _ := (Finset.mul_sum ..).symm

theorem lipschitz_bound {X : Type*} [PseudoMetricSpace X]
    (d : X → ι → ℝ) {L σ : ℝ} (hl : 0 ≤ L) (hs : 0 ≤ σ)
    (disjoint : ∀ x y, ∑ i, (d x i - d y i)^2 ≤ σ^2 * dist x y ^ 2) (x y : X) :
    |hits L (d x) - hits L (d y)| ≤ (L*σ) * dist x y := by
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hl hs) dist_nonneg)
  rw [sq_abs, mul_pow, mul_pow, mul_assoc]
  exact (hits_change L (d x) (d y)).trans
    (mul_le_mul_of_nonneg_left (disjoint x y) (sq_nonneg _))

/-- The squared score is bounded by the number of actual matches. -/
theorem match_count (L : ℝ) (hL : 0 ≤ L) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (hits L x)^2 ≤ ((Finset.univ.filter fun i => L*x i < 1).card : ℝ) := by
  rw [hits_sq, ← Finset.sum_boole]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_nonneg hL (hx i)
  by_cases a : L*x i < 1
  · rw [if_pos a, score, max_eq_left (by linarith)]
    nlinarith
  · rw [if_neg a, score, max_eq_right (by linarith)]
    norm_num

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Translate each local event separately. No joint probability lower bound
is needed. In the application each event is obtained by Gaussian reflection. -/
theorem expected_square (d : X → ι → ℝ) (L q : ℝ)
    (int : ∀ i, Integrable (fun x => (score L (d x i))^2) μ)
    (events : ι → Set X) (meas : ∀ i, MeasurableSet (events i))
    (cost : ∀ i, q ≤ μ.real (events i))
    (good : ∀ i x, x ∈ events i → L * d x i ≤ 1/2) :
    Fintype.card ι * (q/4) ≤ ∫ x, (hits L (d x))^2 ∂μ := by
  have one (i : ι) : q/4 ≤ ∫ x, (score L (d x i))^2 ∂μ := by
    have cmp : (events i).indicator (fun _ => (1/4 : ℝ)) ≤
        fun x => (score L (d x i))^2 := by
      intro x
      by_cases hx : x ∈ events i
      · rw [indicator_of_mem hx]
        have h : 1/2 ≤ score L (d x i) :=
          le_trans (by linarith [good i x hx]) (le_max_left (1 - L*d x i) 0)
        nlinarith
      · rw [indicator_of_not_mem hx]
        exact sq_nonneg _
    have h := integral_mono ((integrable_const _).indicator (meas i)) (int i) cmp
    rw [integral_indicator_const _ (meas i), smul_eq_mul] at h
    linarith [cost i]
  simp_rw [hits_sq]
  rw [integral_finset_sum _ (fun i _ => int i)]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => one i)

/-- Quantitative conversion of a nontrivial second moment into many
matches. Takes only two one-sided concentration bounds for the score. -/
theorem many_hits (Z : X → ℝ) (a m ε : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hn : ∀ x, 0 ≤ Z x) (b : ∀ x, Z x ^ 2 ≤ m)
    (meas : Measurable Z) (int : Integrable (fun x => Z x ^ 2) μ)
    (moment : 2*a^2 ≤ ∫ x, Z x ^ 2 ∂μ)
    (upper : μ.real {x | a/2 ≤ Z x - (∫ y, Z y ∂μ)} < a^2/m)
    (lower : μ.real {x | a/4 ≤ (∫ y, Z y ∂μ) - Z x} ≤ ε) :
    μ.real {x | Z x ≤ a/4} ≤ ε := by
  have hs : MeasurableSet {x | a ≤ Z x} := measurableSet_le measurable_const meas
  have hcomp : (fun x => Z x ^ 2) ≤
      fun x => a^2 + {x | a ≤ Z x}.indicator (fun _ => m) x := by
    intro x
    change Z x ^ 2 ≤ a^2 + {x | a ≤ Z x}.indicator (fun _ => m) x
    by_cases hx : a ≤ Z x
    · rw [indicator_of_mem (show x ∈ {x | a ≤ Z x} from hx)]
      linarith [b x, sq_nonneg a]
    · rw [indicator_of_not_mem (show x ∉ {x | a ≤ Z x} from hx), add_zero]
      exact (sq_le_sq₀ (hn x) ha.le).mpr (le_of_not_ge hx)
  have hj := (integrable_const (μ := μ) m).indicator hs
  have hi := integral_mono int ((integrable_const (a^2)).add hj) hcomp
  change (∫ x, Z x ^ 2 ∂μ) ≤
    ∫ x, a^2 + {x | a ≤ Z x}.indicator (fun _ => m) x ∂μ at hi
  rw [integral_add (integrable_const _) hj, integral_indicator_const _ hs, integral_const,
    measureReal_def μ univ, measure_univ, ENNReal.toReal_one, one_smul, smul_eq_mul] at hi
  have lo : a^2/m ≤ μ.real {x | a ≤ Z x} := (div_le_iff₀ hm).mpr (by linarith)
  have mean : a/2 ≤ ∫ y, Z y ∂μ := by
    by_contra! h
    apply not_le_of_gt upper
    exact lo.trans (measureReal_mono (fun x (hx : a ≤ Z x) => by
      change a/2 ≤ Z x - (∫ y, Z y ∂μ)
      linarith))
  apply le_trans _ lower
  refine measureReal_mono ?_
  intro x hx
  change Z x ≤ a/4 at hx
  change a/4 ≤ (∫ y, Z y ∂μ) - Z x
  linarith

omit [IsProbabilityMeasure μ] in
/-- The first Borel–Cantelli implication with the inverse-square schedule,
allowing a finite initial segment and arbitrary dependence among cutoffs. -/
theorem eventually_good (bad : ℕ → Set X) (C : ℝ) (hC : 0 ≤ C) (n₀ : ℕ)
    (tail : ∀ n ≥ n₀, μ (bad n) ≤ ENNReal.ofReal (C * (1 / (n:ℝ)^2))) :
    ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ bad n := by
  have sm : Summable (fun n : ℕ => C * (1 / ((n+n₀ : ℕ):ℝ)^2)) :=
    ((summable_nat_add_iff n₀).mpr ((Real.summable_one_div_nat_pow.mpr
       (by norm_num : 1 < 2)).mul_left C))
  have hh : (∑' i, μ (bad (i+n₀))) ≠ ⊤ := by
    have le := ENNReal.tsum_le_tsum (fun i => tail (i+n₀) (Nat.le_add_left _ _))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) sm] at le
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top le
  filter_upwards [ae_eventually_not_mem (s := fun i => bad (i+n₀)) hh] with x hx
  obtain ⟨k,hk⟩ := eventually_atTop.mp hx
  refine eventually_atTop.mpr ⟨k+n₀, ?_⟩
  intro n hn
  have ht := hk (n-n₀) (by omega)
  simpa only [Nat.sub_add_cancel (show n₀ ≤ n by omega)] using ht

#print axioms score_change
#print axioms hits_sq
#print axioms hits_change
#print axioms lipschitz_bound
#print axioms match_count
#print axioms expected_square
#print axioms many_hits
#print axioms eventually_good
end PatternTests
