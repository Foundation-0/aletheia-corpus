module

public import AbcConjecture.Foundations.HarderNarasimhan.TensorTripod.HalfLevels

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Measure
noncomputable section
namespace AbcFoundations.JetTheory.TensorTripod

def Spread (ν : Measure ℝ) (g : ℝ) (m : ℝ≥0∞) : Prop := ∀ a, ν (Ico a (a + g)) ≤ m

theorem Spread.mono {ν : Measure ℝ} {g g' : ℝ} {m : ℝ≥0∞} (h : Spread ν g m) (le : g' ≤ g) : Spread ν g' m :=
  fun a => (measure_mono (Ico_subset_Ico_right (by linarith))).trans (h a)

theorem conv_Ico (μ ν : Measure ℝ) [SFinite ν] (a g : ℝ) :
    (μ ∗ ν) (Ico a (a + g)) = ∫⁻ x, ν (Ico (a - x) (a - x + g)) ∂μ := by
  rw [Measure.conv, Measure.map_apply measurable_add measurableSet_Ico,
    Measure.prod_apply (measurable_add measurableSet_Ico)]
  refine lintegral_congr fun x => congrArg ν (Set.ext fun y => ?_)
  simp only [mem_preimage, mem_Ico]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

theorem Spread.conv_left {ν : Measure ℝ} [SFinite ν] {g : ℝ} {m : ℝ≥0∞} (h : Spread ν g m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : Spread (μ ∗ ν) g m := fun a => by
  rw [conv_Ico]
  simpa using lintegral_mono (μ := μ) fun x => h (a - x)

theorem Spread.conv_coin {ν : Measure ℝ} [SFinite ν] {c : ℝ} (hc : 0 ≤ c) {m : ℝ≥0∞} (h : Spread ν (2 * c) m) :
    Spread (ν ∗ coin (c * (1 / 2))) c (m / 2) := fun a => by
  have split : ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + c)) + ν (Ico (a + c * (1 / 2)) (a + c * (1 / 2) + c)) =
      ν (Ico (a - c * (1 / 2)) (a - c * (1 / 2) + 2 * c)) := by
    rw [show a + c * (1 / 2) = a - c * (1 / 2) + c by ring, ← measure_union Ico_disjoint_Ico_same measurableSet_Ico,
      Ico_union_Ico_eq_Ico (by linarith) (by linarith), add_assoc, two_mul]
  rw [Measure.conv_comm, conv_Ico, coin, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac,
    lintegral_dirac, sub_neg_eq_add, split, one_div, smul_eq_mul, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_div_right (h _) 2

def coins (c : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => coins c n ∗ coin (c n * (1 / 2))

instance prob_coins (c : ℕ → ℝ) : ∀ n, IsProbabilityMeasure (coins c n)
  | 0 => inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | n + 1 => have := prob_coins c n; inferInstanceAs (IsProbabilityMeasure (coins c n ∗ _))

variable {c : ℕ → ℝ} (pos : ∀ n, 0 ≤ c n) (fall : ∀ n, 2 * c (n + 1) ≤ c n)
include pos fall

theorem spread_coins_self (n : ℕ) : Spread (coins c n) (2 * c n) (2⁻¹ ^ n) := by
  induction n with
  | zero => exact fun _ => by simpa using prob_le_one
  | succ n ih => exact pow_succ (2⁻¹ : ℝ≥0∞) n ▸ (ih.conv_coin (pos n)).mono (fall n)

theorem spread_coins {n m : ℕ} (h : n ≤ m) : Spread (coins c m) (2 * c n) (2⁻¹ ^ n) := by
  induction m, h using Nat.le_induction with
  | base => exact spread_coins_self pos fall n
  | succ m _ ih => rw [coins, Measure.conv_comm]; exact ih.conv_left _
end AbcFoundations.JetTheory.TensorTripod
