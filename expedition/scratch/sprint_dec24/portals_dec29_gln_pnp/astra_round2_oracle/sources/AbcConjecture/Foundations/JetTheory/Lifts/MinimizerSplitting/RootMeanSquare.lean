module

public import AbcConjecture.Foundations.HadamardValuedLattices

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

variable {ι : Type} [Fintype ι]

def rootMeanSquare (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem rootMeanSquare_nonneg (f : ι → ℝ) : 0 ≤ rootMeanSquare f := Real.sqrt_nonneg _

theorem rootMeanSquare_sq (f : ι → ℝ) : rootMeanSquare f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)

theorem rootMeanSquare_le {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : rootMeanSquare f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩

theorem rootMeanSquare_mono {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : rootMeanSquare f ≤ rootMeanSquare g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)

theorem rootMeanSquare_const [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : rootMeanSquare (fun _ : ι => c) = c := by
  rw [rootMeanSquare, Fintype.expect_const, Real.sqrt_sq hc]

theorem rootMeanSquare_const_mul {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : rootMeanSquare (fun i => c * f i) = c * rootMeanSquare f := by
  simp only [rootMeanSquare, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem rootMeanSquare_add_le (f g : ι → ℝ) : rootMeanSquare (fun i => f i + g i) ≤ rootMeanSquare f + rootMeanSquare g := by
  refine rootMeanSquare_le (add_nonneg (rootMeanSquare_nonneg f) (rootMeanSquare_nonneg g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ rootMeanSquare f * rootMeanSquare g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (rootMeanSquare_nonneg f) (rootMeanSquare_nonneg g))).2
    rw [mul_pow, rootMeanSquare_sq, rootMeanSquare_sq]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, rootMeanSquare_sq]
  linarith

theorem rootMeanSquare_le_add [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : rootMeanSquare f ≤ rootMeanSquare g + (c + rootMeanSquare e) :=
  calc rootMeanSquare f ≤ rootMeanSquare fun i => g i + (c + e i) := rootMeanSquare_mono h₀ h
    _ ≤ rootMeanSquare g + rootMeanSquare fun i => c + e i := rootMeanSquare_add_le _ _
    _ ≤ rootMeanSquare g + (rootMeanSquare (fun _ : ι => c) + rootMeanSquare e) := by gcongr; exact rootMeanSquare_add_le _ _
    _ = rootMeanSquare g + (c + rootMeanSquare e) := by rw [rootMeanSquare_const hc]

end AbcFoundations.JetTheory.MinimizerSplitting
