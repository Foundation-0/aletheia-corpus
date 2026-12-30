module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizingCurve

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι : Type} [Fintype ι]

theorem nodeMat_coe (a : K) : HarderNarasimhan.nodeMat (a : OnePoint K) = !![1, -a; 0, 1] := rfl
theorem nodeMat_det (a : K) : (HarderNarasimhan.nodeMat (a : OnePoint K)).det ≠ 0 := by simp [nodeMat_coe]
theorem nodeMat_apart {k : ℕ} {c : Fin k → K} (h : Function.Injective c) : Pairwise fun v w =>
    HarderNarasimhan.nodeMat (c v : OnePoint K) 0 0 * HarderNarasimhan.nodeMat (c w : OnePoint K) 0 1 ≠
      HarderNarasimhan.nodeMat (c v : OnePoint K) 0 1 * HarderNarasimhan.nodeMat (c w : OnePoint K) 0 0 := fun v w hvw => by
  simpa [nodeMat_coe] using (h.ne hvw).symm
theorem intLab_ind (U : M.Sub Unit) : HarderNarasimhan.IsIntegerLabel (Fil.ind U : M.F) 1 := by
  refine ⟨fun a => ?_, Fil.ind_step_of_nonpos U (by norm_num), Fil.ind_step_of_one_lt U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [Fil.ind_step, h₀, h₁]
def indData {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) : HarderNarasimhan.Data M k where
  g v := HarderNarasimhan.nodeMat (c v : OnePoint K)
  det v := nodeMat_det (c v)
  apart := nodeMat_apart h
  z v := Fil.ind (U v)
  R _ := 1
  int v := intLab_ind (U v)
def loStep (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit := z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def loFib (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((indData (ν ∘ σ) h fun v => loStep ϑ r (z (σ v)) v).h hM).fib (s, 1)).addConst (-(r * ϑ))
  else 0
open Classical in
def leaveOneOutDegree (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((indData (ν ∘ σ) h fun v => loStep ϑ r (z (σ v)) v).h hM).dg
  else 0

end AbcFoundations.JetTheory
