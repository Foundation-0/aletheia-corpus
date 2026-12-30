import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.TaylorStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree

namespace BarDivDegree

abbrev bottom (r m : ℕ) (y : Letter r) : Var (depOne r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem barVar_eq (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Letter r) :
    barVar p K r m y = X (bottom r m y) ^ p ^ m := by
  simp [barVar, bar, uni, depOne, bottom]

theorem barVar_pow_eq_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : Letter r) (N : ℕ) :
    barVar p K r m y ^ N = monomial (Finsupp.single (bottom r m y) (p ^ m * N)) 1 := by
  rw [barVar_eq, ← pow_mul, X_pow_eq_monomial]

theorem deg_single_bottom (p : ℕ) [Fact p.Prime] (r m : ℕ) (y : Letter r) (N : ℕ) (ω : Letter r → ℝ) :
    deg p ω (Finsupp.single (bottom r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [deg, Finsupp.weight_single, nsmul_eq_mul]
  simp only [dv, depOne]
  push_cast
  field_simp
  ring

end BarDivDegree

open BarDivDegree in
theorem barDivDegree : BarDivDegree := by
  intro p _ K _ r m y N Q R ω γ hQ hmem
  rw [weightedDegreeLE, mem_restrictSupport_iff] at hmem ⊢
  intro a ha
  have hs : Finsupp.single (bottom r m y) (p ^ m * N) + a ∈ Q.support := by
    rw [mem_support_iff, hQ, barVar_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.mp (Finset.mem_coe.mp ha)
  have hdeg : deg p ω (Finsupp.single (bottom r m y) (p ^ m * N) + a) ≤ γ := hmem (Finset.mem_coe.mpr hs)
  rw [deg_add, deg_single_bottom] at hdeg
  show deg p ω a ≤ γ - N * ω y
  linarith

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
