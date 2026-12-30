import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.StagesStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Form
open AbcNumberFields.BinaryForm (aExp sizeBound stageSize)

namespace SecondDegrees

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev bottomVar (r m : ℕ) (y : Letter r) : Var (depOne r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem bar_X_pow (y : Letter r) (N : ℕ) :
    bar p (depOne r m) K (X y ^ N) = monomial (Finsupp.single (bottomVar r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [bar, uni, depOne, bottomVar, ← pow_mul]

private theorem deg_single (y : Letter r) (N : ℕ) (ω : Letter r → ℝ) :
    deg p ω (Finsupp.single (bottomVar r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [deg, Finsupp.weight_single, nsmul_eq_mul]
  simp only [dv, depOne]
  push_cast
  field_simp
  ring

private theorem bar_X_pow_mem (y : Letter r) (N : ℕ) {ω : Letter r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    bar p (depOne r m) K (X y ^ N) ∈ weightedDegreeLE p (depOne r m) K ω γ := by
  rw [bar_X_pow]
  refine mem_dLe.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg_single]
  exact h

private theorem aExp_add_le_sizeBound {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    aExp q s l m + κ ≤ sizeBound 1 q r s l m κ := by
  unfold sizeBound
  have hr4 : 0 < r ^ 4 := by positivity
  have hst : aExp q s l m + κ ≤ AbcNumberFields.BinaryForm.stageExp 1 q s l m κ (1 + 1) := by
    simp only [AbcNumberFields.BinaryForm.stageExp, AbcNumberFields.BinaryForm.stepBase]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) hr4
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end SecondDegrees

open SecondDegrees in
theorem secondDegrees : SecondDegrees := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : aExp q s l m + δ ≤ aExp q s l m + κ := by omega
  have hS := aExp_add_le_sizeBound (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨bar_X_pow_mem _ _ ?_, bar_X_pow_mem _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ Letter.numer ≤ AbcNumberFields.BinaryForm.pointWeight q r (τ ∘ letterEmb r) := le_max_left _ _
    have h0 : 0 ≤ τ Letter.numer := hτ _
    have hN' : ((aExp q s l m + δ : ℕ) : ℝ) ≤ (aExp q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [stageSize, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
