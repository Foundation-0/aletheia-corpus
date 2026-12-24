/- Reading edition
Proves symmetric power, coordinate chart and Frobenius identities on the projective line.
For invertible matrices with pairwise independent first rows, the stacked jet map is onto
and its kernel is the image of multiplication by the product of powers of the row forms.
-/

module

public import P.Auxiliary.P.PolynomialMatricesAndFrobeniusData
import P.Auxiliary.T.TruncatedSymmetricPowerKernels
import P.Auxiliary.M.MatrixExactnessInSubmoduleSystems

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
theorem map_symPowMatrix (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (symPowMatrix g e).map φ = symPowMatrix (g.map φ) e := PolynomialAction2.map_symPowMatrix φ g e
theorem map_evalRow (φ : A →+* B) (p : A × A) (e : ℕ) : (evalRow p e).map φ = evalRow (φ p.1, φ p.2) e := by
  ext u i
  simp [evalRow]
theorem map_multMatrix (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (multMatrix q e e').map φ = multMatrix (q.map φ) e e' := by
  ext r i
  rw [Matrix.map_apply, multMatrix, multMatrix, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, map_X]
theorem map_shiftMatrix (φ : A →+* B) (α β : A) (e : ℕ) : (shiftMatrix α β e).map φ = shiftMatrix (φ α) (φ β) e := by
  ext i j
  simp [shiftMatrix, apply_ite φ]
theorem shiftMatrix_eq_multMatrix (α β : A) (e : ℕ) : shiftMatrix α β e = multMatrix (C α * X + C β) e (e + 1) := by
  ext i j
  rw [multMatrix, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow, shiftMatrix]
theorem symPowMatrix_one (e : ℕ) : symPowMatrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := PolynomialAction2.symPowMatrix_one e
theorem symPowMatrix_mul (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    symPowMatrix (g * γ) e = symPowMatrix γ e * symPowMatrix g e := PolynomialAction2.symPowMatrix_mul g γ e
theorem evalRow_mul_symPowMatrix (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : evalRow p e * symPowMatrix γ e =
    evalRow (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := PolynomialAction2.evalRow_mul_symPowMatrix γ p e
end Ring
theorem det_symPowMatrix_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (symPowMatrix g e).det ≠ 0 :=
  PolynomialAction2.det_symPowMatrix_ne_zero hg e
theorem det_chartMatrix (s : OnePoint K) : (chartMatrix s).det = 1 := by
  cases s <;> simp [chartMatrix]
theorem pointToModel_ne_zero (s : OnePoint K) : point2 s ≠ 0 := by
  cases s <;> simp [point2]
theorem kernelVector_chartMatrix_eq_or_neg (s : OnePoint K) : firstRowKernelVector (chartMatrix s) = point2 s ∨
    firstRowKernelVector (chartMatrix s) = -point2 s := by
  cases s <;> simp [chartMatrix, firstRowKernelVector, point2]
theorem chart_first_coord_eq_zero_iff (v s : OnePoint K) :
    chartMatrix v 0 0 * (point2 s).1 + chartMatrix v 0 1 * (point2 s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [chartMatrix, point2, add_neg_eq_zero, eq_comm]
theorem exists_eq_smul_point {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • point2 s := by
  obtain ⟨a, b⟩ := p
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨OnePoint.infty, a, fun h => hp (by simp [h]), by simp [point2]⟩
  · exact ⟨(a / b : K), b, hb, by simp [point2, mul_div_cancel₀ a hb]⟩
theorem exists_smul_pointToModel_action [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (point2 s).1 + γ 0 1 * (point2 s).2, γ 1 0 * (point2 s).1 + γ 1 1 * (point2 s).2) = c • point2 (γ • s) := by
  have hDetNeZero : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using γ.det_ne_zero
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨γ 0 0, fun h' => hDetNeZero (by simp [h, h']), by simp [point2, h]⟩
    · exact ⟨γ 1 0, h, by simp [point2, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h
    · refine ⟨γ 0 0 * a + γ 0 1, fun h' => hDetNeZero ?_, by simp [point2, h]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h'
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [point2, mul_div_cancel₀ _ h]⟩
private theorem eq_zero_of_multMatrix_mulVec_eq_zero {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (multMatrix q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := PolynomialAction2.exists_polynomial_coeffVector x
  rw [PolynomialAction2.multMatrix_mulVec_coeffVector q hf] at hx
  rw [(mul_eq_zero.1 (PolynomialAction2.eq_of_coeffVector_eq (f' := 0) (PolynomialAction2.degree_mul_lt_add hm hf)
      (by simp) hx)).resolve_left hq]
  rfl
theorem comap_multMatrix_bot {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (multMatrix q e (e + m)) ⊥ = ⊥ :=
  SubmoduleModel.Sub.comap_bot_of_trivial_kernel (eq_zero_of_multMatrix_mulVec_eq_zero hq hm)
theorem comap_evalRow_bot_eq_map_shiftMatrix {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (evalRow p (e + 1)) ⊥ = SubmoduleModel.Sub.map (shiftMatrix p.2 (-p.1) e) ⊤ := by
  have h₀ : evalRow p (e + 1) * shiftMatrix p.2 (-p.1) e = 0 := by
    ext u j
    have h := PolynomialAction2.val_mul p (natDegree_linear_le (a := p.2) (b := -p.1)) ((natDegree_X_pow_le j).trans
      (Nat.le_sub_one_of_lt j.2))
    rw [show 1 + (e - 1) = e by have := j.2; omega, PolynomialAction2.val_eq_sum_coeff p 1, PolynomialAction2.val_eq_sum_coeff p e] at h
    rw [shiftMatrix_eq_multMatrix]
    refine h.trans (mul_eq_zero_of_left ?_ _)
    simp [coeff_X, coeff_C]
    ring
  refine SubmoduleModel.Sub.comap_bot_eq_map_top_of_exact h₀ (PolynomialAction2.mem_range_of_mem_ker_of_card h₀ ?_ ?_ (by simp))
  · rw [shiftMatrix_eq_multMatrix]
    refine eq_zero_of_multMatrix_mulVec_eq_zero (fun h => hp ?_) natDegree_linear_le
    have h₀ := congrArg (coeff · 0) h
    have h₁ := congrArg (coeff · 1) h
    exact Prod.ext (by simpa using h₀) (by simpa [coeff_C] using h₁)
  · have : ∃ i, evalRow p (e + 1) () i ≠ 0 := by
      rcases eq_or_ne p.2 0 with h | h
      · exact ⟨Fin.last e, by simpa [evalRow] using fun h' => absurd (Prod.ext h' h) hp⟩
      · exact ⟨0, by simp [evalRow, h]⟩
    obtain ⟨i, hi⟩ := this
    refine fun y => ⟨Pi.single i (y () / evalRow p (e + 1) () i), funext fun u => ?_⟩
    simpa [div_eq_mul_inv] using mul_div_cancel₀ (y u) hi
theorem distinct_chart_jet_matrix {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (pairwise_first_rows_independent : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => truncInvSymPow (g i.1) (q i.1) _ i.2 j
    SubmoduleModel.Sub.map (M := M.toSubmoduleModel) J ⊤ = ⊤ ∧
      SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) J ⊥ = SubmoduleModel.Sub.map (multMatrix (∏ v,
          linearForm (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have hMulVecZeroIff : ∀ x, J.mulVec x = 0 ↔ ∀ v, (truncInvSymPow (g v) (q v) _).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun i => congrFun (h i.1) i.2⟩
  have hKerSubsetRange : ∀ x, J.mulVec x = 0 → ∃ y, (multMatrix (∏ v, linearForm (g v) 0 ^ q v) e _).mulVec y = x := fun x hx => by
    obtain ⟨f, hf, rfl⟩ := PolynomialAction2.exists_polynomial_coeffVector x
    obtain ⟨u, hu, rfl⟩ := PolynomialAction2.factor_prod_of_all_truncations_zero hg q pairwise_first_rows_independent hf
        ((hMulVecZeroIff _).1 hx)
    exact ⟨_, PolynomialAction2.multMatrix_mulVec_coeffVector _ hu _⟩
  refine ⟨SubmoduleModel.Sub.map_top_of_surjective2 (PolynomialAction2.surjective_of_ker_le_range_of_card hKerSubsetRange (by simp)),
    SubmoduleModel.Sub.comap_bot_eq_map_top_of_exact ?_ hKerSubsetRange⟩
  ext i j
  exact congrFun ((hMulVecZeroIff _).2 (PolynomialAction2.truncInvSymPow_prod_mul_eq_zero hg q
      (PolynomialAction2.degree_X_pow_fin_lt j))) i

namespace FrobeniusData
variable (Λ : FrobeniusData K)
theorem up_down2 (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.down f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f a)
theorem down_up2 (f : ℕ) (s : OnePoint K) : Λ.down f (Λ.up f s) = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f a)
@[simp] theorem down_zero (s : OnePoint K) : Λ.down 0 s = s := by
  cases s <;> rfl
@[simp] theorem one_down (f : ℕ) (s : OnePoint K) : (one2 K).down f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
theorem up_one_down_succ (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.down (f + 1) s) = Λ.down f s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ ((congrArg Λ.φ (Function.iterate_succ_apply' _ f a)).trans (Λ.φ.apply_symm_apply _))
theorem down_up_comm (f e : ℕ) (s : OnePoint K) : Λ.down f (Λ.up e s) = Λ.up e (Λ.down f s) := by
  cases s with
  | infty => rfl
  | coe a =>
    have h : Function.Commute Λ.φ.symm Λ.φ := fun x => (Λ.φ.symm_apply_apply x).trans (Λ.φ.apply_symm_apply x).symm
    exact congrArg _ (h.iterate_iterate f e a)
theorem pointToModel_up_one (s : OnePoint K) : point2 (Λ.up 1 s) = (Λ.φ (point2 s).1, Λ.φ (point2 s).2) := by
  cases s <;> simp [point2, up]
end FrobeniusData
end LocalModels
end AuxiliaryTheory
