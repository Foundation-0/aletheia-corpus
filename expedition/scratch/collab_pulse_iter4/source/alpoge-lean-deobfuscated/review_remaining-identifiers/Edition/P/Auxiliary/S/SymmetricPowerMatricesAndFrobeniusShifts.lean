/- Reading edition
Proves base-change and multiplicativity identities for symmetric-power, multiplication and
shift matrices of 2×2 matrices, nonvanishing of determinants, projective-point normal
forms, and commutation rules for Frobenius-twisted maps.
-/

module
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
import P.Auxiliary.K.KernelsOfTruncatedSymmetricPowers
import P.Auxiliary.M.MatrixSplittingsAndSubmoduleExactness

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
  ext; simp [evalRow]
theorem map_multMatrix (φ : A →+* B) (q : A[X]) (e e' : ℕ) : (multMatrix q e e').map φ = multMatrix (q.map φ) e e' := by
  ext; simp only [Matrix.map_apply, multMatrix, coeff_mul_X_pow', coeff_map]; split_ifs <;> simp
theorem map_shiftMatrix (φ : A →+* B) (α β : A) (e : ℕ) : (shiftMatrix α β e).map φ = shiftMatrix (φ α) (φ β) e := by
  ext; simp only [Matrix.map_apply, shiftMatrix]; split_ifs <;> simp
theorem shiftMatrix_eq_multMatrix (α β : A) (e : ℕ) : shiftMatrix α β e = multMatrix (C α * X + C β) e (e + 1) := by
  ext i j; simp [shiftMatrix, multMatrix, add_mul, mul_assoc, ← pow_succ', coeff_C_mul, coeff_X_pow]
theorem symPowMatrix_one (e : ℕ) : symPowMatrix (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := PolynomialAction2.symPowMatrix_one e
theorem symPowMatrix_mul (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    symPowMatrix (g * γ) e = symPowMatrix γ e * symPowMatrix g e := PolynomialAction2.symPowMatrix_mul g γ e
theorem evalRow_mul_symPowMatrix (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : evalRow p e * symPowMatrix γ e =
    evalRow (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := PolynomialAction2.evalRow_mul_symPowMatrix γ p e
end Ring
theorem det_symPowMatrix_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) : (symPowMatrix g e).det ≠ 0 :=
  PolynomialAction2.det_symPowMatrix_ne_zero hg e
theorem det_chartMatrix (s : OnePoint K) : (chartMatrix s).det = 1 := by
  cases s <;> simp [chartMatrix, Matrix.det_fin_two]
theorem pointToModel_ne_zero (s : OnePoint K) : point2 s ≠ 0 := by
  cases s <;> simp [point2, Prod.ext_iff]
theorem kernelVector_chartMatrix_eq_or_neg (s : OnePoint K) : kernelVector (chartMatrix s) = point2 s ∨ kernelVector (chartMatrix s) = -point2 s := by
  cases s <;> simp [kernelVector, chartMatrix, point2]
theorem chart_first_coord_eq_zero_iff (v s : OnePoint K) :
    chartMatrix v 0 0 * (point2 s).1 + chartMatrix v 0 1 * (point2 s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [chartMatrix, point2, add_neg_eq_zero, eq_comm]
theorem exists_point_of_nested_bound {p : K × K} (hp : p ≠ 0) : ∃ (s : OnePoint K) (c : K), c ≠ 0 ∧ p = c • point2 s := by
  by_cases h : p.2 = 0
  · refine ⟨OnePoint.infty, p.1, fun h1 => hp (Prod.ext h1 h),
      Prod.ext (by simp [point2]) (by simp [point2, h])⟩
  · exact ⟨(p.1 / p.2 : K), p.2, h, Prod.ext (by simp [point2, mul_div_cancel₀ _ h]) (by simp [point2])⟩
theorem exists_smul_pointToModel_action [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) : ∃ c : K, c ≠ 0 ∧
    (γ 0 0 * (point2 s).1 + γ 0 1 * (point2 s).2, γ 1 0 * (point2 s).1 + γ 1 1 * (point2 s).2) = c • point2 (γ • s) := by
  have hd := γ.det_ne_zero
  rw [Matrix.det_fin_two] at hd
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0
    · exact ⟨γ 0 0, fun h0 => hd (by simp [h, h0]), by simp [h, point2]⟩
    · exact ⟨γ 1 0, h, by simp [h, point2, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    by_cases h : γ 1 0 * a + γ 1 1 = 0
    · refine ⟨γ 0 0 * a + γ 0 1, fun h0 => hd ?_, by simp [h, point2]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h0
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [h, point2, mul_div_cancel₀ _ h]⟩
private theorem eq_zero_of_multMatrix_mulVec_eq_zero {q : K[X]} (hq : q ≠ 0) {e m : ℕ} (hm : q.natDegree ≤ m) (x : Fin e → K)
    (hx : (multMatrix q e (e + m)).mulVec x = 0) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := PolynomialAction2.exists_polynomial_coeffVector x
  rw [PolynomialAction2.multMatrix_mulVec_coeffVector q hf] at hx
  have h0 : q * f = 0 := PolynomialAction2.eq_of_coeffVector_eq (PolynomialAction2.degree_mul_lt_add hm hf)
    (by simp) (hx.trans (funext fun _ => by simp [PolynomialAction2.conjugationEndomorphism]))
  rw [(mul_eq_zero.1 h0).resolve_left hq]; funext; simp [PolynomialAction2.conjugationEndomorphism]
theorem comap_multMatrix_bot {q : K[X]} (hq : q ≠ 0) (e m : ℕ) (hm : q.natDegree ≤ m) :
    SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (multMatrix q e (e + m)) ⊥ = ⊥ :=
  SubmoduleModel.Sub.comap_bot_of_trivial_kernel (eq_zero_of_multMatrix_mulVec_eq_zero hq hm)
theorem comap_evalRow_bot_eq_map_shiftMatrix {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (evalRow p (e + 1)) ⊥ = SubmoduleModel.Sub.map (shiftMatrix p.2 (-p.1) e) ⊤ := by
  have hl : C p.2 * X + C (-p.1) ≠ 0 := fun h => hp (Prod.ext (by simpa using congrArg (coeff · 0) h)
    (by simpa using congrArg (coeff · 1) h))
  have h0 : evalRow p (e + 1) * shiftMatrix p.2 (-p.1) e = 0 := by
    ext u j
    have e1 : ∀ i : Fin (e + 1), ((i : ℕ) = j + 1 ↔ i = j.succ) := fun i => by simp [Fin.ext_iff]
    have e2 : ∀ i : Fin (e + 1), ((i : ℕ) = j ↔ i = j.castSucc) := fun i => by simp [Fin.ext_iff]
    simp only [Matrix.mul_apply, evalRow, shiftMatrix, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, e1, e2,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_succ, Fin.val_castSucc, Matrix.zero_apply]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt j.2
    have a1 : e + 1 - 1 - (j + 1) = k := by omega
    have a2 : e + 1 - 1 - j = k + 1 := by omega
    rw [a1, a2]; ring
  have ht : Function.Surjective (evalRow p (e + 1)).mulVec := by
    intro c
    by_cases h2 : p.2 = 0
    · have h1 : p.1 ≠ 0 := fun h1 => hp (Prod.ext h1 h2)
      exact ⟨Pi.single (Fin.last e) (c () / p.1 ^ e), funext fun ⟨⟩ => by simp [evalRow]; field_simp⟩
    · exact ⟨Pi.single 0 (c () / p.2 ^ e), funext fun ⟨⟩ => by simp [evalRow]; field_simp⟩
  have hs : ∀ y, (shiftMatrix p.2 (-p.1) e).mulVec y = 0 → y = 0 := fun y hy =>
    eq_zero_of_multMatrix_mulVec_eq_zero hl natDegree_linear_le y (by rwa [shiftMatrix_eq_multMatrix] at hy)
  exact SubmoduleModel.Sub.comap_bot_eq_map_top_of_exact h0 (PolynomialAction2.mem_range_of_mem_ker_of_card h0 hs ht (by simp))
theorem distinct_chart_jet_matrix {k : ℕ} (g : Fin k → Matrix (Fin 2) (Fin 2) K) (hg : ∀ v, (g v).det ≠ 0)
    (pairwise_first_rows_independent : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0) (q : Fin k → ℕ) (e : ℕ) :
    let J : Matrix (Σ v, Fin (q v)) (Fin (e + ∑ v, q v)) K := fun i j => truncInvSymPow (g i.1) (q i.1) _ i.2 j
    SubmoduleModel.Sub.map (M := M.toSubmoduleModel) J ⊤ = ⊤ ∧
      SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) J ⊥ = SubmoduleModel.Sub.map (multMatrix (∏ v, linearForm (g v) 0 ^ q v) e _) ⊤ := by
  intro J
  have hMulVecZeroIff : ∀ x, J.mulVec x = 0 ↔ ∀ v, (truncInvSymPow (g v) (q v) (e + ∑ w, q w)).mulVec x = 0 := fun x =>
    ⟨fun h v => funext fun i => congrFun h ⟨v, i⟩, fun h => funext fun ⟨v, i⟩ => congrFun (h v) i⟩
  have hex : ∀ x, J.mulVec x = 0 → ∃ y, (multMatrix (∏ v, linearForm (g v) 0 ^ q v) e (e + ∑ w, q w)).mulVec y = x := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := PolynomialAction2.exists_polynomial_coeffVector x
    obtain ⟨u, hu, rfl⟩ := PolynomialAction2.factor_prod_of_all_truncations_zero hg q pairwise_first_rows_independent hf ((hMulVecZeroIff _).1 hx)
    exact ⟨_, PolynomialAction2.multMatrix_mulVec_coeffVector _ hu _⟩
  have h0 : J * multMatrix (∏ v, linearForm (g v) 0 ^ q v) e (e + ∑ w, q w) = 0 := by
    ext r c
    obtain ⟨u, hu, hc⟩ := PolynomialAction2.exists_polynomial_coeffVector (Pi.single c (1 : K))
    have := congrFun ((hMulVecZeroIff ((multMatrix (∏ v, linearForm (g v) 0 ^ q v) e _).mulVec (Pi.single c 1))).2 fun v => by
      rw [hc, PolynomialAction2.multMatrix_mulVec_coeffVector _ hu]; exact PolynomialAction2.truncInvSymPow_prod_mul_eq_zero hg q hu v) r
    rw [Matrix.mulVec_mulVec] at this
    simpa [Matrix.mulVec_single] using this
  exact ⟨SubmoduleModel.Sub.map_top_of_surjective2 (PolynomialAction2.surjective_of_ker_le_range_of_card hex (by simp)),
    SubmoduleModel.Sub.comap_bot_eq_map_top_of_exact h0 hex⟩

namespace FrobeniusData
variable (Λ : FrobeniusData K)
theorem up_down2 (f : ℕ) (s : OnePoint K) : Λ.up f (Λ.onePointInverseIterate f s) = s := by
  cases s <;> simp [up, onePointInverseIterate, (Function.LeftInverse.iterate Λ.φ.apply_symm_apply f) _]
theorem down_up2 (f : ℕ) (s : OnePoint K) : Λ.onePointInverseIterate f (Λ.up f s) = s := by
  cases s <;> simp [up, onePointInverseIterate, (Function.LeftInverse.iterate Λ.φ.symm_apply_apply f) _]
@[simp] theorem frobenius_zero_apply (s : OnePoint K) : Λ.onePointInverseIterate 0 s = s := by
  cases s <;> simp [onePointInverseIterate]
@[simp] theorem one_down (f : ℕ) (s : OnePoint K) : (one2 K).onePointInverseIterate f s = s := by
  cases s <;> simp [onePointInverseIterate, one2]
theorem up_one_down_succ (f : ℕ) (s : OnePoint K) : Λ.up 1 (Λ.onePointInverseIterate (f + 1) s) = Λ.onePointInverseIterate f s := by
  have h : ∀ x, Λ.φ (Λ.φ.symm^[f] (Λ.φ.symm x)) = Λ.φ.symm^[f] x := fun x => by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', RingEquiv.apply_symm_apply]
  cases s <;> simp [up, onePointInverseIterate, h]
theorem down_up_comm (f e : ℕ) (s : OnePoint K) : Λ.onePointInverseIterate f (Λ.up e s) = Λ.up e (Λ.onePointInverseIterate f s) := by
  have hc : Function.Commute Λ.φ.symm Λ.φ := fun x => by simp
  cases s <;> simp [up, onePointInverseIterate, (hc.iterate_iterate f e).eq]
theorem pointToModel_up_one (s : OnePoint K) : point2 (Λ.up 1 s) = (Λ.φ (point2 s).1, Λ.φ (point2 s).2) := by
  cases s <;> simp [up, point2]
end FrobeniusData
end LocalModels
end AuxiliaryTheory
