/- Reading edition
Combines an assumed lower bound and a translation-invariance property to establish a
uniform bound, choosing an explicit constant linear in the dimension times the lower-bound
constant.
-/

import P.PureShimura.A.AlgebraicApproximationOfTorusEntries
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GaloisTorusReductionAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix Polynomial
open scoped IntermediateField
open Transfer4 (WeightedLieData queryKey)
open N.PowerSeriesHeightBounds (isBoundedDatum isIntegral_natCast4)
variable {p n m l : ℕ} (e : Loc p)
theorem bound_of_lower_bound_and_invariance (lb : FiniteGrowthAlgebra.boundedDenominatorStatement) (boundInput : hasTranslationInvariantSize.FixingEndomorphismProperties) : DiagonalisingFrameHeightBound := fun D C g _ => by
  obtain ⟨c, -, lb⟩ := lb _ _ _ g.hH.1
  refine ⟨(4 * D.n + 1) * c + 1, by positivity, fun p _ e eg l Λ ϱ j hj E δ x N ⟨t1, t2, hAdSumZero⟩ it ne rk hPrimary hSecondary hk fx => ?_⟩
  subst eg
  have σ := e.hH.1
  have hp := e.v.hp.1
  have lc : c < p := (Nat.le_mul_of_pos_left c (Nat.succ_pos _)).trans_lt (Nat.lt_of_succ_lt l)
  obtain ⟨r1, r2, hRProp⟩ := inv_mem_and_mul_inv σ t1
  obtain ⟨hKBase, h1, h2, -, ⟨A, hA⟩, -⟩ := K.absoluteHeight_iff.1 hk
  obtain ⟨S, hS⟩ := mulVec_surjective_iff_exists_right_inverse.1 ((LinearMap.range_eq_top (f := E.mulVecLin)).1
    (Submodule.eq_top_of_finrank_eq (rk.trans (Module.finrank_fin_fun ℂ).symm)))
  obtain ⟨η, -, hη, -⟩ := torus_element_algebraic_approx e.toLoc it.2
  have hConjOne : ϱ⁻¹ * E * (S * ϱ) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc E, hS, one_mul, hRProp]
  have hDiagConj : diagonal η * ϱ⁻¹ = ϱ⁻¹ * e.C j := by rw [← hη, mul_assoc, r2, mul_one]
  have y2 : ϱ⁻¹ * E * normProduct.ratMatrixToComplex δ = diagonal η * (ϱ⁻¹ * E) := by
    rw [Matrix.mul_assoc, ← hPrimary, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDiagConj]
  have hEigenRoot : ∀ P : ℚ[X], aeval δ P = 0 → ∀ i, aeval (η i) P = 0 := fun P z i =>
    (eval_map_algebraMap P _).symm.trans (eigenvalue_root_of_annihilator hConjOne y2 (aeval_map_eq_zero z) i)
  have hScaledIntegral : ∀ i, IsIntegral ℤ (N * η i) := fun i => ⟨_, A.charpoly_monic, by
    have := eigenvalue_root_of_annihilator (A := A.map (algebraMap ℤ ℂ)) (d := (N : ℂ) • η) hConjOne (by
      rw [diagonal_smul, Matrix.smul_mul, ← y2, ← Matrix.mul_smul]
      exact congrArg _ (Matrix.ext fun a b => by
        have := congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ hA a b)
        simpa [queryKey] using this)) (aeval_self_charpoly _) i
    rwa [charpoly_map, eval_map] at this⟩
  have hMinpolyMonic := minpoly.monic (Matrix.isIntegral δ)
  have hGroupLe : FiniteGrowthAlgebra.G e.H Λ (⊤ : Subring ℂ) ≤ FiniteGrowthAlgebra.G e.H ⊤ ⊤ := by
    refine sup_le le_sup_left (Submonoid.closure_le.2 ?_)
    rintro _ ⟨i, a, -, b⟩
    exact Submonoid.mem_sup_right (Submonoid.subset_closure ⟨i, a, trivial, b⟩)
  have nm := (boundInput D x hSecondary δ h2.1 ((isUnit_iff_isUnit_det δ).1 (IsUnit.of_mul_eq_one _ h1)).ne_zero fx).2.2.1
  obtain ⟨t, u1, htSpec⟩ := lb ⊤ ℂ e.w.V ⟨_, (e.hMemIff14 _).2 (by
      rw [map_inv₀, e.nu2 (hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 lc.not_ge)).symm, inv_one]),
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩ _ (pow_mem (natCast_mem _ p) (Nat.log p ((2 * N) ^ (4 * D.n + 1))))
    _ it.2 (fun i o _ => by
      have n1 := ne i o
      rw [hη, diagonal_apply_eq] at n1 ⊢
      have := exists_integral_inverse_bound e.toLoc hKBase n1 (hScaledIntegral i) δ.charpoly_monic (hEigenRoot _ (aeval_self_charpoly δ) i) fun τ => nm _ (hMinpolyMonic.mem_rootSet.2
        ((aeval_algHom_apply τ.toRingHom.toRatAlgHom _ _).trans (by rw [hEigenRoot _ (minpoly.aeval ℚ δ), map_zero])))
      rwa [charpoly_natDegree_eq_dim, Fintype.card_fin] at this)
    _ (hGroupLe r1) (e.C j)
    (map_mem_group2 two_ne_zero.isUnit e.K.subtype (fun _ h => h) hj) (by rw [hη, hDiagConj])
  obtain ⟨d, d₀, rfl, v1, v2⟩ := torus_element_algebraic_approx e.toLoc u1
  have z : ∀ i, d i * d₀ i ≠ 0 := fun i => e.v.ν.ne_zero_iff.1 ((v2 i).2.trans_ne one_ne_zero)
  have hDiagInv : ∀ d : Vec2 e.s.N ℂ, (∀ i, d i ≠ 0) → (diagonal d)⁻¹ = diagonal fun i => (d i)⁻¹ := fun d h => inv_eq_right_inv (by
    rw [diagonal_mul_diagonal, ← diagonal_one]; exact congrArg _ (funext fun i => mul_inv_cancel₀ (h i)))
  have m0 : diagonal d₀ ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ := Submonoid.mem_sup_left (v1 (.id ℂ))
  refine ⟨ϱ * diagonal d₀, Nat.log p ((2 * N) ^ (4 * D.n + 1)) * c, ⟨mul_mem t1 m0, fun i j => by
    rw [mul_diagonal]; exact (t2 i j).mul (v2 j).1, fun τ h => ?_⟩, fun g h => ⟨h.1, ?_⟩, ?_, fun i j => ?_⟩
  · obtain ⟨a, b⟩ := hAdSumZero τ h
    rw [Matrix.mul_inv_rev, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    refine ⟨mul_mem (inv_mem_and_mul_inv σ m0).1 (mul_mem a (Submonoid.mem_sup_left (v1 τ))), fun j o => (b j o).imp fun i k i' n => ?_⟩
    rw [hDiagInv _ fun i => right_ne_zero_of_mul (z i), diagonal_mul, diagonal_map (map_zero τ), mul_diagonal, k i' n, zero_mul, mul_zero]
  · obtain ⟨d', -, k, -⟩ := torus_element_algebraic_approx e.toLoc h.2
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc _ ϱ⁻¹, mul_assoc _ _ ϱ, k, mul_assoc, (commute_diagonal d' d₀).eq, ← mul_assoc,
      (inv_mem_and_mul_inv σ m0).2.2, one_mul, ← k]
    exact h.2
  · rw [pow_mul]
    refine ((Nat.pow_le_pow_left ((Nat.pow_log_le_self p (by positivity)).trans (Nat.pow_le_pow_left ((mul_comm _ _).trans_le
      (Nat.mul_le_mul_left N hp.two_le)) _)) c).trans_eq (pow_mul _ _ _).symm).trans
      (Nat.pow_le_pow_right (mul_pos hKBase hp.pos) (Nat.le_succ _))
  · have := (e.hMemIff14 _).1 (htSpec i j).2
    rw [Matrix.mul_inv_rev, inv_eq_left_inv r2, hDiagInv _ fun i => left_ne_zero_of_mul (z i), mul_diagonal, ← pow_mul, map_mul, map_pow,
      e.v.hp.2, inv_pow, inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) _), mul_one, ← mul_one (e.v.ν _), ← (v2 j).2, ← map_mul,
      mul_assoc, inv_mul_cancel_left₀ (left_ne_zero_of_mul (z j))] at this
    rwa [mul_diagonal]
end PureShimura2.LatticeModel.B
