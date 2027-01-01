import Ising.Shared.Foundations.PressureSeries

/-!
# Algebraicity of a power series descends along a field extension
-/

open scoped Polynomial PowerSeries

namespace Ising3D

namespace DescentGen

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Apply a `K`-linear functional `L → K` to every coefficient of a polynomial over `L`. -/
noncomputable def polyFunctionalGen (lam : L →ₗ[K] K) (c : L[X]) : K[X] :=
  ∑ k ∈ c.support, Polynomial.monomial k (lam (c.coeff k))

/-- The coefficients of `polyFunctionalGen lam c` are the images of the coefficients of `c`. -/
theorem coeff_polyFunctionalGen (lam : L →ₗ[K] K) (c : L[X]) (k : ℕ) :
    (polyFunctionalGen lam c).coeff k = lam (c.coeff k) := by
  rw [polyFunctionalGen, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · rw [Polynomial.notMem_support_iff.mp hk, map_zero]

/-- A polynomial over `L` killed by every `K`-linear functional (coefficientwise) is zero. -/
theorem eq_zero_of_forall_polyFunctionalGen (c : L[X])
    (h : ∀ lam : L →ₗ[K] K, polyFunctionalGen lam c = 0) : c = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K (c.coeff k)).mp fun lam ↦ ?_
  rw [← coeff_polyFunctionalGen, h lam, Polynomial.coeff_zero]

/-- `polyFunctionalGen lam` sends the zero polynomial to zero. -/
@[simp]
theorem polyFunctionalGen_zero (lam : L →ₗ[K] K) : polyFunctionalGen lam (0 : L[X]) = 0 := by
  simp [polyFunctionalGen]

/-- Applying `lam` to a coefficient of `c • S` (with `S` over `K`) gives the corresponding
coefficient of `polyFunctionalGen lam c • S`. -/
theorem lam_coeff_smul_map_gen (lam : L →ₗ[K] K) (c : L[X]) (S : PowerSeries K) (n : ℕ) :
    lam (PowerSeries.coeff n (c • PowerSeries.map (algebraMap K L) S)) =
      PowerSeries.coeff n (polyFunctionalGen lam c • S) := by
  rw [Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_apply',
    PowerSeries.algebraMap_apply', PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [PowerSeries.coeff_map, Polynomial.coeff_coe, coeff_polyFunctionalGen,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

end DescentGen

open DescentGen in
/-- If a power series with coefficients in a field `K` is algebraic over `L[t]` for a field
extension `L / K`, then it is algebraic over `K[t]`. -/
theorem isAlgebraic_of_isAlgebraic_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    (P : PowerSeries K) (h : IsAlgebraic L[X] (PowerSeries.map (algebraMap K L) P)) :
    IsAlgebraic K[X] P := by
  obtain ⟨F, hF0, hF⟩ := h
  obtain ⟨j₀, hj₀⟩ : ∃ j, F.coeff j ≠ 0 :=
    ⟨F.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hF0⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : L →ₗ[K] K, polyFunctionalGen lam (F.coeff j₀) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hj₀ (eq_zero_of_forall_polyFunctionalGen _ hc)
  set G : K[X][X] :=
    ∑ j ∈ F.support, Polynomial.monomial j (polyFunctionalGen lam (F.coeff j)) with hGdef
  have hG : ∀ j, G.coeff j = polyFunctionalGen lam (F.coeff j) := by
    intro j
    rw [hGdef, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hj
    · rfl
    · rw [Polynomial.notMem_support_iff.mp hj, polyFunctionalGen_zero]
  refine ⟨G, fun hG0 ↦ hlam ?_, ?_⟩
  · rw [← hG, hG0, Polynomial.coeff_zero]
  rw [Polynomial.aeval_eq_sum_range' (n := F.natDegree + G.natDegree + 1) (by omega)] at hF ⊢
  ext n
  rw [map_sum, map_zero]
  simp_rw [hG, ← lam_coeff_smul_map_gen, map_pow]
  rw [← map_sum, ← map_sum, hF, map_zero, map_zero]

end Ising3D
