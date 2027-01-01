import Ising.Shared.Arithmetic.Integrality.DescentField
import Ising.Shared.Arithmetic.Integrality.EisensteinGeneral

/-!
# Eisenstein's theorem for complex power series with coefficients in the fraction field of a
subring
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- If `P ∈ ℂ⟦t⟧` is algebraic over `ℂ[t]` and each coefficient is a quotient of elements of a
subring `A ⊆ ℂ`, then all coefficients lie in `A[1/c]` for a single nonzero `c ∈ A`. -/
theorem exists_pow_mul_coeff_mem_subring (A : Subring ℂ) (P : ℂ⟦X⟧)
    (hP : ∀ n : ℕ, ∃ b ∈ A, b ≠ 0 ∧ b * PowerSeries.coeff n P ∈ A)
    (halg : IsAlgebraic ℂ[X] P) :
    ∃ c ∈ A, c ≠ 0 ∧ ∀ n : ℕ, ∃ m : ℕ, c ^ m * PowerSeries.coeff n P ∈ A := by
  let K := FractionRing A
  let : Algebra K ℂ := FractionRing.liftAlgebra A ℂ
  have hι : ∀ a : A, algebraMap K ℂ (algebraMap A K a) = (a : ℂ) := fun a ↦ by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  choose b hbA hb0 hba using hP
  let PK : PowerSeries K := PowerSeries.mk fun n ↦
    algebraMap A K ⟨b n * PowerSeries.coeff n P, hba n⟩ / algebraMap A K ⟨b n, hbA n⟩
  have hmap : ∀ n : ℕ, algebraMap K ℂ (PowerSeries.coeff n PK) = PowerSeries.coeff n P := by
    intro n
    rw [PowerSeries.coeff_mk, map_div₀, hι, hι]
    rw [div_eq_iff (hb0 n)]
    exact mul_comm _ _
  have hPK : PowerSeries.map (algebraMap K ℂ) PK = P := by
    ext n
    rw [PowerSeries.coeff_map, hmap]
  have halgK : IsAlgebraic K[X] PK :=
    isAlgebraic_of_isAlgebraic_map PK (hPK ▸ halg)
  obtain ⟨c, hc0, hc⟩ := exists_pow_mul_coeff_mem_of_isAlgebraic (A := A) (K := K) PK halgK
  refine ⟨(c : ℂ), c.2, fun h ↦ hc0 (Subtype.ext h), fun n ↦ ?_⟩
  obtain ⟨m, z, hz⟩ := hc n
  refine ⟨m, ?_⟩
  have h := congrArg (algebraMap K ℂ) hz
  rw [map_mul, map_pow, hι, hι, hmap] at h
  rw [h]
  exact z.2

end Ising3D
