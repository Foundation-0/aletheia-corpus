import Ising.Shared.Isotropic.Coupling.LAdicIndependenceGen
import Ising.Shared.Arithmetic.Integrality.FunctionalDescent
import Ising.Shared.Isotropic.Coupling.KSeriesBounds
import Ising.Shared.DifferentialEquations.Linear.ConstCoeffReduction

/-!
# No polynomial relation between `κ = artanh x`, `x` and the pressure series (formal Theorem D4)
-/

namespace Ising3D

/-- Step 1 (removing a constant): evaluating a nonzero polynomial at `(a, b, c + d)` is the same
as evaluating some other nonzero polynomial at `(a, b, d)` (substitute `X₂ ↦ X₂ + c`). -/
theorem exists_ne_zero_aeval_shift (P : MvPolynomial (Fin 3) ℂ) (hP : P ≠ 0) (c : ℂ)
    (a b d : PowerSeries ℂ) :
    ∃ P' : MvPolynomial (Fin 3) ℂ, P' ≠ 0 ∧
      MvPolynomial.aeval ![a, b, PowerSeries.C c + d] P = MvPolynomial.aeval ![a, b, d] P' := by
  let τ : ℂ → MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ := fun e ↦
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2 + MvPolynomial.C e]
  have hinv : (τ (-c)).comp (τ c) = AlgHom.id ℂ _ :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [τ]
  have hev : MvPolynomial.aeval ![a, b, PowerSeries.C c + d] =
      (MvPolynomial.aeval ![a, b, d]).comp (τ c) :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [τ, add_comm]
  refine ⟨τ c P, fun h ↦ hP ?_, by rw [hev, AlgHom.comp_apply]⟩
  have := congrArg (fun φ ↦ φ P) hinv
  simp only [AlgHom.comp_apply, AlgHom.id_apply, h, map_zero] at this
  exact this.symm

/-- Step 2 (expansion): evaluation at `(ι A, x, ι B)` as a sum over the monomials of `Q`. -/
theorem aeval_map_eq_sum (Q : MvPolynomial (Fin 3) ℂ) (A B : PowerSeries ℚ) :
    MvPolynomial.aeval ![PowerSeries.map (algebraMap ℚ ℂ) A, PowerSeries.X,
        PowerSeries.map (algebraMap ℚ ℂ) B] Q =
      ∑ s ∈ Q.support, Q.coeff s • PowerSeries.map (algebraMap ℚ ℂ)
        (A ^ (s 0) * PowerSeries.X ^ (s 1) * B ^ (s 2)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fin.prod_univ_three, Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, map_pow,
    PowerSeries.map_X]
  simp

/-- Step 3 (descent): a rational relation `Σ_{s ∈ S} q_s κ^{s₀} x^{s₁} Y^{s₂} = 0` forces every
slice `Σ_{s ∈ S, (s₀, s₂) = (j, k)} q_s x^{s₁}` to vanish. -/
theorem slice_sum_eq_zero (S : Finset (Fin 3 →₀ ℕ)) (q : (Fin 3 →₀ ℕ) → ℚ)
    (h : ∑ s ∈ S, q s • (artanhSeries ^ (s 0) * PowerSeries.X ^ (s 1) *
      pressureSeriesX ^ (s 2)) = 0) (j k : ℕ) :
    ∑ s ∈ S with (s 0, s 2) = (j, k), q s • (PowerSeries.X : PowerSeries ℚ) ^ (s 1) = 0 := by
  classical
  have hbd : ∀ j k : ℕ, HasBoundedDenoms (∑ s ∈ S with (s 0, s 2) = (j, k),
      q s • (PowerSeries.X : PowerSeries ℚ) ^ (s 1)) := by
    intro j k
    show _ ∈ boundedDenoms
    refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
    have e : (PowerSeries.X : PowerSeries ℚ) ^ (s 1) =
        PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.X ^ (s 1)) := by
      rw [map_pow, PowerSeries.map_X]
    rw [e]
    exact map_int_mem_boundedDenoms _
  set n := max (max j k) (S.sup fun s ↦ s 0 + s 2) with hn
  have hS : ∀ s ∈ S, (s 0, s 2) ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
    intro s hs
    have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ ↦ s 0 + s 2) hs
    have h2 := le_max_right (max j k) (S.sup fun s ↦ s 0 + s 2)
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have hsum : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      artanhSeries ^ j * pressureSeriesX ^ k * ∑ s ∈ S with (s 0, s 2) = (j, k),
        q s • (PowerSeries.X : PowerSeries ℚ) ^ (s 1) = 0 := by
    refine Eq.trans ?_ h
    rw [← Finset.sum_fiberwise_of_maps_to hS, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨_, hjk⟩ := Finset.mem_filter.mp hs
    rw [Prod.mk.injEq] at hjk
    rw [← hjk.1, ← hjk.2, Algebra.smul_def, Algebra.smul_def]
    ring
  have hj : j ∈ Finset.range (n + 1) := by
    have := le_max_left (max j k) (S.sup fun s ↦ s 0 + s 2)
    simp only [Finset.mem_range]
    omega
  have hk : k ∈ Finset.range (n + 1) := by
    have := le_max_left (max j k) (S.sup fun s ↦ s 0 + s 2)
    simp only [Finset.mem_range]
    omega
  exact ladic_independence_general n _ hbd hsum j hj k hk

/-- Step 4: if every slice `Σ_{s ∈ S, (s₀, s₂) = (j, k)} q_s x^{s₁}` vanishes, then every
coefficient `q_s` (`s ∈ S`) vanishes. -/
theorem coeff_eq_zero_of_slices (S : Finset (Fin 3 →₀ ℕ)) (q : (Fin 3 →₀ ℕ) → ℚ)
    (h : ∀ j k : ℕ, ∑ s ∈ S with (s 0, s 2) = (j, k),
      q s • (PowerSeries.X : PowerSeries ℚ) ^ (s 1) = 0) :
    ∀ s ∈ S, q s = 0 := by
  classical
  intro s₀ hs₀
  have hc : PowerSeries.coeff (s₀ 1) (∑ s ∈ S with (s 0, s 2) = (s₀ 0, s₀ 2),
      q s • (PowerSeries.X : PowerSeries ℚ) ^ (s 1)) = 0 := by
    rw [h, map_zero]
  rw [map_sum, Finset.sum_eq_single s₀] at hc
  · simpa [PowerSeries.coeff_X_pow] using hc
  · intro s hs hne
    obtain ⟨_, hjk⟩ := Finset.mem_filter.mp hs
    rw [Prod.mk.injEq] at hjk
    have h1 : s₀ 1 ≠ s 1 := by
      intro h1
      exact hne (Finsupp.ext fun i ↦ by fin_cases i <;> simp_all)
    simp [PowerSeries.coeff_X_pow, h1]
  · intro hs
    exact (hs (Finset.mem_filter.mpr ⟨hs₀, rfl⟩)).elim

/-- Without the constant `ln 2`: no nonzero polynomial vanishes at `(κ, x, Y₀)`. -/
theorem aeval_artanh_X_pressureX_ne_zero (Q : MvPolynomial (Fin 3) ℂ) (hQ : Q ≠ 0) :
    MvPolynomial.aeval ![artanhSeriesC, PowerSeries.X,
      PowerSeries.map (algebraMap ℚ ℂ) pressureSeriesX] Q ≠ 0 := by
  intro h
  rw [artanhSeriesC, aeval_map_eq_sum] at h
  have key : ∀ lam : ℂ →ₗ[ℚ] ℚ, ∀ s ∈ Q.support, lam (Q.coeff s) = 0 := by
    intro lam
    refine coeff_eq_zero_of_slices Q.support _ (slice_sum_eq_zero Q.support _ ?_)
    have h' := congrArg (seriesFunctional lam) h
    rw [map_sum, map_zero] at h'
    rw [← h']
    exact Finset.sum_congr rfl fun s _ ↦ (seriesFunctional_smul_map lam _ _).symm
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hQ
  exact MvPolynomial.mem_support_iff.mp hs
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun lam ↦ key lam s hs)

/-- **Formal core of Theorem D4.** No nonzero polynomial `P` over `ℂ` in three variables vanishes
at `(κ, x, Ψ)`, where `κ = artanh x` and `Ψ = ln 2 + Y₀` is the pressure series. -/
theorem aeval_artanh_X_pressure_ne_zero (P : MvPolynomial (Fin 3) ℂ) (hP : P ≠ 0) :
    MvPolynomial.aeval ![artanhSeriesC, (PowerSeries.X : PowerSeries ℂ), pressureSeriesC] P ≠
      0 := by
  obtain ⟨P', hP', e⟩ := exists_ne_zero_aeval_shift P hP (Real.log 2 : ℂ) artanhSeriesC
    PowerSeries.X (PowerSeries.map (algebraMap ℚ ℂ) pressureSeriesX)
  rw [pressureSeriesC, e]
  exact aeval_artanh_X_pressureX_ne_zero P' hP'

end Ising3D
