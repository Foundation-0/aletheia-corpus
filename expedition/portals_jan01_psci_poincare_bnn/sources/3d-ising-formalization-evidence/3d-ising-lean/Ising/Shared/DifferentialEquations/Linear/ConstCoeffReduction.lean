import Ising.Shared.Isotropic.Coupling.KFormalDefs
import Ising.Shared.Isotropic.Coupling.LAdicIndependence
import Ising.Shared.Arithmetic.Integrality.FunctionalDescent
import Ising.Shared.Isotropic.Coupling.KSeriesBounds

/-!
# A linear ODE in `K` with polynomial coefficients forces a constant-coefficient ODE
-/

open scoped Polynomial

namespace Ising3D

/-- Apply a `ℚ`-linear functional `ℂ → ℚ` to every coefficient of a complex power series. -/
noncomputable def seriesFunctional (lam : ℂ →ₗ[ℚ] ℚ) : PowerSeries ℂ →+ PowerSeries ℚ where
  toFun f := PowerSeries.mk fun n ↦ lam (PowerSeries.coeff n f)
  map_zero' := by
    ext n
    simp
  map_add' f g := by
    ext n
    simp

/-- The coefficients of `seriesFunctional lam f` are the images of those of `f`. -/
theorem coeff_seriesFunctional (lam : ℂ →ₗ[ℚ] ℚ) (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (seriesFunctional lam f) = lam (PowerSeries.coeff n f) := by
  simp [seriesFunctional]

/-- `seriesFunctional lam` is linear over rational power series. -/
theorem seriesFunctional_map_mul (lam : ℂ →ₗ[ℚ] ℚ) (T : PowerSeries ℚ) (g : PowerSeries ℂ) :
    seriesFunctional lam (PowerSeries.map (algebraMap ℚ ℂ) T * g) =
      T * seriesFunctional lam g := by
  ext n
  rw [coeff_seriesFunctional, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PowerSeries.coeff_map, coeff_seriesFunctional, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- `seriesFunctional lam (z • T) = lam z • T` for a rational series `T`. -/
theorem seriesFunctional_smul_map (lam : ℂ →ₗ[ℚ] ℚ) (z : ℂ) (T : PowerSeries ℚ) :
    seriesFunctional lam (z • PowerSeries.map (algebraMap ℚ ℂ) T) = lam z • T := by
  ext n
  rw [coeff_seriesFunctional, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    PowerSeries.coeff_map, smul_eq_mul, smul_eq_mul, mul_comm, ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

/-- `seriesFunctional lam` sends constants to constants. -/
theorem seriesFunctional_C (lam : ℂ →ₗ[ℚ] ℚ) (z : ℂ) :
    seriesFunctional lam (PowerSeries.C z) = PowerSeries.C (lam z) := by
  ext n
  rw [coeff_seriesFunctional, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

/-- The rational power series with bounded denominators form a `ℚ`-submodule. -/
def boundedDenoms : Submodule ℚ (PowerSeries ℚ) where
  carrier := {f | HasBoundedDenoms f}
  add_mem' := by
    rintro f g ⟨D₁, hD₁, hf⟩ ⟨D₂, hD₂, hg⟩
    refine ⟨D₁ * D₂, Nat.mul_pos hD₁ hD₂, fun k ↦ ?_⟩
    obtain ⟨z₁, hz₁⟩ := hf k
    obtain ⟨z₂, hz₂⟩ := hg k
    refine ⟨D₂ * z₁ + D₁ * z₂, ?_⟩
    rw [map_add]
    push_cast
    rw [← hz₁, ← hz₂]
    ring
  zero_mem' := ⟨1, one_pos, fun _ ↦ ⟨0, by simp⟩⟩
  smul_mem' := by
    rintro q f ⟨D, hD, hf⟩
    refine ⟨q.den * D, Nat.mul_pos q.den_pos hD, fun k ↦ ?_⟩
    obtain ⟨z, hz⟩ := hf k
    refine ⟨q.num * z, ?_⟩
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    push_cast
    rw [← hz, ← Rat.mul_den_eq_num q]
    ring

/-- A power series with integer coefficients has bounded denominators. -/
theorem map_int_mem_boundedDenoms (F : PowerSeries ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) F ∈ boundedDenoms :=
  ⟨1, one_pos, fun k ↦ ⟨PowerSeries.coeff k F, by simp⟩⟩

/-- A constant series has bounded denominators. -/
theorem C_mem_boundedDenoms (q : ℚ) : PowerSeries.C q ∈ boundedDenoms := by
  have h : PowerSeries.C q = q • PowerSeries.map (Int.castRingHom ℚ) 1 := by
    rw [map_one, PowerSeries.smul_eq_C_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (map_int_mem_boundedDenoms 1)

/-- `θ` commutes with any change of coefficients. -/
theorem thetaOp_map_ringHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : PowerSeries R) :
    thetaOp (PowerSeries.map φ f) = PowerSeries.map φ (thetaOp f) := by
  have hD : PowerSeries.derivative (PowerSeries.map φ f) =
      PowerSeries.map φ (PowerSeries.derivative f) := by
    ext n
    simp [PowerSeries.coeff_derivative]
  rw [thetaOp, thetaOp, hD, map_mul, map_sub, map_one, map_pow, PowerSeries.map_X]

/-- Every `θ^k E₀` has bounded denominators (it has integer coefficients). -/
theorem iterate_energy_mem_boundedDenoms (k : ℕ) :
    (fun f : PowerSeries ℚ ↦ thetaOp f)^[k] energySeriesX ∈ boundedDenoms := by
  obtain ⟨F, hF⟩ := exists_int_energySeriesX
  have h : (fun f : PowerSeries ℚ ↦ thetaOp f)^[k] energySeriesX =
      PowerSeries.map (Int.castRingHom ℚ) ((fun f : PowerSeries ℤ ↦ thetaOp f)^[k] F) := by
    induction k with
    | zero => exact hF
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', thetaOp_map_ringHom]
  rw [h]
  exact map_int_mem_boundedDenoms _

/-- Applying `lam` to `z • θ^i Ψ` gives `lam z • Y₀` (if `i = 0`) plus a series with bounded
denominators. -/
theorem seriesFunctional_term_mem (lam : ℂ →ₗ[ℚ] ℚ) (z : ℂ) (i : ℕ) :
    seriesFunctional lam (z • (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC) -
      (if i = 0 then lam z • pressureSeriesX else 0) ∈ boundedDenoms := by
  rcases i with _ | k
  · rw [ite_eq_left (rfl : 0 = 0), Function.iterate_zero_apply, pressureSeriesC, smul_add,
      map_add, seriesFunctional_smul_map, add_sub_cancel_right, PowerSeries.smul_eq_C_mul,
      ← map_mul, seriesFunctional_C]
    exact C_mem_boundedDenoms _
  · rw [ite_eq_right (Nat.succ_ne_zero k), sub_zero, iterate_thetaOp_pressureSeriesC,
      seriesFunctional_smul_map]
    exact Submodule.smul_mem _ _ (iterate_energy_mem_boundedDenoms k)

/-- Descent: if `Σ_{j ≤ J} κ^j (Σ_{i ∈ s} c_{ij} θ^i Ψ - d_j) = 0` with `0 ∈ s`, then every
`c_{0j}` vanishes and `Σ_{i ∈ s} c_{ij} θ^i Ψ = d_j` for every `j ≤ J`. -/
theorem descent_of_sum_eq_zero (J : ℕ) (s : Finset ℕ) (hs : 0 ∈ s) (c : ℕ → ℕ → ℂ)
    (d : ℕ → ℂ)
    (h : ∑ j ∈ Finset.range (J + 1), artanhSeriesC ^ j *
      (∑ i ∈ s, c i j • (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC -
        PowerSeries.C (d j)) = 0) :
    ∀ j ∈ Finset.range (J + 1), c 0 j = 0 ∧
      ∑ i ∈ s, c i j • (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC =
        PowerSeries.C (d j) := by
  set G : ℕ → PowerSeries ℂ := fun j ↦
    ∑ i ∈ s, c i j • (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC -
      PowerSeries.C (d j) with hG
  have key : ∀ lam : ℂ →ₗ[ℚ] ℚ, ∀ j ∈ Finset.range (J + 1),
      lam (c 0 j) = 0 ∧ seriesFunctional lam (G j) = 0 := by
    intro lam
    have hm : ∀ j, HasBoundedDenoms
        (seriesFunctional lam (G j) - lam (c 0 j) • pressureSeriesX) := by
      intro j
      have hite : ∑ i ∈ s, (if i = 0 then lam (c i j) • pressureSeriesX else 0) =
          lam (c 0 j) • pressureSeriesX := by
        rw [Finset.sum_ite_eq', ite_eq_left hs]
      have e : seriesFunctional lam (G j) - lam (c 0 j) • pressureSeriesX =
          ∑ i ∈ s, (seriesFunctional lam
              (c i j • (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC) -
            if i = 0 then lam (c i j) • pressureSeriesX else 0) -
          PowerSeries.C (lam (d j)) := by
        rw [Finset.sum_sub_distrib, hite, hG, map_sub, map_sum, seriesFunctional_C]
        abel
      show _ ∈ boundedDenoms
      rw [e]
      exact Submodule.sub_mem _
        (Submodule.sum_mem _ fun i _ ↦ seriesFunctional_term_mem lam (c i j) i)
        (C_mem_boundedDenoms _)
    have hsum : ∑ j ∈ Finset.range (J + 1), artanhSeries ^ j *
        (lam (c 0 j) • pressureSeriesX +
          (seriesFunctional lam (G j) - lam (c 0 j) • pressureSeriesX)) = 0 := by
      simp only [add_sub_cancel]
      have h' := congrArg (seriesFunctional lam) h
      rw [map_sum, map_zero] at h'
      rw [← h']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [artanhSeriesC, ← map_pow, seriesFunctional_map_mul]
    intro j hj
    obtain ⟨h1, h2⟩ := ladic_independence J _ _ hm hsum j hj
    refine ⟨h1, ?_⟩
    rw [sub_eq_zero, h1, zero_smul] at h2
    exact h2
  intro j hj
  refine ⟨(Module.forall_dual_apply_eq_zero_iff ℚ (c 0 j)).mp fun lam ↦ (key lam j hj).1, ?_⟩
  rw [← sub_eq_zero]
  ext n
  rw [map_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun lam ↦ ?_
  have h' := congrArg (PowerSeries.coeff n) (key lam j hj).2
  rw [coeff_seriesFunctional, map_zero] at h'
  exact h'

/-- If `Σ_i a_i(κ) θ^i Ψ = b(κ)` with `a ≠ 0`, then the energy series satisfies a nontrivial
linear ODE in `θ` with constant coefficients and constant right-hand side. -/
theorem const_coeff_reduction (a : ℕ →₀ ℂ[X]) (ha : a ≠ 0) (b : ℂ[X])
    (h : (a.sum fun i c ↦ Polynomial.aeval artanhSeriesC c *
        (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC) =
      Polynomial.aeval artanhSeriesC b) :
    ∃ (Q : ℂ[X]) (β : ℂ), Q ≠ 0 ∧
      (Q.sum fun i q ↦ q • (fun f : PowerSeries ℂ ↦ thetaOp f)^[i]
        (PowerSeries.map (algebraMap ℚ ℂ) energySeriesX)) = PowerSeries.C β := by
  classical
  set J := (a.support.sup fun i ↦ (a i).natDegree) + b.natDegree
  have hdeg : ∀ i, (a i).natDegree ≤ J := by
    intro i
    by_cases hi : i ∈ a.support
    · exact le_add_right (Finset.le_sup (f := fun i ↦ (a i).natDegree) hi)
    · rw [Finsupp.notMem_support_iff.mp hi, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hbdeg : b.natDegree ≤ J := Nat.le_add_left _ _
  have h1 : ∑ j ∈ Finset.range (J + 1), artanhSeriesC ^ j *
      (∑ i ∈ insert 0 a.support, (a i).coeff j •
        (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC -
        PowerSeries.C (b.coeff j)) = 0 := by
    have e1 : ∀ i, Polynomial.aeval artanhSeriesC (a i) *
        (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC =
        ∑ j ∈ Finset.range (J + 1), artanhSeriesC ^ j *
          ((a i).coeff j • (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC) := by
      intro i
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (hdeg i)), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm]
    have e2 : Polynomial.aeval artanhSeriesC b =
        ∑ j ∈ Finset.range (J + 1), artanhSeriesC ^ j * PowerSeries.C (b.coeff j) := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hbdeg)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.smul_eq_C_mul, mul_comm]
    rw [Finsupp.sum_of_support_subset a (Finset.subset_insert 0 a.support) _
      (fun i _ ↦ by simp), e2] at h
    simp only [e1] at h
    rw [Finset.sum_comm] at h
    simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have h2 := descent_of_sum_eq_zero J (insert 0 a.support) (Finset.mem_insert_self 0 _)
    (fun i j ↦ (a i).coeff j) (fun j ↦ b.coeff j) h1
  have ha0 : a 0 = 0 := by
    ext j
    rw [Polynomial.coeff_zero]
    by_cases hj : j ≤ J
    · exact (h2 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).1
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg 0) (not_le.mp hj))
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hai₀ : a i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  have hi₀0 : i₀ ≠ 0 := by
    rintro rfl
    exact hai₀ ha0
  have hj₀ : (a i₀).coeff (a i₀).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hai₀
  refine ⟨∑ i ∈ insert 0 a.support, Polynomial.monomial (i - 1) ((a i).coeff (a i₀).natDegree),
    b.coeff (a i₀).natDegree, ?_, ?_⟩
  · intro hQ
    apply hj₀
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff (i₀ - 1)) hQ
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single i₀ ?_ (fun h ↦ absurd (Finset.mem_insert_of_mem hi₀) h)] at hc
    · simpa using hc
    · intro i _ hne
      split_ifs with hii
      · have hi0 : i = 0 := by omega
        rw [hi0, ha0, Polynomial.coeff_zero]
      · rfl
  · rw [← (h2 (a i₀).natDegree (Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg i₀)))).2]
    have hL : ∀ Q : ℂ[X], (Q.sum fun i q ↦ q • (fun f : PowerSeries ℂ ↦ thetaOp f)^[i]
        (PowerSeries.map (algebraMap ℚ ℂ) energySeriesX)) =
        Polynomial.lsum (fun i ↦ LinearMap.toSpanSingleton ℂ (PowerSeries ℂ)
          ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i]
            (PowerSeries.map (algebraMap ℚ ℂ) energySeriesX))) Q := fun Q ↦ rfl
    rw [hL, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp),
      LinearMap.toSpanSingleton_apply]
    rcases i with _ | k
    · rw [ha0, Polynomial.coeff_zero, zero_smul, zero_smul]
    · rw [Nat.add_sub_cancel, ← thetaOp_pressureSeriesC, ← Function.iterate_succ_apply]

end Ising3D
