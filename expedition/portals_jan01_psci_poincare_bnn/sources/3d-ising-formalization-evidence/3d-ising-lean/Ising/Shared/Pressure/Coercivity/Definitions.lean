import Ising.Shared.Pressure.ZeroField.Endpoint
import Ising.Shared.Pressure.Convergence.IsoPressureSeries
import Ising.Shared.Pressure.ZeroField.Decimation

/-!
# Curvature floors of the pressure: definitions (module `coerc_`)

Definitions for the formalisation of claim SCALAR-COMPACT-COERCIVITY-v2 of the upstream package
(and of the coupling part of CURVATURE-LOWER-BOUNDS-v1). On a finite region `Λ ⊆ ℤ³` with free
boundary the energy is `E = Σ_{bonds} σ_x σ_y`; its variance in the Gibbs state is the second
derivative of `log Z_Λ` in the coupling.

* `coerc_energy`, `coerc_var`: the energy and its variance in the isotropic free state;
* `coerc_dirEnergy`, `coerc_quad`: the directional energies and the quadratic form of their
  covariance matrix in the anisotropic free state;
* `coerc_g`: the comparison function `(1/12) log cosh 6K`;
* `coerc_Kz`: the coupling as a function of the temperature coordinate `z = log cosh 6K`;
* `coerc_rderiv`: the right derivative of the pressure.

The file also contains the elementary properties of the finite-volume Gibbs expectation used
by the module (linearity, monotonicity, the exponential form of the zero-field weight).
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- The energy `E(S) = Σ_{b ∈ bonds Λ} σ_x σ_{x + e_d}` of the configuration with minus set `S`. -/
def coerc_energy (Λ : Finset Site) (S : Finset Site) : ℝ := ∑ b ∈ bonds Λ, bondSpin b S

/-- The variance of the energy in the free isotropic Gibbs state of `Λ` at coupling `K`. -/
def coerc_var (Λ : Finset Site) (K : ℝ) : ℝ :=
  gibbs Λ (fun _ ↦ K) 0 (fun S ↦ coerc_energy Λ S ^ 2) -
    gibbs Λ (fun _ ↦ K) 0 (coerc_energy Λ) ^ 2

/-- The energy of the bonds of direction `d`. -/
def coerc_dirEnergy (Λ : Finset Site) (d : Fin 3) (S : Finset Site) : ℝ :=
  ∑ b ∈ (bonds Λ).filter (fun b ↦ b.2 = d), bondSpin b S

/-- The quadratic form `vᵀ (Cov E_d E_{d'}) v` of the free anisotropic Gibbs state. -/
def coerc_quad (Λ : Finset Site) (K : Fin 3 → ℝ) (v : Fin 3 → ℝ) : ℝ :=
  gibbs Λ K 0 (fun S ↦ (∑ d, v d * coerc_dirEnergy Λ d S) ^ 2) -
    gibbs Λ K 0 (fun S ↦ ∑ d, v d * coerc_dirEnergy Λ d S) ^ 2

/-- The comparison function `g(K) = (1/12) log cosh 6K`, with `g'' = 3 sech² 6K`. -/
def coerc_g (K : ℝ) : ℝ := Real.log (Real.cosh (6 * K)) / 12

/-- The coupling as a function of the temperature coordinate `z = log cosh 6K`. -/
def coerc_Kz (z : ℝ) : ℝ := Real.arcosh (Real.exp z) / 6

/-- The right derivative of the pressure, `ψ'_+(a)`. -/
def coerc_rderiv (a : ℝ) : ℝ := derivWithin isoPressure (Set.Ioi a) a

/-- The weighted energy `Σ_b u_{d(b)} σ_b`: the exponent of the zero-field Boltzmann weight for
`u = K`, and the directional combination `Σ_d u_d E_d`. -/
def coerc_wEnergy (Λ : Finset Site) (u : Fin 3 → ℝ) (S : Finset Site) : ℝ :=
  ∑ b ∈ bonds Λ, u b.2 * bondSpin b S

/-- At zero field the Boltzmann weight is `exp (Σ_b K_{d(b)} σ_b)`. -/
theorem coerc_boltzmann_eq (Λ : Finset Site) (K : Fin 3 → ℝ) (S : Finset Site) :
    boltzmann Λ K 0 S = Real.exp (coerc_wEnergy Λ K S) := by
  simp only [boltzmann, coerc_wEnergy, bondSpin, zero_mul, add_zero, mul_assoc]

/-- The zero-field Gibbs expectation as a ratio of sums of exponential weights. -/
theorem coerc_gibbs_eq (Λ : Finset Site) (K : Fin 3 → ℝ) (A : Finset Site → ℝ) :
    gibbs Λ K 0 A = (∑ S ∈ Λ.powerset, A S * Real.exp (coerc_wEnergy Λ K S)) /
      ∑ S ∈ Λ.powerset, Real.exp (coerc_wEnergy Λ K S) := by
  simp only [gibbs, partitionFn, coerc_boltzmann_eq]

/-- The zero-field partition function as a sum of exponential weights. -/
theorem coerc_partitionFn_eq (Λ : Finset Site) (K : Fin 3 → ℝ) :
    partitionFn Λ K 0 = ∑ S ∈ Λ.powerset, Real.exp (coerc_wEnergy Λ K S) := by
  simp only [partitionFn, coerc_boltzmann_eq]

/-- The directional combination `Σ_d v_d E_d` is the weighted energy with weights `v`. -/
theorem coerc_sum_dirEnergy (Λ : Finset Site) (v : Fin 3 → ℝ) (S : Finset Site) :
    ∑ d, v d * coerc_dirEnergy Λ d S = coerc_wEnergy Λ v S := by
  unfold coerc_dirEnergy coerc_wEnergy
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun b : Bond ↦ b.2) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  rw [(Finset.mem_filter.1 hb).2]

/-- The weighted energy with constant weights `K` is `K` times the energy. -/
theorem coerc_wEnergy_const (Λ : Finset Site) (K : ℝ) (S : Finset Site) :
    coerc_wEnergy Λ (fun _ ↦ K) S = K * coerc_energy Λ S := by
  simp only [coerc_wEnergy, coerc_energy, Finset.mul_sum]

/-- The weighted energy with unit weights is the energy. -/
theorem coerc_wEnergy_one (Λ : Finset Site) (S : Finset Site) :
    coerc_wEnergy Λ (fun _ ↦ 1) S = coerc_energy Λ S := by
  rw [coerc_wEnergy_const, one_mul]

/-- The isotropic energy variance is the quadratic form of the covariance matrix of the
directional energies in the direction `(1, 1, 1)`. -/
theorem coerc_var_eq_quad (Λ : Finset Site) (K : ℝ) :
    coerc_var Λ K = coerc_quad Λ (fun _ ↦ K) (fun _ ↦ 1) := by
  unfold coerc_var coerc_quad
  simp only [coerc_sum_dirEnergy, coerc_wEnergy_one]

/-- The Gibbs expectation depends only on the values of the observable on the configurations
of the region. -/
theorem coerc_gibbs_congr (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) {A B : Finset Site → ℝ}
    (hAB : ∀ S ∈ Λ.powerset, A S = B S) : gibbs Λ K h A = gibbs Λ K h B := by
  unfold gibbs
  congr 1
  exact Finset.sum_congr rfl fun S hS ↦ by rw [hAB S hS]

/-- The Boltzmann weight is positive. -/
theorem coerc_boltzmann_pos (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) (S : Finset Site) :
    0 < boltzmann Λ K h S := Real.exp_pos _

/-- The Gibbs expectation is monotone in the observable. -/
theorem coerc_gibbs_mono (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) {A B : Finset Site → ℝ}
    (hAB : ∀ S ∈ Λ.powerset, A S ≤ B S) : gibbs Λ K h A ≤ gibbs Λ K h B := by
  unfold gibbs
  refine div_le_div_of_nonneg_right ?_ (partitionFn_pos Λ K h).le
  exact Finset.sum_le_sum fun S hS ↦
    mul_le_mul_of_nonneg_right (hAB S hS) (coerc_boltzmann_pos Λ K h S).le

/-- The Gibbs expectation of a constant is the constant. -/
theorem coerc_gibbs_const (Λ : Finset Site) (K : Fin 3 → ℝ) (h c : ℝ) :
    gibbs Λ K h (fun _ ↦ c) = c := by
  unfold gibbs
  rw [← Finset.mul_sum, mul_div_assoc]
  have hZ : (∑ S ∈ Λ.powerset, boltzmann Λ K h S) / partitionFn Λ K h = 1 :=
    div_self (partitionFn_pos Λ K h).ne'
  rw [hZ, mul_one]

/-- The Gibbs expectation of a nonnegative observable is nonnegative. -/
theorem coerc_gibbs_nonneg (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ) {A : Finset Site → ℝ}
    (hA : ∀ S ∈ Λ.powerset, 0 ≤ A S) : 0 ≤ gibbs Λ K h A := by
  have := coerc_gibbs_mono Λ K h (A := fun _ ↦ 0) (B := A) hA
  rwa [coerc_gibbs_const] at this

/-- The Gibbs expectation commutes with multiplication by a constant. -/
theorem coerc_gibbs_const_mul (Λ : Finset Site) (K : Fin 3 → ℝ) (h c : ℝ)
    (A : Finset Site → ℝ) : gibbs Λ K h (fun S ↦ c * A S) = c * gibbs Λ K h A := by
  unfold gibbs
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ mul_assoc _ _ _

end

end Ising3D
