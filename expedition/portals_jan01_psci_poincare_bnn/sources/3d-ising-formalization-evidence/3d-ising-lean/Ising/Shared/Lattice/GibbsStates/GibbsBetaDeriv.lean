import Ising.Shared.Lattice.Graphs.LatticeGibbsBridge
import Ising.Shared.Lattice.Clusters.ClusterDefs

/-!
# Derivatives in `β` of finite-volume expectations and of `log Z`
-/

namespace Ising3D

/-- The spin product across the bond `b`. -/
def bondSpin (b : Bond) (S : Finset Site) : ℝ := spin S b.1 * spin S (b.1 + unitVec b.2)

/-- At isotropic coupling `β` and zero field, the Boltzmann weight is `exp (β * ∑_b σ_b)`. -/
theorem boltzmann_iso_zero_field_eq_exp (Λ : Finset Site) (β : ℝ) (S : Finset Site) :
    boltzmann Λ (fun _ ↦ β) 0 S = Real.exp (β * ∑ b ∈ bonds Λ, bondSpin b S) := by
  simp only [boltzmann, bondSpin, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum,
    mul_assoc]

/-- The `β`-derivative of a finite-volume expectation is the sum of its covariances with the
bond variables. -/
theorem hasDerivAt_gibbs (Λ : Finset Site) (A : Finset Site → ℝ) (β : ℝ) :
    HasDerivAt (fun β' : ℝ ↦ gibbs Λ (fun _ ↦ β') 0 A)
      (∑ b ∈ bonds Λ, (gibbs Λ (fun _ ↦ β) 0 (fun S ↦ A S * bondSpin b S) -
        gibbs Λ (fun _ ↦ β) 0 A * gibbs Λ (fun _ ↦ β) 0 (bondSpin b))) β := by
  set H : Finset Site → ℝ := fun S ↦ ∑ b ∈ bonds Λ, bondSpin b S
  have hB : ∀ β' S, boltzmann Λ (fun _ ↦ β') 0 S = Real.exp (β' * H S) :=
    fun β' S ↦ boltzmann_iso_zero_field_eq_exp Λ β' S
  have hE : ∀ S, HasDerivAt (fun β' ↦ Real.exp (β' * H S)) (H S * Real.exp (β * H S)) β := by
    intro S
    simpa [mul_comm] using ((hasDerivAt_id β).mul_const (H S)).exp
  have hN : HasDerivAt (fun β' ↦ ∑ S ∈ Λ.powerset, A S * Real.exp (β' * H S))
      (∑ S ∈ Λ.powerset, A S * (H S * Real.exp (β * H S))) β :=
    HasDerivAt.fun_sum fun S _ ↦ (hE S).const_mul (A S)
  have hZ : HasDerivAt (fun β' ↦ ∑ S ∈ Λ.powerset, Real.exp (β' * H S))
      (∑ S ∈ Λ.powerset, H S * Real.exp (β * H S)) β :=
    HasDerivAt.fun_sum fun S _ ↦ hE S
  have hZpos : 0 < ∑ S ∈ Λ.powerset, Real.exp (β * H S) := by
    have := partitionFn_pos Λ (fun _ ↦ β) 0
    simpa only [partitionFn, hB] using this
  have hlin : ∀ f : Bond → Finset Site → ℝ, ∑ b ∈ bonds Λ, gibbs Λ (fun _ ↦ β) 0 (f b) =
      gibbs Λ (fun _ ↦ β) 0 (fun S ↦ ∑ b ∈ bonds Λ, f b S) := by
    intro f
    simp only [gibbs, Finset.sum_mul, ← Finset.sum_div]
    rw [Finset.sum_comm]
  have hfun : (fun β' ↦ gibbs Λ (fun _ ↦ β') 0 A) = fun β' ↦
      (∑ S ∈ Λ.powerset, A S * Real.exp (β' * H S)) /
        ∑ S ∈ Λ.powerset, Real.exp (β' * H S) := by
    funext β'
    simp only [gibbs, partitionFn, hB]
  rw [hfun, Finset.sum_sub_distrib, ← Finset.mul_sum, hlin, hlin]
  convert hN.div hZ hZpos.ne' using 1
  simp only [gibbs, partitionFn, hB, ← Finset.mul_sum]
  have e1 : ∀ x, (∑ i ∈ bonds Λ, bondSpin i x) = H x := fun _ ↦ rfl
  simp only [e1, mul_assoc]
  generalize ∑ x ∈ Λ.powerset, Real.exp (β * H x) = Z at hZpos ⊢
  generalize ∑ x ∈ Λ.powerset, A x * (H x * Real.exp (β * H x)) = P
  generalize ∑ x ∈ Λ.powerset, A x * Real.exp (β * H x) = N
  generalize ∑ x ∈ Λ.powerset, H x * Real.exp (β * H x) = Q
  field_simp

/-- The `β`-derivative of `log Z_Λ` is the sum of the bond expectations. -/
theorem hasDerivAt_log_partitionFn (Λ : Finset Site) (β : ℝ) :
    HasDerivAt (fun β' : ℝ ↦ Real.log (partitionFn Λ (fun _ ↦ β') 0))
      (∑ b ∈ bonds Λ, gibbs Λ (fun _ ↦ β) 0 (bondSpin b)) β := by
  set H : Finset Site → ℝ := fun S ↦ ∑ b ∈ bonds Λ, bondSpin b S
  have hB : ∀ β' S, boltzmann Λ (fun _ ↦ β') 0 S = Real.exp (β' * H S) :=
    fun β' S ↦ boltzmann_iso_zero_field_eq_exp Λ β' S
  have hE : ∀ S, HasDerivAt (fun β' ↦ Real.exp (β' * H S)) (H S * Real.exp (β * H S)) β := by
    intro S
    simpa [mul_comm] using ((hasDerivAt_id β).mul_const (H S)).exp
  have hZ : HasDerivAt (fun β' ↦ partitionFn Λ (fun _ ↦ β') 0)
      (∑ S ∈ Λ.powerset, H S * Real.exp (β * H S)) β := by
    simp only [partitionFn, hB]
    exact HasDerivAt.fun_sum fun S _ ↦ hE S
  convert hZ.log (partitionFn_pos Λ (fun _ ↦ β) 0).ne' using 1
  simp only [gibbs, ← Finset.sum_div, hB]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  rfl

end Ising3D
