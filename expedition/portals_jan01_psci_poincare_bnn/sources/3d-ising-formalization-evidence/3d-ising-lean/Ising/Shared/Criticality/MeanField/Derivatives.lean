import Ising.Shared.Lattice.GibbsStates.GibbsBetaDeriv

/-!
# Mean-field bound for the magnetization: derivatives in the coupling and in the field

Finite-volume derivative identities for the isotropic model on a finite region `Λ ⊆ ℤ³` with
free boundary, at coupling `b` and field `h` (weight `exp (b Σ_{bonds} σσ + h Σ_x σ_x)`),
generalising `hasDerivAt_gibbs` and `hasDerivAt_log_partitionFn` (zero field) of
`GibbsBetaDeriv`:

* `magMF_hasDerivAt_gibbs_coupling`: `∂_b ⟨A⟩ = Σ_{bonds e} (⟨A σ_e⟩ - ⟨A⟩ ⟨σ_e⟩)`;
* `magMF_hasDerivAt_gibbs_field`: `∂_h ⟨A⟩ = Σ_{x ∈ Λ} (⟨A σ_x⟩ - ⟨A⟩ ⟨σ_x⟩)`;
* `magMF_hasDerivAt_log_partitionFn_coupling`: `∂_b log Z = Σ_{bonds e} ⟨σ_e⟩`;
* `magMF_hasDerivAt_log_partitionFn_field`: `∂_h log Z = Σ_{x ∈ Λ} ⟨σ_x⟩`.
-/

namespace Ising3D

/-- The Boltzmann weight at isotropic coupling `b` and field `h` is
`exp (b Σ_{bonds} σ_e + h Σ_x σ_x)`. -/
theorem magMF_boltzmann_eq_exp (Λ : Finset Site) (b h : ℝ) (S : Finset Site) :
    boltzmann Λ (fun _ ↦ b) h S =
      Real.exp (b * ∑ e ∈ bonds Λ, bondSpin e S + h * ∑ x ∈ Λ, spin S x) := by
  simp only [boltzmann, bondSpin, Finset.mul_sum, mul_assoc]

/-- The derivative of an exponential of an affine function:
`d/dt exp (t c + d) = c exp (t c + d)`. -/
theorem magMF_hasDerivAt_exp_affine (c d t : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ Real.exp (t' * c + d)) (c * Real.exp (t * c + d)) t := by
  simpa [mul_comm] using (((hasDerivAt_id t).mul_const c).add_const d).exp

/-- Linearity of the Gibbs expectation in the observable: `Σ_i ⟨f_i⟩ = ⟨Σ_i f_i⟩`. -/
theorem magMF_sum_gibbs {ι : Type*} (s : Finset ι) (Λ : Finset Site) (K : Fin 3 → ℝ) (h : ℝ)
    (f : ι → Finset Site → ℝ) :
    ∑ i ∈ s, gibbs Λ K h (f i) = gibbs Λ K h (fun S ↦ ∑ i ∈ s, f i S) := by
  simp only [gibbs, Finset.sum_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]

/-- The derivative of a ratio of exponential sums: for weights `exp (t H_i + G_i)`,
`d/dt ⟨A⟩_t = ⟨A H⟩_t - ⟨A⟩_t ⟨H⟩_t`. -/
theorem magMF_hasDerivAt_ratio {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (A H G : ι → ℝ)
    (t : ℝ) :
    HasDerivAt
      (fun t' : ℝ ↦ (∑ i ∈ s, A i * Real.exp (t' * H i + G i)) /
        ∑ i ∈ s, Real.exp (t' * H i + G i))
      ((∑ i ∈ s, A i * H i * Real.exp (t * H i + G i)) / (∑ i ∈ s, Real.exp (t * H i + G i)) -
        (∑ i ∈ s, A i * Real.exp (t * H i + G i)) / (∑ i ∈ s, Real.exp (t * H i + G i)) *
          ((∑ i ∈ s, H i * Real.exp (t * H i + G i)) / ∑ i ∈ s, Real.exp (t * H i + G i))) t := by
  have hN : HasDerivAt (fun t' : ℝ ↦ ∑ i ∈ s, A i * Real.exp (t' * H i + G i))
      (∑ i ∈ s, A i * (H i * Real.exp (t * H i + G i))) t :=
    HasDerivAt.fun_sum fun i _ ↦ (magMF_hasDerivAt_exp_affine (H i) (G i) t).const_mul (A i)
  have hZ : HasDerivAt (fun t' : ℝ ↦ ∑ i ∈ s, Real.exp (t' * H i + G i))
      (∑ i ∈ s, H i * Real.exp (t * H i + G i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ magMF_hasDerivAt_exp_affine (H i) (G i) t
  have hZpos : 0 < ∑ i ∈ s, Real.exp (t * H i + G i) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) hs
  convert hN.div hZ hZpos.ne' using 1
  simp only [mul_assoc]
  generalize ∑ i ∈ s, Real.exp (t * H i + G i) = Z at hZpos ⊢
  generalize ∑ i ∈ s, A i * (H i * Real.exp (t * H i + G i)) = P
  generalize ∑ i ∈ s, A i * Real.exp (t * H i + G i) = N
  generalize ∑ i ∈ s, H i * Real.exp (t * H i + G i) = Q
  field_simp

/-- The derivative of the logarithm of an exponential sum: for weights `exp (t H_i + G_i)`,
`d/dt log Z_t = ⟨H⟩_t`. -/
theorem magMF_hasDerivAt_log_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (H G : ι → ℝ)
    (t : ℝ) :
    HasDerivAt (fun t' : ℝ ↦ Real.log (∑ i ∈ s, Real.exp (t' * H i + G i)))
      ((∑ i ∈ s, H i * Real.exp (t * H i + G i)) / ∑ i ∈ s, Real.exp (t * H i + G i)) t := by
  have hZ : HasDerivAt (fun t' : ℝ ↦ ∑ i ∈ s, Real.exp (t' * H i + G i))
      (∑ i ∈ s, H i * Real.exp (t * H i + G i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ magMF_hasDerivAt_exp_affine (H i) (G i) t
  exact hZ.log (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) hs).ne'

/-- **Derivative in the coupling at fixed field.** The `b`-derivative of a finite-volume
expectation is the sum of its covariances with the bond variables:
`∂_b ⟨A⟩_{Λ,b,h} = Σ_{e ∈ bonds Λ} (⟨A σ_e⟩ - ⟨A⟩ ⟨σ_e⟩)`. -/
theorem magMF_hasDerivAt_gibbs_coupling (Λ : Finset Site) (A : Finset Site → ℝ) (b h : ℝ) :
    HasDerivAt (fun b' : ℝ ↦ gibbs Λ (fun _ ↦ b') h A)
      (∑ e ∈ bonds Λ, (gibbs Λ (fun _ ↦ b) h (fun S ↦ A S * bondSpin e S) -
        gibbs Λ (fun _ ↦ b) h A * gibbs Λ (fun _ ↦ b) h (bondSpin e))) b := by
  have hfun : (fun b' : ℝ ↦ gibbs Λ (fun _ ↦ b') h A) = fun b' ↦
      (∑ S ∈ Λ.powerset, A S *
          Real.exp (b' * (∑ e ∈ bonds Λ, bondSpin e S) + h * ∑ x ∈ Λ, spin S x)) /
        ∑ S ∈ Λ.powerset,
          Real.exp (b' * (∑ e ∈ bonds Λ, bondSpin e S) + h * ∑ x ∈ Λ, spin S x) := by
    funext b'
    simp only [gibbs, partitionFn, magMF_boltzmann_eq_exp]
  rw [hfun, Finset.sum_sub_distrib, ← Finset.mul_sum, magMF_sum_gibbs, magMF_sum_gibbs]
  convert magMF_hasDerivAt_ratio Λ.powerset ⟨∅, Finset.empty_mem_powerset Λ⟩ A
    (fun S ↦ ∑ e ∈ bonds Λ, bondSpin e S) (fun S ↦ h * ∑ x ∈ Λ, spin S x) b using 1
  simp only [gibbs, partitionFn, magMF_boltzmann_eq_exp, ← Finset.mul_sum]

/-- **Derivative in the field.** The `h`-derivative of a finite-volume expectation is the sum
of its covariances with the spins: `∂_h ⟨A⟩_{Λ,b,h} = Σ_{x ∈ Λ} (⟨A σ_x⟩ - ⟨A⟩ ⟨σ_x⟩)`. -/
theorem magMF_hasDerivAt_gibbs_field (Λ : Finset Site) (A : Finset Site → ℝ) (b h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ gibbs Λ (fun _ ↦ b) h' A)
      (∑ x ∈ Λ, (gibbs Λ (fun _ ↦ b) h (fun S ↦ A S * spin S x) -
        gibbs Λ (fun _ ↦ b) h A * gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S x))) h := by
  have hB : ∀ (h' : ℝ) (S : Finset Site), boltzmann Λ (fun _ ↦ b) h' S =
      Real.exp (h' * (∑ x ∈ Λ, spin S x) + b * ∑ e ∈ bonds Λ, bondSpin e S) :=
    fun h' S ↦ by rw [magMF_boltzmann_eq_exp, add_comm]
  have hfun : (fun h' : ℝ ↦ gibbs Λ (fun _ ↦ b) h' A) = fun h' ↦
      (∑ S ∈ Λ.powerset, A S *
          Real.exp (h' * (∑ x ∈ Λ, spin S x) + b * ∑ e ∈ bonds Λ, bondSpin e S)) /
        ∑ S ∈ Λ.powerset,
          Real.exp (h' * (∑ x ∈ Λ, spin S x) + b * ∑ e ∈ bonds Λ, bondSpin e S) := by
    funext h'
    simp only [gibbs, partitionFn, hB]
  rw [hfun, Finset.sum_sub_distrib, ← Finset.mul_sum, magMF_sum_gibbs, magMF_sum_gibbs]
  convert magMF_hasDerivAt_ratio Λ.powerset ⟨∅, Finset.empty_mem_powerset Λ⟩ A
    (fun S ↦ ∑ x ∈ Λ, spin S x) (fun S ↦ b * ∑ e ∈ bonds Λ, bondSpin e S) h using 1
  simp only [gibbs, partitionFn, hB, ← Finset.mul_sum]

/-- The `b`-derivative of `log Z_Λ(b, h)` is the sum of the bond expectations. -/
theorem magMF_hasDerivAt_log_partitionFn_coupling (Λ : Finset Site) (b h : ℝ) :
    HasDerivAt (fun b' : ℝ ↦ Real.log (partitionFn Λ (fun _ ↦ b') h))
      (∑ e ∈ bonds Λ, gibbs Λ (fun _ ↦ b) h (bondSpin e)) b := by
  have hfun : (fun b' : ℝ ↦ Real.log (partitionFn Λ (fun _ ↦ b') h)) = fun b' ↦
      Real.log (∑ S ∈ Λ.powerset,
        Real.exp (b' * (∑ e ∈ bonds Λ, bondSpin e S) + h * ∑ x ∈ Λ, spin S x)) := by
    funext b'
    simp only [partitionFn, magMF_boltzmann_eq_exp]
  rw [hfun, magMF_sum_gibbs]
  convert magMF_hasDerivAt_log_sum Λ.powerset ⟨∅, Finset.empty_mem_powerset Λ⟩
    (fun S ↦ ∑ e ∈ bonds Λ, bondSpin e S) (fun S ↦ h * ∑ x ∈ Λ, spin S x) b using 1
  simp only [gibbs, partitionFn, magMF_boltzmann_eq_exp]

/-- The `h`-derivative of `log Z_Λ(b, h)` is the sum of the magnetizations. -/
theorem magMF_hasDerivAt_log_partitionFn_field (Λ : Finset Site) (b h : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ Real.log (partitionFn Λ (fun _ ↦ b) h'))
      (∑ x ∈ Λ, gibbs Λ (fun _ ↦ b) h (fun S ↦ spin S x)) h := by
  have hB : ∀ (h' : ℝ) (S : Finset Site), boltzmann Λ (fun _ ↦ b) h' S =
      Real.exp (h' * (∑ x ∈ Λ, spin S x) + b * ∑ e ∈ bonds Λ, bondSpin e S) :=
    fun h' S ↦ by rw [magMF_boltzmann_eq_exp, add_comm]
  have hfun : (fun h' : ℝ ↦ Real.log (partitionFn Λ (fun _ ↦ b) h')) = fun h' ↦
      Real.log (∑ S ∈ Λ.powerset,
        Real.exp (h' * (∑ x ∈ Λ, spin S x) + b * ∑ e ∈ bonds Λ, bondSpin e S)) := by
    funext h'
    simp only [partitionFn, hB]
  rw [hfun, magMF_sum_gibbs]
  convert magMF_hasDerivAt_log_sum Λ.powerset ⟨∅, Finset.empty_mem_powerset Λ⟩
    (fun S ↦ ∑ x ∈ Λ, spin S x) (fun S ↦ b * ∑ e ∈ bonds Λ, bondSpin e S) h using 1
  simp only [gibbs, partitionFn, hB]

end Ising3D
