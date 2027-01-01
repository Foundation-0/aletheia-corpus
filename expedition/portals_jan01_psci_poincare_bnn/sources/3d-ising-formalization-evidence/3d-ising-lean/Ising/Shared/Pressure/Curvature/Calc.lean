import Ising.Shared.Pressure.Curvature.Definitions

/-!
# θ-curvature: calculus of weighted ensembles

For a finite nonempty family `𝒜` of edge sets and edge weights `u, v`, the function
`s ↦ log Z(u + s v)` has derivative `⟨ℓ_v⟩` and second derivative `Var(ℓ_v)`, the averages being
taken with the weights `exp ℓ_{u + s v}` (`curvTheta_hasDerivAt_logZ`,
`curvTheta_hasDerivAt_avg`, `curvTheta_iteratedDeriv_logZ`). The two-point function
`s ↦ log(e^{a + s b} + e^{a' + s b'})` has second derivative
`(b - b')² e^{a + s b} e^{a' + s b'} / (e^{a + s b} + e^{a' + s b'})²`
(`curvTheta_hasDerivAt_two`, `curvTheta_hasDerivAt_two'`).
-/

open Filter Topology

namespace Ising3D

noncomputable section

variable {α : Type*}

/-- The additive weight is linear in the edge weights along a line. -/
theorem curvTheta_ell_add_smul (u v : α → ℝ) (s : ℝ) (A : Finset α) :
    curvTheta_ell (u + s • v) A = curvTheta_ell u A + s * curvTheta_ell v A := by
  simp only [curvTheta_ell, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- The additive weight of the empty set is `0`. -/
theorem curvTheta_ell_empty (u : α → ℝ) : curvTheta_ell u ∅ = 0 := by
  simp [curvTheta_ell]

/-- The partition function of a nonempty family is positive. -/
theorem curvTheta_Z_pos {𝒜 : Finset (Finset α)} (h : 𝒜.Nonempty) (u : α → ℝ) :
    0 < curvTheta_Z 𝒜 u :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) h

/-- The derivative of `s ↦ log Z(u + s v)` is the average of `ℓ_v`. -/
theorem curvTheta_hasDerivAt_logZ {𝒜 : Finset (Finset α)} (h : 𝒜.Nonempty) (u v : α → ℝ)
    (s : ℝ) :
    HasDerivAt (fun y ↦ Real.log (curvTheta_Z 𝒜 (u + y • v)))
      (curvTheta_avg 𝒜 (u + s • v) (curvTheta_ell v)) s := by
  have hd := coerc_logSumExp_hasDerivAt 𝒜 h
    (fun A y ↦ curvTheta_ell u A + y * curvTheta_ell v A) (fun A _ ↦ curvTheta_ell v A) s
    (fun A _ ↦ (hasDerivAt_mul_const _).const_add _)
  simp only [curvTheta_Z, curvTheta_avg, curvTheta_ell_add_smul]
  exact hd

/-- The derivative of `s ↦ ⟨ℓ_v⟩_{u + s v}` is the variance of `ℓ_v`. -/
theorem curvTheta_hasDerivAt_avg {𝒜 : Finset (Finset α)} (h : 𝒜.Nonempty) (u v : α → ℝ)
    (s : ℝ) :
    HasDerivAt (fun y ↦ curvTheta_avg 𝒜 (u + y • v) (curvTheta_ell v))
      (curvTheta_var 𝒜 (u + s • v) v) s := by
  have hd := coerc_logSumExp_hasDerivAt_mean 𝒜 h
    (fun A y ↦ curvTheta_ell u A + y * curvTheta_ell v A) (fun A _ ↦ curvTheta_ell v A)
    (fun _ _ ↦ 0) s (fun A _ ↦ (hasDerivAt_mul_const _).const_add _)
    (fun A _ ↦ hasDerivAt_const _ _)
  simp only [curvTheta_var, curvTheta_Z, curvTheta_avg, curvTheta_ell_add_smul, zero_add] at hd ⊢
  exact hd

/-- The second derivative of `s ↦ log Z(u + s v)` is the variance of `ℓ_v`. -/
theorem curvTheta_iteratedDeriv_logZ {𝒜 : Finset (Finset α)} (h : 𝒜.Nonempty) (u v : α → ℝ)
    (s : ℝ) :
    iteratedDeriv 2 (fun y ↦ Real.log (curvTheta_Z 𝒜 (u + y • v))) s =
      curvTheta_var 𝒜 (u + s • v) v := by
  have h1 : deriv (fun y ↦ Real.log (curvTheta_Z 𝒜 (u + y • v))) =
      fun y ↦ curvTheta_avg 𝒜 (u + y • v) (curvTheta_ell v) :=
    funext fun y ↦ (curvTheta_hasDerivAt_logZ h u v y).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  exact (curvTheta_hasDerivAt_avg h u v s).deriv

/-- The variance is nonnegative. -/
theorem curvTheta_var_nonneg {𝒜 : Finset (Finset α)} (h : 𝒜.Nonempty) (u v : α → ℝ) :
    0 ≤ curvTheta_var 𝒜 u v := by
  have hq := coerc_sq_mean_le 𝒜 (curvTheta_ell v) (fun A ↦ Real.exp (curvTheta_ell u A))
    (fun _ _ ↦ (Real.exp_pos _).le) (curvTheta_Z_pos h u)
  unfold curvTheta_var curvTheta_avg
  unfold curvTheta_Z at hq ⊢
  linarith

/-! ### The two-point function -/

/-- The two-point log-sum-exp `log(e^{a + s b} + e^{a' + s b'})`. -/
def curvTheta_two (a b a' b' s : ℝ) : ℝ :=
  Real.log (Real.exp (a + s * b) + Real.exp (a' + s * b'))

/-- Its derivative, the two-point average of `b, b'`. -/
def curvTheta_two' (a b a' b' s : ℝ) : ℝ :=
  (b * Real.exp (a + s * b) + b' * Real.exp (a' + s * b')) /
    (Real.exp (a + s * b) + Real.exp (a' + s * b'))

/-- Its second derivative, the two-point variance. -/
def curvTheta_two'' (a b a' b' s : ℝ) : ℝ :=
  (b - b') ^ 2 * (Real.exp (a + s * b) * Real.exp (a' + s * b')) /
    (Real.exp (a + s * b) + Real.exp (a' + s * b')) ^ 2

/-- The derivative of the two-point log-sum-exp. -/
theorem curvTheta_hasDerivAt_two (a b a' b' s : ℝ) :
    HasDerivAt (curvTheta_two a b a' b') (curvTheta_two' a b a' b' s) s := by
  have h1 : HasDerivAt (fun y ↦ Real.exp (a + y * b)) (Real.exp (a + s * b) * b) s :=
    ((hasDerivAt_mul_const b).const_add a).exp
  have h2 : HasDerivAt (fun y ↦ Real.exp (a' + y * b')) (Real.exp (a' + s * b') * b') s :=
    ((hasDerivAt_mul_const b').const_add a').exp
  have hpos : 0 < Real.exp (a + s * b) + Real.exp (a' + s * b') := by positivity
  have h3 := (h1.add h2).log hpos.ne'
  simp only [Pi.add_apply] at h3
  unfold curvTheta_two curvTheta_two'
  convert h3 using 1
  ring

/-- The derivative of the two-point average is the two-point variance. -/
theorem curvTheta_hasDerivAt_two' (a b a' b' s : ℝ) :
    HasDerivAt (curvTheta_two' a b a' b') (curvTheta_two'' a b a' b' s) s := by
  have h1 : HasDerivAt (fun y ↦ Real.exp (a + y * b)) (Real.exp (a + s * b) * b) s :=
    ((hasDerivAt_mul_const b).const_add a).exp
  have h2 : HasDerivAt (fun y ↦ Real.exp (a' + y * b')) (Real.exp (a' + s * b') * b') s :=
    ((hasDerivAt_mul_const b').const_add a').exp
  have hpos : 0 < Real.exp (a + s * b) + Real.exp (a' + s * b') := by positivity
  have h3 := ((h1.const_mul b).add (h2.const_mul b')).div (h1.add h2) hpos.ne'
  simp only [Pi.add_apply] at h3
  unfold curvTheta_two' curvTheta_two''
  convert h3 using 1
  field_simp
  ring

/-- The two-point variance is nonnegative. -/
theorem curvTheta_two''_nonneg (a b a' b' s : ℝ) : 0 ≤ curvTheta_two'' a b a' b' s := by
  unfold curvTheta_two''
  positivity

end

end Ising3D
