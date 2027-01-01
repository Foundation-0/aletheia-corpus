import Ising.Shared.Anisotropic.Rays.SeriesCoeff
import Ising.Shared.Anisotropic.Reduction.Reduce

/-!
# The generic ray series `F(q, c q) ∈ ℚ[c]⟦q⟧`

The ray substitution `q ↦ q`, `u ↦ c q` with an indeterminate `c`:

* `rayGenericHom : ℚ⟦q, u⟧ →+* ℚ[c]⟦q⟧`, an injective ring homomorphism with
  `[q^n] rayGenericHom H = Σ_{b ≤ n} H_{n-b,b} c^b` (`coeff_rayGenericHom`);
* it intertwines the Euler operator `Θ = q ∂_q + u ∂_u` (`ray_euler`) with `θ = q d/dq`
  (`rayGenericHom_iterEuler`);
* `rayGeneric = rayGenericHom F` specialises to the ray series: `raySeries c` is the image of
  `rayGeneric` under `c ↦ c` (`raySeries_eq_map_rayGeneric`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

variable {S : Type*} [CommRing S]

/-- The ray substitution `(q, u) ↦ (q, c q)` is admissible over every commutative ring. -/
theorem ray_hasSubst (c : S) :
    MvPowerSeries.HasSubst
      (![PowerSeries.X, PowerSeries.C c * PowerSeries.X] : Fin 2 → S⟦X⟧) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i
  · exact PowerSeries.constantCoeff_X
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul]
    rw [show MvPowerSeries.constantCoeff (PowerSeries.X : S⟦X⟧) = 0 from
      PowerSeries.constantCoeff_X, mul_zero]

/-- Coefficients of a two-variable series restricted to the ray `(q, c q)`, for `c` in an
arbitrary `ℚ`-algebra. -/
theorem ray_coeff_subst [Algebra ℚ S] (c : S) (f : MvPowerSeries (Fin 2) ℚ) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst
      (![PowerSeries.X, PowerSeries.C c * PowerSeries.X] : Fin 2 → S⟦X⟧) f) =
      ∑ b ∈ Finset.range (n + 1),
        algebraMap ℚ S (MvPowerSeries.coeff (Finsupp.single 0 (n - b) + Finsupp.single 1 b) f) *
          c ^ b := by
  classical
  have hprod : ∀ d : Fin 2 →₀ ℕ, (d.prod fun s e ↦
      (![PowerSeries.X, PowerSeries.C c * PowerSeries.X] : Fin 2 → S⟦X⟧) s ^ e) =
      PowerSeries.C (c ^ d 1) * PowerSeries.X ^ (d 0 + d 1) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, map_pow, pow_add]
    ring
  have hterm : ∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d f •
      MvPowerSeries.coeff (Finsupp.single () n) (d.prod fun s e ↦
        (![PowerSeries.X, PowerSeries.C c * PowerSeries.X] : Fin 2 → S⟦X⟧) s ^ e) =
      if d 0 + d 1 = n then algebraMap ℚ S (MvPowerSeries.coeff d f) * c ^ d 1 else 0 := by
    intro d
    rw [hprod d]
    change _ • PowerSeries.coeff n _ = _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with h1 h2 h2
    · rw [mul_one, Algebra.smul_def]
    · omega
    · omega
    · simp
  change MvPowerSeries.coeff (Finsupp.single () n) _ = _
  rw [MvPowerSeries.coeff_subst (ray_hasSubst c), finsum_congr hterm]
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range (n + 1)).image
    (fun b ↦ Finsupp.single (0 : Fin 2) (n - b) + Finsupp.single 1 b))]
  · rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.mem_range] at hb
      have h0 : (Finsupp.single 0 (n - b) + Finsupp.single 1 b : Fin 2 →₀ ℕ) 0 = n - b := by
        simp
      have h1 : (Finsupp.single 0 (n - b) + Finsupp.single 1 b : Fin 2 →₀ ℕ) 1 = b := by simp
      rw [h0, h1, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hb)]
      simp only [↓reduceIte]
    · intro k _ l _ h
      simpa using congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) h
  · intro d hd
    rw [Function.mem_support] at hd
    have h : d 0 + d 1 = n := by
      by_contra h
      exact hd (by simp [h])
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨d 1, by omega, ?_⟩
    ext i
    fin_cases i <;> simp
    omega

/-- The generic ray substitution `ℚ⟦q, u⟧ → ℚ[c]⟦q⟧`, `q ↦ q`, `u ↦ c q`. -/
def rayGenericHom : MvPowerSeries (Fin 2) ℚ →+* (ℚ[X])⟦X⟧ :=
  (MvPowerSeries.substAlgHom (ray_hasSubst (Polynomial.X : ℚ[X]))).toRingHom

/-- `rayGenericHom` is the substitution. -/
theorem rayGenericHom_apply (H : MvPowerSeries (Fin 2) ℚ) :
    rayGenericHom H = MvPowerSeries.subst
      (![PowerSeries.X, PowerSeries.C Polynomial.X * PowerSeries.X] : Fin 2 → (ℚ[X])⟦X⟧) H := by
  rw [rayGenericHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]

/-- The coefficients of the generic ray restriction: `Σ_{b ≤ n} H_{n-b,b} c^b`. -/
theorem coeff_rayGenericHom (H : MvPowerSeries (Fin 2) ℚ) (n : ℕ) :
    PowerSeries.coeff n (rayGenericHom H) = ∑ b ∈ Finset.range (n + 1),
      Polynomial.C (MvPowerSeries.coeff (Finsupp.single 0 (n - b) + Finsupp.single 1 b) H) *
        Polynomial.X ^ b := by
  rw [rayGenericHom_apply, ray_coeff_subst]
  rfl

/-- The coefficient of `c^b q^n` in the generic ray restriction is `H_{n-b,b}`. -/
theorem coeff_coeff_rayGenericHom (H : MvPowerSeries (Fin 2) ℚ) (n b : ℕ) :
    (PowerSeries.coeff n (rayGenericHom H)).coeff b =
      if b ≤ n then MvPowerSeries.coeff (Finsupp.single 0 (n - b) + Finsupp.single 1 b) H
      else 0 := by
  rw [coeff_rayGenericHom, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- The generic ray substitution is injective. -/
theorem rayGenericHom_injective : Function.Injective rayGenericHom := by
  intro G H h
  ext m
  have h1 := congrArg (fun T ↦ (PowerSeries.coeff (m 0 + m 1) T).coeff (m 1)) h
  simp only [coeff_coeff_rayGenericHom, Nat.le_add_left, ite_true, Nat.add_sub_cancel] at h1
  have hm : (Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) : Fin 2 →₀ ℕ) = m := by
    ext i
    fin_cases i <;> simp
  rwa [hm] at h1

/-- The generic ray substitution sends `q` to `q`. -/
theorem rayGenericHom_X_zero :
    rayGenericHom (MvPowerSeries.X 0) = (PowerSeries.X : (ℚ[X])⟦X⟧) := by
  rw [rayGenericHom_apply, MvPowerSeries.subst_X (ray_hasSubst _)]
  rfl

/-- The generic ray substitution sends `u` to `c q`. -/
theorem rayGenericHom_X_one :
    rayGenericHom (MvPowerSeries.X 1) =
      (PowerSeries.C Polynomial.X * PowerSeries.X : (ℚ[X])⟦X⟧) := by
  rw [rayGenericHom_apply, MvPowerSeries.subst_X (ray_hasSubst _)]
  rfl

variable {A : Type*} [CommRing A]

/-- `x_i ∂_i` multiplies the coefficient of the monomial `x^m` by `m_i`. -/
theorem ray_coeff_X_mul_pderiv (i : Fin 2) (m : Fin 2 →₀ ℕ) (H : MvPowerSeries (Fin 2) A) :
    MvPowerSeries.coeff m (MvPowerSeries.X i * MvPowerSeries.pderiv i H) =
      (m i : A) * MvPowerSeries.coeff m H := by
  classical
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  by_cases hm : m i = 0
  · have hle : ¬ (Finsupp.single i 1 ≤ m) := by
      intro h
      have := h i
      simp [hm] at this
    simp [hle, hm]
  · have hle : Finsupp.single i 1 ≤ m := by
      intro j
      by_cases hj : j = i
      · subst hj
        simpa using Nat.one_le_iff_ne_zero.mpr hm
      · simp [Ne.symm hj]
    obtain ⟨m', rfl⟩ : ∃ m' : Fin 2 →₀ ℕ, m = m' + Finsupp.single i 1 :=
      ⟨m - Finsupp.single i 1, (tsub_add_cancel_of_le hle).symm⟩
    simp only [hle, ite_true, one_mul, MvPowerSeries.coeff_pderiv, add_tsub_cancel_right]
    simp [mul_comm]

/-- The Euler operator `Θ = q ∂_q + u ∂_u` on two-variable series. -/
def ray_euler (H : MvPowerSeries (Fin 2) A) : MvPowerSeries (Fin 2) A :=
  MvPowerSeries.X 0 * MvPowerSeries.pderiv 0 H + MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 H

/-- The Euler operator multiplies the coefficient of `q^a u^b` by `a + b`. -/
theorem ray_coeff_euler (m : Fin 2 →₀ ℕ) (H : MvPowerSeries (Fin 2) A) :
    MvPowerSeries.coeff m (ray_euler H) = ((m 0 + m 1 : ℕ) : A) * MvPowerSeries.coeff m H := by
  rw [ray_euler, map_add, ray_coeff_X_mul_pderiv, ray_coeff_X_mul_pderiv]
  push_cast
  ring

/-- The generic ray substitution intertwines the Euler operator with `θ = q d/dq`. -/
theorem rayGenericHom_euler (H : MvPowerSeries (Fin 2) ℚ) :
    rayGenericHom (ray_euler H) =
      PowerSeries.X * PowerSeries.derivative (rayGenericHom H) := by
  ext n : 1
  rw [spread_coeff_X_mul_derivative, coeff_rayGenericHom, coeff_rayGenericHom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb' : b ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  rw [ray_coeff_euler]
  have h0 : (Finsupp.single 0 (n - b) + Finsupp.single 1 b : Fin 2 →₀ ℕ) 0 = n - b := by simp
  have h1 : (Finsupp.single 0 (n - b) + Finsupp.single 1 b : Fin 2 →₀ ℕ) 1 = b := by simp
  rw [h0, h1, Nat.sub_add_cancel hb', map_mul, mul_assoc]
  congr 1

/-- The generic ray substitution intertwines the iterated Euler operators. -/
theorem rayGenericHom_iterEuler (k : ℕ) (H : MvPowerSeries (Fin 2) ℚ) :
    rayGenericHom (ray_euler^[k] H) = spread_iterTheta k (rayGenericHom H) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', rayGenericHom_euler, ih, spread_iterTheta_succ]

/-- The generic ray series `F(q, c q) ∈ ℚ[c]⟦q⟧`. -/
def rayGeneric : (ℚ[X])⟦X⟧ :=
  rayGenericHom equalTransverse

/-- The ray series at `c ∈ ℂ` is the specialisation of the generic ray series. -/
theorem raySeries_eq_map_rayGeneric (c : ℂ) :
    raySeries c = PowerSeries.map (Polynomial.aeval (R := ℚ) c).toRingHom rayGeneric := by
  ext n
  rw [coeff_raySeries, PowerSeries.coeff_map, rayGeneric, coeff_rayGenericHom, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp

end

end Ising3D
