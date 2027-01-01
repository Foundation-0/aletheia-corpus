import Ising.Shared.Anisotropic.Rays.Definitions
import Ising.Shared.Consequences.Arithmetic.Arithmetic

/-!
# Coefficients of the ray series and of its exponential
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- A finitely supported function on `Fin 3` is the sum of its three monomial parts. -/
theorem finsupp_fin_three_eq_sum_single (m : Fin 3 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) := by
  ext i
  fin_cases i <;> simp

/-- Pushing an exponent forward along `![0, 1, 1] : Fin 3 → Fin 2`. -/
theorem mapDomain_equalTransverse_index (m : Fin 3 →₀ ℕ) :
    Finsupp.mapDomain (![0, 1, 1] : Fin 3 → Fin 2) m =
      Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1 + m 2) := by
  conv_lhs => rw [finsupp_fin_three_eq_sum_single m]
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, add_assoc]
  exact congrArg _ (Finsupp.single_add _ _ _).symm

/-- The coefficients of the equal-transverse germ `F(q, u) = f(q, u, u)`. -/
theorem coeff_equalTransverse (a b : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b) equalTransverse =
      ∑ k ∈ Finset.range (b + 1), MvPowerSeries.coeff
        (Finsupp.single 0 a + Finsupp.single 1 k + Finsupp.single 2 (b - k)) htFreeEnergy := by
  classical
  rw [equalTransverse, MvPowerSeries.coeff_rename]
  have hinj : Set.InjOn (fun k : ℕ ↦ Finsupp.single (0 : Fin 3) a + Finsupp.single 1 k +
      Finsupp.single 2 (b - k)) ↑(Finset.range (b + 1)) := by
    intro k _ l _ h
    simpa using congrArg (fun m : Fin 3 →₀ ℕ ↦ m 1) h
  rw [← Finset.sum_image (f := fun m ↦ MvPowerSeries.coeff m htFreeEnergy) hinj]
  congr 1
  ext m
  simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_image,
    Finset.mem_range, mapDomain_equalTransverse_index]
  constructor
  · intro h
    have h0 := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 0) h
    have h1 := congrArg (fun x : Fin 2 →₀ ℕ ↦ x 1) h
    simp at h0 h1
    refine ⟨m 1, by omega, ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨k, hk, rfl⟩
    ext i
    fin_cases i <;> simp
    omega

/-- The equal-transverse germ has zero constant term. -/
theorem constantCoeff_equalTransverse : MvPowerSeries.constantCoeff equalTransverse = 0 :=
  (MvPowerSeries.constantCoeff_rename _ _).trans constantCoeff_htFreeEnergy

/-- The ray substitution `(q, u) ↦ (q, c q)` is admissible. -/
theorem hasSubst_ray (c : ℂ) :
    MvPowerSeries.HasSubst
      (![PowerSeries.X, PowerSeries.C c * PowerSeries.X] : Fin 2 → ℂ⟦X⟧) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i
  · exact PowerSeries.constantCoeff_X
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul]
    rw [show MvPowerSeries.constantCoeff (PowerSeries.X : ℂ⟦X⟧) = 0 from
      PowerSeries.constantCoeff_X, mul_zero]

/-- Coefficients of a two-variable series restricted to the ray `(q, c q)`. -/
theorem coeff_subst_ray (c : ℂ) (f : MvPowerSeries (Fin 2) ℚ) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst
      (![PowerSeries.X, PowerSeries.C c * PowerSeries.X] : Fin 2 → ℂ⟦X⟧) f) =
      ∑ b ∈ Finset.range (n + 1),
        ((MvPowerSeries.coeff (Finsupp.single 0 (n - b) + Finsupp.single 1 b) f : ℚ) : ℂ) *
          c ^ b := by
  classical
  have hprod : ∀ d : Fin 2 →₀ ℕ, (d.prod fun s e ↦
      (![PowerSeries.X, PowerSeries.C c * PowerSeries.X] : Fin 2 → ℂ⟦X⟧) s ^ e) =
      PowerSeries.C (c ^ d 1) * PowerSeries.X ^ (d 0 + d 1) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, map_pow, pow_add]
    ring
  have hterm : ∀ d : Fin 2 →₀ ℕ, MvPowerSeries.coeff d f •
      MvPowerSeries.coeff (Finsupp.single () n) (d.prod fun s e ↦
        (![PowerSeries.X, PowerSeries.C c * PowerSeries.X] : Fin 2 → ℂ⟦X⟧) s ^ e) =
      if d 0 + d 1 = n then ((MvPowerSeries.coeff d f : ℚ) : ℂ) * c ^ d 1 else 0 := by
    intro d
    rw [hprod d]
    change _ • PowerSeries.coeff n _ = _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs with h1 h2 h2
    · simp [Rat.smul_def]
    · omega
    · omega
    · simp
  change MvPowerSeries.coeff (Finsupp.single () n) _ = _
  rw [MvPowerSeries.coeff_subst (hasSubst_ray c), finsum_congr hterm]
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

/-- The ray series has zero constant term. -/
theorem constantCoeff_raySeries (c : ℂ) : PowerSeries.constantCoeff (raySeries c) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, raySeries, coeff_subst_ray,
    Finset.sum_range_one, Nat.sub_zero, Finsupp.single_zero, Finsupp.single_zero, add_zero,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_equalTransverse,
    Rat.cast_zero, zero_mul]

/-- The coefficients of the ray series `F(q, c q)`. -/
theorem coeff_raySeries (c : ℂ) (n : ℕ) :
    PowerSeries.coeff n (raySeries c) = ∑ b ∈ Finset.range (n + 1),
      ((MvPowerSeries.coeff (Finsupp.single 0 (n - b) + Finsupp.single 1 b) equalTransverse :
        ℚ) : ℂ) * c ^ b :=
  coeff_subst_ray c equalTransverse n

/-- The exponential of the ray series is the ray restriction of `exp F`. -/
theorem exp_subst_raySeries (c : ℂ) :
    (PowerSeries.exp ℂ).subst (raySeries c) = MvPowerSeries.subst
      (![PowerSeries.X, PowerSeries.C c * PowerSeries.X] : Fin 2 → ℂ⟦X⟧)
        (formalExp equalTransverse) := by
  have hr : PowerSeries.HasSubst (raySeries c) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_raySeries c)
  have he : PowerSeries.HasSubst equalTransverse :=
    PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_equalTransverse
  rw [formalExp, PowerSeries.subst_def equalTransverse,
    MvPowerSeries.subst_comp_subst_apply (a := fun _ : Unit ↦ equalTransverse)
      (PowerSeries.hasSubst_iff.mp he) (hasSubst_ray c),
    ← PowerSeries.map_exp (algebraMap ℚ ℂ), PowerSeries.map_algebraMap_eq_subst_X,
    PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X' hr, PowerSeries.subst_X hr]
  rfl

/-- The exponential of the ray series has coefficients that are integer polynomials in `c`. -/
theorem exists_int_coeff_exp_raySeries : ∃ E : ℕ → ℕ → ℤ, ∀ (c : ℂ) (n : ℕ),
    PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (raySeries c)) =
      ∑ b ∈ Finset.range (n + 1), (E (n - b) b : ℂ) * c ^ b := by
  obtain ⟨G, -, hG⟩ := formalExp_htFreeEnergy_integral
  refine ⟨fun a b ↦ MvPowerSeries.coeff (Finsupp.single 0 a + Finsupp.single 1 b)
    (MvPowerSeries.rename (![0, 1, 1] : Fin 3 → Fin 2) G), fun c n ↦ ?_⟩
  have hexp : formalExp equalTransverse = MvPowerSeries.map (Int.castRingHom ℚ)
      (MvPowerSeries.rename (![0, 1, 1] : Fin 3 → Fin 2) G) := by
    rw [← MvPowerSeries.rename_map, hG, formalExp, formalExp, equalTransverse,
      rename_subst_powerSeries _
        (PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_htFreeEnergy)]
  rw [exp_subst_raySeries, coeff_subst_ray, hexp]
  apply Finset.sum_congr rfl
  intro b _
  rw [MvPowerSeries.coeff_map, Int.coe_castRingHom, Rat.cast_intCast]

end Ising3D
