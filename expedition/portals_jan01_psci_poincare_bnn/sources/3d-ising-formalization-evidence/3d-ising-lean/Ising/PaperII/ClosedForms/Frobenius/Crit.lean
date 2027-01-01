import Ising.PaperII.ClosedForms.Frobenius.Single

/-!
# Stage NoGoC, part C-g: the restricted Frobenius criterion

Let `F₀ ∈ ℚ⟦t⟧` and `c₀ ∈ ℂ`. If `c₀ + F₀` is of Onsager type with integer symbols
(`noGoC_OnsagerInt`; the multipliers and the constant are arbitrary complex numbers), then

* `noGoC_criterion`: some `2^e` times the Frobenius defect `F₀(t²) - 2 F₀(t)` is `2`-integral and
  `2`-automatic modulo every power of two;
* `noGoC_criterion_integral`: if the defect is `2`-integral, it is itself `2`-automatic modulo
  every power of two;
* `noGoC_not_onsagerInt`: the no-go form of the criterion.

Proof. Each torus mean `TM log P_i` is a rational series `T_i` whose defect is automatic
(`noGoC_defect_single`). A `ℚ`-linear retraction `π : ℂ → ℚ` of the inclusion, applied
coefficientwise, turns `c₀ + F₀ = c + ∑ λ_i T_i` into `F₀ = a + ∑ π(λ_i) T_i` with `a ∈ ℚ`; a
power of two clears the denominators of the `π(λ_i)` and of `a`.

Auxiliary statements: `noGoC_exists_two_pow_mul_mem`, `noGoC_two_pow_mul_mem_of_le`,
`noGoC_exists_two_pow_mul_mem_finset` (clearing denominators by a power of two),
`noGoC_exists_retraction`, `noGoC_retraction_mul` (the retraction `π`),
`noGoC_coeff_defect_comb` (the defect of `a + ∑ μ_i T_i`) and `noGoC_criterion_rat` (the
criterion for rational combinations, without reference to torus means).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### Denominators -/

/-- Every rational number becomes `2`-integral after multiplication by a power of two. -/
theorem noGoC_exists_two_pow_mul_mem (q : ℚ) : ∃ e : ℕ, 2 ^ e * q ∈ noGoC_Z2 := by
  obtain ⟨v, w, hw, hr⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q.den) q.den_nz 2 (by norm_num)
  have hwodd : Odd w := by rwa [← Nat.not_even_iff_odd, even_iff_two_dvd]
  have hw0 : (w : ℚ) ≠ 0 := by
    have : w ≠ 0 := fun h ↦ by simp [h] at hwodd
    exact_mod_cast this
  have hden : (q.den : ℚ) = 2 ^ v * w := by exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) hr
  refine ⟨v, ?_⟩
  have e : (2 : ℚ) ^ v * q = (q.num : ℚ) / w := by
    conv_lhs => rw [← Rat.num_div_den q, hden]
    field_simp
  rw [e]
  exact noGoC_div_mem_Z2 _ hwodd

/-- If `2^e q` is `2`-integral, so is `2^f q` for every `f ≥ e`. -/
theorem noGoC_two_pow_mul_mem_of_le {q : ℚ} {e f : ℕ} (h : 2 ^ e * q ∈ noGoC_Z2)
    (hef : e ≤ f) : 2 ^ f * q ∈ noGoC_Z2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hef
  have h2 : (2 : ℚ) ^ d ∈ noGoC_Z2 := by exact_mod_cast noGoC_intCast_mem_Z2 (2 ^ d)
  have h3 := mul_mem h2 h
  have e1 : (2 : ℚ) ^ (e + d) * q = 2 ^ d * (2 ^ e * q) := by rw [pow_add]; ring
  rw [e1]
  exact h3

/-- One power of two clears the denominators of finitely many rational numbers. -/
theorem noGoC_exists_two_pow_mul_mem_finset {ι : Type*} (s : Finset ι) (μ : ι → ℚ) :
    ∃ e : ℕ, ∀ i ∈ s, 2 ^ e * μ i ∈ noGoC_Z2 := by
  choose f hf using fun i ↦ noGoC_exists_two_pow_mul_mem (μ i)
  exact ⟨∑ i ∈ s, f i, fun i hi ↦ noGoC_two_pow_mul_mem_of_le (hf i)
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)⟩

/-! ### The retraction and the coefficients -/

/-- A `ℚ`-linear retraction `π : ℂ → ℚ` of the inclusion `ℚ ⊆ ℂ`. -/
theorem noGoC_exists_retraction : ∃ π : ℂ →ₗ[ℚ] ℚ, ∀ q : ℚ, π (q : ℂ) = q := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  refine ⟨g, fun q ↦ ?_⟩
  have h := LinearMap.congr_fun hg q
  simpa using h

/-- A `ℚ`-linear map `π : ℂ → ℚ` is linear over rational multiples: `π(λ q) = π(λ) q`. -/
theorem noGoC_retraction_mul (π : ℂ →ₗ[ℚ] ℚ) (lam : ℂ) (q : ℚ) :
    π (lam * (q : ℂ)) = π lam * q := by
  rw [mul_comm lam, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

/-! ### The rational core -/

/-- The defect of a rational combination, up to the constant term: if
`F₀ = a + ∑ μ_i T_i` with `a = F₀(0) - ∑ μ_i T_i(0)`, then the defect of `F₀` is
`∑ μ_i defect(T_i) - a`. -/
theorem noGoC_coeff_defect_comb {k : ℕ} (F₀ : PowerSeries ℚ) (μ : Fin k → ℚ)
    (T : Fin k → PowerSeries ℚ)
    (hF : ∀ n, n ≠ 0 → PowerSeries.coeff n F₀ = ∑ i, μ i * PowerSeries.coeff n (T i))
    (n : ℕ) :
    PowerSeries.coeff n (noGoC_defect F₀) =
      ∑ i, μ i * PowerSeries.coeff n (noGoC_defect (T i)) +
        (if n = 0 then
          -(PowerSeries.coeff 0 F₀ - ∑ i, μ i * PowerSeries.coeff 0 (T i)) else 0) := by
  simp only [noGoC_coeff_defect]
  by_cases hn : n = 0
  · subst hn
    simp only [dvd_zero, ↓reduceIte, Nat.zero_div]
    have e1 : ∑ i, μ i * (PowerSeries.coeff 0 (T i) - 2 * PowerSeries.coeff 0 (T i)) =
        -∑ i, μ i * PowerSeries.coeff 0 (T i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [e1]
    ring
  · simp only [hn, ↓reduceIte, add_zero]
    by_cases h2 : 2 ∣ n
    · have hn2 : n / 2 ≠ 0 := by omega
      simp only [h2, ↓reduceIte]
      rw [hF n hn, hF (n / 2) hn2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp only [h2, ↓reduceIte]
      rw [hF n hn, Finset.mul_sum, zero_sub, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The criterion for rational combinations: if the nonconstant coefficients of `F₀` are those of
`∑ μ_i T_i`, with rational `μ_i`, and every defect of `T_i` is automatic modulo every power of
two, then some `2^e` times the defect of `F₀` is automatic modulo every power of two. -/
theorem noGoC_criterion_rat {k : ℕ} (F₀ : PowerSeries ℚ) (μ : Fin k → ℚ)
    (T : Fin k → PowerSeries ℚ)
    (hF : ∀ n, n ≠ 0 → PowerSeries.coeff n F₀ = ∑ i, μ i * PowerSeries.coeff n (T i))
    (hT : ∀ i, noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect (T i))) :
    ∃ e : ℕ, noGoC_AutoMod fun n ↦ 2 ^ e * PowerSeries.coeff n (noGoC_defect F₀) := by
  set a : ℚ := PowerSeries.coeff 0 F₀ - ∑ i, μ i * PowerSeries.coeff 0 (T i) with ha
  obtain ⟨e₁, he₁⟩ := noGoC_exists_two_pow_mul_mem_finset Finset.univ μ
  obtain ⟨e₂, he₂⟩ := noGoC_exists_two_pow_mul_mem a
  refine ⟨e₁ + e₂, ?_⟩
  have hμ : ∀ i, 2 ^ (e₁ + e₂) * μ i ∈ noGoC_Z2 := fun i ↦
    noGoC_two_pow_mul_mem_of_le (he₁ i (Finset.mem_univ i)) (Nat.le_add_right _ _)
  have haZ : 2 ^ (e₁ + e₂) * -a ∈ noGoC_Z2 := by
    have h1 := neg_mem (noGoC_two_pow_mul_mem_of_le he₂ (Nat.le_add_left e₂ e₁))
    rwa [← mul_neg] at h1
  have e : (fun n ↦ 2 ^ (e₁ + e₂) * PowerSeries.coeff n (noGoC_defect F₀)) = fun n ↦
      ∑ i, (2 ^ (e₁ + e₂) * μ i) * PowerSeries.coeff n (noGoC_defect (T i)) +
        (if n = 0 then 2 ^ (e₁ + e₂) * -a else 0) := by
    funext n
    rw [noGoC_coeff_defect_comb F₀ μ T hF n, ← ha, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
    · split_ifs
      · rfl
      · exact mul_zero _
  rw [e]
  exact noGoC_autoMod_add
    (noGoC_autoMod_sum Finset.univ
      (fun i n ↦ (2 ^ (e₁ + e₂) * μ i) * PowerSeries.coeff n (noGoC_defect (T i)))
      fun i _ ↦ noGoC_autoMod_smul _ (hμ i) (hT i))
    (noGoC_autoMod_single _ haZ)

/-! ### The criterion -/

/-- **The restricted Frobenius criterion.** If `c₀ + F₀`, `F₀` a rational series, is of Onsager
type with integer symbols (arbitrary complex multipliers), then some `2^e` times the Frobenius
defect of `F₀` is `2`-integral and `2`-automatic modulo every power of two. -/
theorem noGoC_criterion (F₀ : PowerSeries ℚ) (c₀ : ℂ)
    (h : noGoC_OnsagerInt (MvPowerSeries.C c₀ + noGoC_toFin F₀)) :
    ∃ e : ℕ, noGoC_AutoMod fun n ↦ 2 ^ e * PowerSeries.coeff n (noGoC_defect F₀) := by
  classical
  obtain ⟨m, k, c, lam, P, hP, hI, hF⟩ := h
  choose T hT using fun i ↦ noGoC_defect_single (P i) (hP i) (hI i)
  obtain ⟨π, hπ⟩ := noGoC_exists_retraction
  refine noGoC_criterion_rat F₀ (fun i ↦ π (lam i)) T (fun n hn ↦ ?_) fun i ↦ (hT i).2.2
  have hne : Finsupp.single (0 : Fin 1) n ≠ 0 := by
    rwa [Ne, Finsupp.single_eq_zero]
  have hc : ∀ (F : PowerSeries ℚ) (e : Fin 1 →₀ ℕ),
      MvPowerSeries.coeff e (noGoC_toFin F) = ((PowerSeries.coeff (e 0) F : ℚ) : ℂ) :=
    fun _ _ ↦ rfl
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) n)) hF
  rw [map_add, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C, map_sum,
    hc, Finsupp.single_eq_same] at h1
  simp only [hne, ↓reduceIte, zero_add] at h1
  have h2 := congrArg π h1
  rw [hπ, map_sum] at h2
  rw [h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [onsager_lg_coeff_smul, (hT i).1, hc, Finsupp.single_eq_same, smul_eq_mul,
    noGoC_retraction_mul]

/-- The criterion for a `2`-integral defect: the defect itself is automatic. -/
theorem noGoC_criterion_integral (F₀ : PowerSeries ℚ) (c₀ : ℂ)
    (h : noGoC_OnsagerInt (MvPowerSeries.C c₀ + noGoC_toFin F₀))
    (hint : ∀ n, PowerSeries.coeff n (noGoC_defect F₀) ∈ noGoC_Z2) :
    noGoC_AutoMod fun n ↦ PowerSeries.coeff n (noGoC_defect F₀) := by
  obtain ⟨e, he⟩ := noGoC_criterion F₀ c₀ h
  exact noGoC_autoMod_of_two_pow_mul e hint he

/-- The no-go form: a `2`-integral defect that is not automatic modulo some `2^k` excludes every
Onsager-type formula with integer symbols. -/
theorem noGoC_not_onsagerInt (F₀ : PowerSeries ℚ) (c₀ : ℂ)
    (hint : ∀ n, PowerSeries.coeff n (noGoC_defect F₀) ∈ noGoC_Z2) (k : ℕ)
    (hk : ¬ cubAL_IsAuto
      (cubAL_ofSeq fun n ↦ noGoC_res k (PowerSeries.coeff n (noGoC_defect F₀)))) :
    ¬ noGoC_OnsagerInt (MvPowerSeries.C c₀ + noGoC_toFin F₀) := by
  intro h
  exact hk ((noGoC_criterion_integral F₀ c₀ h hint).2 k)

end Ising3D
