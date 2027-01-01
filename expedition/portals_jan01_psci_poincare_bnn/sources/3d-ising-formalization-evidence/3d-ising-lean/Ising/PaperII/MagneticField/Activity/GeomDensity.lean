import Ising.PaperII.MagneticField.Activity.GeomDroplet
import Ising.Shared.MagneticField.Isotropic.AnSum
import Ising.Shared.MagneticField.Isotropic.Observables
import Ising.Shared.HighField.LatticeGas.MayerIntegrality

/-!
# Stage ExAO: the low-temperature density `ρ`, its coefficients `c_{m,n}` and the support law

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 803-805
(the down-spin density `ρ(y, ζ)`, stabilised coefficients of `(ζ/N) ∂_ζ log Q_L^mag(y, ζ)`) and
tex 4116 (`c_{m,n} = [w^m ζ^n] ρ(w², ζ)`, `y = w²`, `w = e^{-2K}`, `ζ = e^{-2h}`).

Convention E7 of the stage plan: `ρ` is defined from the formal reduced pressure
`isoFld_freeEnergy` of the library, a series in the variables `0 = μ = e^{-2h} = ζ` and
`1 = w = e^{-4K} = y` (the library's `w` is the paper's `y`), as the Euler derivative
`ρ = ζ ∂_ζ f` (`isoFld_eulerMu`), with the two variables written in the paper's order:

* `exAO_rho : MvPowerSeries (Fin 2) ℤ`, variable `0 = y`, variable `1 = ζ`, with
  `[y^r ζ^n] ρ = n [μ^n w^r] f` (`exAO_coeff_rho_mono`); the coefficients are integers
  (`exAO_coeff_int`, from the integrality `quickLc_mayerCoeff_int_neg` of `n b_n(K)` in
  `e^{-4K}` and the identification `isoFld_mayerCoeff_eq` of the library);
* `exAO_c m n : ℤ`, the coefficient of `w^m ζ^n` in `ρ(w², ζ)`: the coefficient of
  `y^{m/2} ζ^n` in `ρ` for even `m`, and `0` for odd `m`.

Support law, first clause of (field:exposed), tex 4122-4125 (inventory J131a):
`c_{m,n} = 0` if `m < 6 n^{2/3}` (`exAO_support`, `exAO_support_real`), from the coefficient
law `isoFld_coeff_law` of the library; also `c_{m,0} = 0` and `c_{m,n} = 0` for `m > 6n`.
-/

set_option autoImplicit false

open scoped Polynomial

namespace Ising3D

/-! ### Integrality -/

/-- **Integrality of the density coefficients.** `n [μ^n w^m] f` is an integer for all `n, m`:
`n b_n(K)` is an integer polynomial in `e^{-4K}` (`quickLc_mayerCoeff_int_neg`), and
`b_n(K) = B̃_n(e^{-4K})` with `B̃_n(w) = Σ_m [μ^n w^m] f · w^m` (`isoFld_mayerCoeff_eq`); two
polynomials that agree at every `e^{-4K}` are equal. -/
theorem exAO_coeff_int (n m : ℕ) :
    ∃ z : ℤ, (n : ℚ) * MvPowerSeries.coeff (lowT_mono n m) isoFld_freeEnergy = z := by
  obtain ⟨Q, -, hQ⟩ := quickLc_mayerCoeff_int_neg n
  set p : ℝ[X] := Q.map (Int.castRingHom ℝ) -
    Polynomial.C (n : ℝ) * (isoFld_fieldCoeff n).map (algebraMap ℚ ℝ) with hp
  have hroot : ∀ x : ℝ, 0 < x → p.IsRoot x := by
    intro x hx
    have h := hQ (-Real.log x / 4)
    rw [isoFld_mayerCoeff_eq, show -4 * (-Real.log x / 4) = Real.log x by ring,
      Real.exp_log hx, ← Polynomial.eval_map_algebraMap] at h
    rw [Polynomial.IsRoot, hp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, ← h,
      sub_self]
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    ((Set.Ioi_infinite (0 : ℝ)).mono fun x hx ↦ hroot x hx)
  have hc : p.coeff m = 0 := by rw [hp0, Polynomial.coeff_zero]
  rw [hp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    Polynomial.coeff_map, isoFldS_fieldCoeff_coeff, eq_intCast, eq_ratCast] at hc
  refine ⟨Q.coeff m, ?_⟩
  have h2 : (((n : ℚ) * MvPowerSeries.coeff (lowT_mono n m) isoFld_freeEnergy : ℚ) : ℝ) =
      ((Q.coeff m : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

/-! ### The density and its coefficients -/

/-- The low-temperature down-spin density `ρ(y, ζ)` of the paper (tex 803-805), as a formal
series with integer coefficients in the variables `0 = y = e^{-4K}` and `1 = ζ = e^{-2h}`:
`[y^r ζ^n] ρ = n [μ^n w^r] f`, where `f = isoFld_freeEnergy` is the formal reduced pressure of
the library (variables `μ = ζ`, `w = y`); that is, `ρ = ζ ∂_ζ f`. The floor is exact
(`exAO_coeff_rho`). -/
noncomputable def exAO_rho : MvPowerSeries (Fin 2) ℤ := fun e ↦
  ⌊(e 1 : ℚ) * MvPowerSeries.coeff (lowT_mono (e 1) (e 0)) isoFld_freeEnergy⌋

/-- The density coefficient `c_{m,n} = [w^m ζ^n] ρ(w², ζ)` of the paper (tex 4116), `y = w²`:
the coefficient of `y^{m/2} ζ^n` in `ρ` when `m` is even, and `0` when `m` is odd. -/
noncomputable def exAO_c (m n : ℕ) : ℤ :=
  if Even m then MvPowerSeries.coeff (lowT_mono (m / 2) n) exAO_rho else 0

/-- The coefficients of `ρ`, as rational numbers: `[y^{e_0} ζ^{e_1}] ρ = e_1 [μ^{e_1} w^{e_0}] f`
(the floor in the definition is exact). -/
theorem exAO_coeff_rho (e : Fin 2 →₀ ℕ) :
    ((MvPowerSeries.coeff e exAO_rho : ℤ) : ℚ) =
      (e 1 : ℚ) * MvPowerSeries.coeff (lowT_mono (e 1) (e 0)) isoFld_freeEnergy := by
  obtain ⟨z, hz⟩ := exAO_coeff_int (e 1) (e 0)
  change ((⌊(e 1 : ℚ) * MvPowerSeries.coeff (lowT_mono (e 1) (e 0)) isoFld_freeEnergy⌋ : ℤ) : ℚ)
    = _
  rw [hz, Int.floor_intCast]

/-- Bridge to the library: `[y^r ζ^n] ρ = n [μ^n w^r] f`. -/
theorem exAO_coeff_rho_mono (r n : ℕ) :
    ((MvPowerSeries.coeff (lowT_mono r n) exAO_rho : ℤ) : ℚ) =
      (n : ℚ) * MvPowerSeries.coeff (lowT_mono n r) isoFld_freeEnergy := by
  rw [exAO_coeff_rho, lowTM_mono_zero, lowTM_mono_one]

/-- Bridge to the library: `ρ = ζ ∂_ζ f`, the Euler derivative `isoFld_eulerMu` of the formal
reduced pressure in the field variable (with the two variables exchanged). -/
theorem exAO_coeff_rho_eulerMu (r n : ℕ) :
    ((MvPowerSeries.coeff (lowT_mono r n) exAO_rho : ℤ) : ℚ) =
      MvPowerSeries.coeff (lowT_mono n r) (isoFld_eulerMu isoFld_freeEnergy) := by
  rw [exAO_coeff_rho_mono, isoFld_coeff_eulerMu, lowTM_mono_zero]

/-- Bridge to the library: `[ζ^n] ρ = n B̃_n(y)`, where `B̃_n = isoFld_fieldCoeff n` is the
coefficient of `μ^n` of the formal reduced pressure (so that `B̃_n(e^{-4K})` is the Mayer
coefficient `b_n(K)` of the high-field expansion, `isoFld_mayerCoeff_eq`). -/
theorem exAO_coeff_rho_fieldCoeff (r n : ℕ) :
    ((MvPowerSeries.coeff (lowT_mono r n) exAO_rho : ℤ) : ℚ) =
      (n : ℚ) * (isoFld_fieldCoeff n).coeff r := by
  rw [exAO_coeff_rho_mono, isoFldS_fieldCoeff_coeff]

/-- `c_{2r,n} = [y^r ζ^n] ρ`. -/
theorem exAO_c_two_mul (r n : ℕ) :
    exAO_c (2 * r) n = MvPowerSeries.coeff (lowT_mono r n) exAO_rho := by
  simp only [exAO_c, even_two_mul, ↓reduceIte]
  rw [Nat.mul_div_cancel_left r (by norm_num)]

/-- `c_{m,n} = 0` for odd `m`: `ρ(w², ζ)` has only even powers of `w`. -/
theorem exAO_c_odd (m n : ℕ) (hm : ¬Even m) : exAO_c m n = 0 := by
  simp only [exAO_c, hm, ↓reduceIte]

/-- Bridge to the library (plan, section 3): `c_{2r,n} = n [μ^n w^r] f`. -/
theorem exAO_c_two_mul_cast (r n : ℕ) :
    ((exAO_c (2 * r) n : ℤ) : ℚ) =
      (n : ℚ) * MvPowerSeries.coeff (lowT_mono n r) isoFld_freeEnergy := by
  rw [exAO_c_two_mul, exAO_coeff_rho_mono]

/-! ### The support law -/

/-- A coefficient `[y^r ζ^n] ρ` vanishes unless `n ≥ 1` and `27 n² ≤ r³ ≤ 27 n³`. -/
theorem exAO_coeff_rho_eq_zero (r n : ℕ) (h : n = 0 ∨ r ^ 3 < 27 * n ^ 2 ∨ 3 * n < r) :
    MvPowerSeries.coeff (lowT_mono r n) exAO_rho = 0 := by
  have hq : ((MvPowerSeries.coeff (lowT_mono r n) exAO_rho : ℤ) : ℚ) = 0 := by
    rw [exAO_coeff_rho_mono]
    rcases h with rfl | h | h
    · rw [Nat.cast_zero, zero_mul]
    · have h0 : MvPowerSeries.coeff (lowT_mono n r) isoFld_freeEnergy = 0 := by
        by_contra hne
        exact absurd (isoFld_coeff_law.1 n r hne).2 (not_le.2 h)
      rw [h0, mul_zero]
    · rw [isoFld_coeff_eq_zero_of_lt n r h, mul_zero]
  exact_mod_cast hq

/-- **The support law** (field:exposed, first clause; paper tex 4122-4125, inventory J131a), in
integer form: `c_{m,n} = 0` if `m³ < 216 n²`, that is if `m < 6 n^{2/3}`. -/
theorem exAO_support (m n : ℕ) (h : m ^ 3 < 216 * n ^ 2) : exAO_c m n = 0 := by
  by_cases hm : Even m
  · obtain ⟨r, rfl⟩ := hm
    rw [← two_mul, exAO_c_two_mul]
    refine exAO_coeff_rho_eq_zero r n (Or.inr (Or.inl ?_))
    have h8 : (r + r) ^ 3 = 8 * r ^ 3 := by ring
    omega
  · exact exAO_c_odd m n hm

/-- **The support law in the paper's form** (field:exposed, first clause; tex 4122-4125,
inventory J131a): `c_{m,n} = 0` if `m < 6 n^{2/3}`. -/
theorem exAO_support_real (m n : ℕ) (h : (m : ℝ) < 6 * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    exAO_c m n = 0 :=
  exAO_support m n ((exAO_lt_six_rpow_iff m n).1 h)

/-- `c_{m,0} = 0`: the density has no term of field degree `0`. -/
theorem exAO_c_zero_right (m : ℕ) : exAO_c m 0 = 0 := by
  by_cases hm : Even m
  · obtain ⟨r, rfl⟩ := hm
    rw [← two_mul, exAO_c_two_mul]
    exact exAO_coeff_rho_eq_zero r 0 (Or.inl rfl)
  · exact exAO_c_odd m 0 hm

/-- `c_{m,n} = 0` if `m > 6n`: a set of `n` sites has at most `6n` cut edges (paper, tex 805:
"`[ζ^n] ρ` has `y`-degree at most `3n`"). -/
theorem exAO_c_eq_zero_of_lt (m n : ℕ) (h : 6 * n < m) : exAO_c m n = 0 := by
  by_cases hm : Even m
  · obtain ⟨r, rfl⟩ := hm
    rw [← two_mul, exAO_c_two_mul]
    exact exAO_coeff_rho_eq_zero r n (Or.inr (Or.inr (by omega)))
  · exact exAO_c_odd m n hm

end Ising3D
