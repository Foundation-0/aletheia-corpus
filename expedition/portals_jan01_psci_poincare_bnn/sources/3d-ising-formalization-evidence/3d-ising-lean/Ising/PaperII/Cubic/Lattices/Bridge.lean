import Ising.PaperII.Cubic.Lattices.Box
import Ising.PaperII.Cubic.Lattices.Order
import Ising.Shared.Lattice.Coefficients.MixedDifference
import Ising.Shared.Lattice.Series.EvenEnergyCoeff
import Ising.Shared.Arithmetic.Integrality.EulerIntegral

/-!
# Bridges to the library and the claims of Definition 2.4; integrality (stage AB)

`manuscript/cubic_ising_ams.tex`, Definition 2.4 (tex 255-281) and Lemma 8.1
(`bulk:integrality`, tex 1709-1735).

* Parity: `[t^α] Φ_d = 0` if some `α_i` is odd (`cubAB_coeff_Phi_eq_zero_of_odd`), and
  `Φ_d(0) = 0`.
* `cubAB_Phi3_eq_expand`: `Φ₃(t) = f(t₁², t₂², t₃²)`, i.e. `Φ₃ = expand 2 htFreeEnergy`, where the
  library's `htFreeEnergy` is defined as a limit over boxes; proof: box placement gives the limit
  of `[t^α] htLog (box L) / (L₀ L₁ L₂)` over all boxes, and parity handles odd exponents.
* `cubAB_F3_eq`: `F₃(z) = p(z²)`, i.e. `F₃ = expand 2 isotropicSeries`.
* `h_{2n} = 0`, `h_{2n+1} = 2 (n + 1) [t^{n+1}] p`, `E_0 = 0`, `E_{n+1} = h_n`,
  `F₃ = Σ_n h_n z^{n+1} / (n + 1)`.
* Integrality: `h_n, E_n ∈ ℤ` (from the library's `n a_n ∈ 2ℤ`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-! ### Parity and constant term -/

/-- **Parity** (Definition 2.4, tex 278-280): `Φ_d` is even in each variable; the coefficient of
`t^α` vanishes as soon as some `α_i` is odd. -/
theorem cubAB_coeff_Phi_eq_zero_of_odd {d : ℕ} (α : Fin d →₀ ℕ) {i : Fin d} (h : Odd (α i)) :
    MvPowerSeries.coeff α (cubAB_Phi d) = 0 := by
  rw [cubAB_coeff_Phi]
  refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  by_contra hl
  have he := cubAB_even_alpha (cubAB_conn_even_of_lam_ne_zero hl).2.2 i
  rw [cubAB_alpha_of_mem_normReps hρ] at he
  exact Nat.not_even_iff_odd.2 h he

/-- `Φ_d` has constant term `0`: every class consists of nonempty multiplicities. -/
theorem cubAB_constantCoeff_Phi (d : ℕ) : MvPowerSeries.constantCoeff (cubAB_Phi d) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, cubAB_coeff_Phi]
  refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  obtain ⟨-, hdeg, -, -⟩ := cubAB_mem_normReps.1 hρ
  rw [map_zero] at hdeg
  rw [(Finsupp.degree_eq_zero_iff ρ).1 hdeg, cubAB_lam_zero]

/-! ### `Φ₃` and the library's free energy -/

/-- `[t^α] htLog (box L) / (L₀ L₁ L₂) → [t^α] Φ₃` as all sides of the box tend to infinity
(box placement and `(L_i - s_i)_+ / L_i → 1`). -/
theorem cubAB_tendsto_htLog_box (α : Fin 3 →₀ ℕ) :
    Tendsto (fun L : Fin 3 → ℕ ↦
        MvPowerSeries.coeff α (htLog (box L)) / ((L 0 * L 1 * L 2 : ℕ) : ℚ))
      atTop (𝓝 (MvPowerSeries.coeff α cubAB_Phi3)) := by
  rw [cubAB_Phi3, cubAB_coeff_Phi]
  have h : Tendsto (fun L : Fin 3 → ℕ ↦ ∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ *
      ((∏ i, ((L i - cubAB_span ρ i : ℕ) : ℚ)) / ((L 0 * L 1 * L 2 : ℕ) : ℚ))) atTop
      (𝓝 (∑ ρ ∈ cubAB_normReps 3 α, cubAB_lam ρ * 1)) :=
    tendsto_finsetSum _ fun ρ _ ↦
      (tendsto_prod_sub_div_box fun i ↦ cubAB_span ρ i).const_mul (cubAB_lam ρ)
  simp only [mul_one] at h
  refine h.congr fun L ↦ ?_
  rw [← cubAB_logBox_three, cubAB_coeff_logBox_eq_normReps, Finset.sum_div]
  simp only [mul_div_assoc]

/-- **Bridge** `Φ₃ = expand 2 htFreeEnergy`: the class sum of Definition 2.4 is the library's
reduced free energy `f(q, u, v)` (a limit over boxes) in the squared variables `q = t₁²`,
`u = t₂²`, `v = t₃²`. -/
theorem cubAB_Phi3_eq_expand : cubAB_Phi3 = MvPowerSeries.expand 2 two_ne_zero htFreeEnergy := by
  ext α
  by_cases hodd : ∃ i, Odd (α i)
  · obtain ⟨i, hi⟩ := hodd
    rw [cubAB_Phi3, cubAB_coeff_Phi_eq_zero_of_odd α hi,
      MvPowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero _ (i := i)
        fun hd ↦ Nat.not_even_iff_odd.2 hi (even_iff_two_dvd.2 hd)]
  · push Not at hodd
    set m : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ α i / 2 with hm_def
    have hm : α = 2 • m := by
      ext i
      have := hodd i
      simp only [hm_def, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul]
      obtain ⟨k, hk⟩ := this
      omega
    rw [hm, MvPowerSeries.coeff_expand_smul]
    exact ((cubAB_tendsto_htLog_box (2 • m)).limUnder_eq).symm

/-! ### The isotropic series -/

/-- **Bridge** `F₃(z) = p(z²)`: `F₃ = expand 2 isotropicSeries`. -/
theorem cubAB_F3_eq : cubAB_F3 = PowerSeries.expand 2 two_ne_zero isotropicSeries := by
  rw [cubAB_F3, cubAB_Phi3_eq_expand, cubAB_rename_expand]
  rfl

/-- `[zⁿ] F₃ = [t^{n/2}] p` for even `n`, and `0` for odd `n`. -/
theorem cubAB_coeff_F3 (n : ℕ) : PowerSeries.coeff n cubAB_F3 =
    if 2 ∣ n then PowerSeries.coeff (n / 2) isotropicSeries else 0 := by
  rw [cubAB_F3_eq, PowerSeries.coeff_expand]

/-- `F₃` has constant term `0`. -/
theorem cubAB_constantCoeff_F3 : PowerSeries.constantCoeff cubAB_F3 = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, cubAB_coeff_F3]
  simp only [dvd_zero, ↓reduceIte, Nat.zero_div]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_isotropicSeries]

/-- `h_n = (n + 1) [z^{n+1}] F₃`. -/
theorem cubAB_h_eq (n : ℕ) : cubAB_h n = ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) cubAB_F3 := by
  rw [cubAB_h, cubAB_H3, PowerSeries.coeff_derivative, mul_comm]

/-- `h_{2n} = 0` (Definition 2.4, tex 279-280). -/
theorem cubAB_h_even (n : ℕ) : cubAB_h (2 * n) = 0 := by
  rw [cubAB_h_eq, cubAB_coeff_F3]
  simp only [show ¬ (2 ∣ 2 * n + 1) by omega, ↓reduceIte, mul_zero]

/-- `h_{2n+1} = 2 (n + 1) [t^{n+1}] p`, i.e. `h_{2n-1} = 2n [tⁿ] isotropicSeries` for `n ≥ 1`. -/
theorem cubAB_h_odd (n : ℕ) :
    cubAB_h (2 * n + 1) = 2 * ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) isotropicSeries := by
  rw [cubAB_h_eq, cubAB_coeff_F3]
  simp only [show 2 ∣ 2 * n + 1 + 1 from ⟨n + 1, by ring⟩, ↓reduceIte,
    show (2 * n + 1 + 1) / 2 = n + 1 by omega]
  push_cast
  ring

/-- `E_0 = 0` (Definition 2.4, tex 274). -/
theorem cubAB_E_zero : cubAB_E 0 = 0 := PowerSeries.coeff_zero_X_mul _

/-- `E_{n+1} = h_n`, i.e. `h_n = E_{n+1}` (Definition 2.4, tex 274). -/
theorem cubAB_E_succ (n : ℕ) : cubAB_E (n + 1) = cubAB_h n := PowerSeries.coeff_succ_X_mul _ _

/-- `F₃(z) = Σ_{n ≥ 0} h_n z^{n+1} / (n + 1)` (Definition 2.4, tex 274-275). -/
theorem cubAB_F3_eq_sum :
    cubAB_F3 = PowerSeries.X * PowerSeries.mk fun n ↦ cubAB_h n / ((n : ℚ) + 1) := by
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      cubAB_constantCoeff_F3]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, cubAB_h_eq]
    have : (n : ℚ) + 1 ≠ 0 := by positivity
    field_simp

/-! ### Integrality (Lemma 8.1) -/

/-- **Integrality of `h_n`** (Lemma 8.1, tex 1709-1712): every `h_n = [zⁿ] H₃` is an integer. -/
theorem cubAB_h_int (n : ℕ) : ∃ k : ℤ, cubAB_h n = k := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨0, by rw [cubAB_h_even, Int.cast_zero]⟩
  · obtain ⟨k, hk⟩ := exists_int_natCast_mul_coeff_isotropicSeries_eq_two_mul (m + 1)
    refine ⟨4 * k, ?_⟩
    rw [cubAB_h_odd]
    push_cast at hk ⊢
    linear_combination 2 * hk

/-- **Integrality of `E_n`** (Lemma 8.1, tex 1709-1712): every `E_n = [zⁿ] z H₃` is an
integer. -/
theorem cubAB_E_int (n : ℕ) : ∃ k : ℤ, cubAB_E n = k := by
  cases n with
  | zero => exact ⟨0, by rw [cubAB_E_zero, Int.cast_zero]⟩
  | succ n => rw [cubAB_E_succ]; exact cubAB_h_int n

end

end Ising3D
