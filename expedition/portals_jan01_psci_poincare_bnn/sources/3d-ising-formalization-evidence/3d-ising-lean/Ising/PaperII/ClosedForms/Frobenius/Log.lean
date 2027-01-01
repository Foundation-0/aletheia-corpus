import Ising.PaperII.ClosedForms.Frobenius.Res
import Ising.Shared.Arithmetic.Integrality.DworkLog
import Ising.PaperII.Cubic.FiniteGraphs.Formal

/-!
# Stage NoGoC, part C-b: the logarithm of `1 + 2c` modulo `2^k`

For `c ∈ z ℤ⟦z⟧` the series `log(1 + 2c) = ∑_{l ≥ 1} ((-1)^(l+1) 2^l / l) c^l` has coefficients
in `2 ℤ_(2)`, and modulo `2^k` only the terms `l ≤ 2k` contribute, because
`2^l / l ≡ 0 (mod 2^k)` for `l ≥ 2k` (`noGoC_logCoeff`).

* `noGoC_coeff_pow_eq_zero`: `[zⁿ] c^l = 0` for `n < l` when `c(0) = 0`.
* `noGoC_coeff_log_two`: the exact expansion
  `[zⁿ] log(1 + 2c) = ∑_{l = 1}^{N} ((-1)^(l+1) 2^l / l) [zⁿ] c^l` for every `N ≥ n`.
* `noGoC_log_one_add_two`: the coefficients lie in `2 ℤ_(2)` (Dwork's lemma
  `coeff_log_subst_natCast_mul_div_mem_pLocal` with `p = 2`) and their residues modulo `2^k` are
  the finite combination `∑_{1 ≤ l ≤ 2k} res((-1)^(l+1) 2^l / l) · [zⁿ] c^l`.
* `noGoC_coeff_pow_congr`: the residues of `[zⁿ] c^l` only depend on `c` modulo `2^k`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- `[zⁿ] c^l = 0` for `n < l` when `c` has no constant term. -/
theorem noGoC_coeff_pow_eq_zero {R : Type*} [CommRing R] (c : PowerSeries R)
    (hc : PowerSeries.constantCoeff c = 0) {n l : ℕ} (h : n < l) :
    PowerSeries.coeff n (c ^ l) = 0 :=
  cubAA_fm_coeff_pow_eq_zero (σ := Unit) hc (m := Finsupp.single () n)
    (by rw [Finsupp.degree_single]; exact h)

/-- The exact expansion of the coefficients of `log(1 + 2c)`, `c ∈ z ℤ⟦z⟧`:
`[zⁿ] log(1 + 2c) = ∑_{l = 1}^{N} ((-1)^(l+1) 2^l / l) [zⁿ] c^l` for every `N ≥ n`. -/
theorem noGoC_coeff_log_two (c : PowerSeries ℤ) (hc : PowerSeries.constantCoeff c = 0)
    (n N : ℕ) (hN : n ≤ N) :
    PowerSeries.coeff n
        ((PowerSeries.log ℚ).subst (PowerSeries.map (Int.castRingHom ℚ) (2 * c))) =
      ∑ l ∈ Icc 1 N, ((-1) ^ (l + 1) * 2 ^ l / l) * ((PowerSeries.coeff n (c ^ l) : ℤ) : ℚ) := by
  set U : PowerSeries ℚ := PowerSeries.map (Int.castRingHom ℚ) (2 * c) with hU
  have hU0 : MvPowerSeries.constantCoeff U = 0 := by
    have h : PowerSeries.constantCoeff U = 0 := by
      rw [hU, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hc, mul_zero, map_zero]
    exact h
  have hpow : ∀ l : ℕ, PowerSeries.coeff n (U ^ l) =
      2 ^ l * ((PowerSeries.coeff n (c ^ l) : ℤ) : ℚ) := by
    intro l
    have h2 : U = PowerSeries.C (2 : ℚ) * PowerSeries.map (Int.castRingHom ℚ) c := by
      rw [hU, map_mul, map_ofNat, map_ofNat]
    rw [h2, mul_pow, ← map_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      Int.coe_castRingHom]
  have h1 := cubAA_coeff_log_subst (σ := Unit) (R := ℚ) hU0 (Finsupp.single () n)
  rw [Finsupp.degree_single] at h1
  have h3 : PowerSeries.coeff n ((PowerSeries.log ℚ).subst U) =
      ∑ l ∈ Icc 1 n, ((-1) ^ (l + 1) * 2 ^ l / l) *
        ((PowerSeries.coeff n (c ^ l) : ℤ) : ℚ) := by
    refine h1.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    have h4 : MvPowerSeries.coeff (Finsupp.single () n) (U ^ l) =
        2 ^ l * ((PowerSeries.coeff n (c ^ l) : ℤ) : ℚ) := hpow l
    rw [h4, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  rw [h3]
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hN) fun l hl hl2 ↦ ?_
  have hnl : n < l := by
    rw [Finset.mem_Icc] at hl hl2
    omega
  rw [noGoC_coeff_pow_eq_zero c hc hnl, Int.cast_zero, mul_zero]

/-- **The logarithm of `1 + 2c` modulo `2^k`.** For `c ∈ z ℤ⟦z⟧`, every coefficient of
`log(1 + 2c)` lies in `2 ℤ_(2)` (this half is `coeff_log_subst_natCast_mul_div_mem_pLocal` of
`DworkLog.lean` with `p = 2`), and modulo `2^k` it is the finite combination
`∑_{1 ≤ l ≤ 2k} ((-1)^(l+1) 2^l / l) [zⁿ] c^l` with constants of `ℤ_(2)`. -/
theorem noGoC_log_one_add_two (c : PowerSeries ℤ) (hc : PowerSeries.constantCoeff c = 0)
    (k n : ℕ) :
    noGoC_TwoDvd (PowerSeries.coeff n
      ((PowerSeries.log ℚ).subst (PowerSeries.map (Int.castRingHom ℚ) (2 * c)))) ∧
    noGoC_res k (PowerSeries.coeff n
        ((PowerSeries.log ℚ).subst (PowerSeries.map (Int.castRingHom ℚ) (2 * c)))) =
      ∑ l ∈ Icc 1 (2 * k), noGoC_res k ((-1) ^ (l + 1) * 2 ^ l / l) *
        ((PowerSeries.coeff n (c ^ l) : ℤ) : ZMod (2 ^ k)) := by
  constructor
  · have h := coeff_log_subst_natCast_mul_div_mem_pLocal (σ := Unit) Nat.prime_two c hc
      (Finsupp.single () n)
    have e : PowerSeries.map (Int.castRingHom ℚ) (2 * c) =
        ((2 : ℕ) : MvPowerSeries Unit ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) c := by
      rw [map_mul, map_ofNat, Nat.cast_ofNat]
      rfl
    rw [noGoC_TwoDvd, e]
    exact_mod_cast h
  · have hmem : ∀ l ∈ Icc 1 (max n (2 * k)),
        ((-1 : ℚ) ^ (l + 1) * 2 ^ l / l) * ((PowerSeries.coeff n (c ^ l) : ℤ) : ℚ) ∈
          noGoC_Z2 := by
      intro l hl
      exact mul_mem (noGoC_mem_Z2_of_twoDvd (noGoC_logCoeff k l (Finset.mem_Icc.mp hl).1).1)
        (noGoC_intCast_mem_Z2 _)
    rw [noGoC_coeff_log_two c hc n (max n (2 * k)) (le_max_left _ _), noGoC_res_sum k _ _ hmem]
    symm
    refine (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (le_max_right _ _))
      fun l hl hl2 ↦ ?_).trans (Finset.sum_congr rfl fun l hl ↦ ?_)
    · have hl1 : 1 ≤ l ∧ 2 * k ≤ l := by
        rw [Finset.mem_Icc] at hl hl2
        omega
      rw [(noGoC_logCoeff k l hl1.1).2 hl1.2, zero_mul]
    · rw [noGoC_res_mul_intCast k
        (noGoC_mem_Z2_of_twoDvd (noGoC_logCoeff k l (Finset.mem_Icc.mp hl).1).1)]

/-- The residues of `[zⁿ] c^l` only depend on `c` modulo `2^k`. -/
theorem noGoC_coeff_pow_congr (c c' : PowerSeries ℤ) (k : ℕ)
    (h : PowerSeries.map (Int.castRingHom (ZMod (2 ^ k))) c =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ k))) c') (l n : ℕ) :
    ((PowerSeries.coeff n (c ^ l) : ℤ) : ZMod (2 ^ k)) =
      ((PowerSeries.coeff n (c' ^ l) : ℤ) : ZMod (2 ^ k)) := by
  have e : ∀ d : PowerSeries ℤ, ((PowerSeries.coeff n (d ^ l) : ℤ) : ZMod (2 ^ k)) =
      PowerSeries.coeff n ((PowerSeries.map (Int.castRingHom (ZMod (2 ^ k))) d) ^ l) := by
    intro d
    rw [← map_pow, PowerSeries.coeff_map, Int.coe_castRingHom]
  rw [e c, e c', h]

end Ising3D
