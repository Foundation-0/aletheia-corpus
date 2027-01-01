import Ising.Shared.Arithmetic.Integrality.PLocal
import Ising.Shared.Analysis.PowerSeries.LogSubstMul
import Ising.Shared.Consequences.Arithmetic.Arithmetic

/-!
# Dwork's congruence for the logarithm of an integral multivariate power series

If `exp Δ` has integer coefficients, then `Δ(x) - Δ(x^p) / p` has coefficients in `ℤ_(p)`.
-/

namespace Ising3D

/-- Frobenius congruence: `E^p ≡ E(x^p)` modulo `p` for a multivariate power series with integer
coefficients. -/
theorem dvd_coeff_pow_sub_expand_mv {σ : Type*} (E : MvPowerSeries σ ℤ) (p : ℕ) (hp : p.Prime)
    (n : σ →₀ ℕ) :
    (p : ℤ) ∣ MvPowerSeries.coeff n (E ^ p - MvPowerSeries.expand p hp.ne_zero E) := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)),
    ← MvPowerSeries.coeff_map, map_sub, map_pow, MvPowerSeries.map_expand,
    ← MvPowerSeries.map_frobenius_expand p hp.ne_zero, ZMod.frobenius_zmod,
    MvPowerSeries.map_id, RingHom.id_apply, sub_self, map_zero]

/-- `log (1 + p H) / p` has coefficients in `ℤ_(p)` when `H` has integer coefficients and zero
constant term. -/
theorem coeff_log_subst_natCast_mul_div_mem_pLocal {σ : Type*} {p : ℕ} (hp : p.Prime)
    (H : MvPowerSeries σ ℤ) (hH : MvPowerSeries.constantCoeff H = 0) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst
      ((p : MvPowerSeries σ ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) H)) / (p : ℚ) ∈
      pLocal p hp := by
  set a : MvPowerSeries σ ℚ :=
    (p : MvPowerSeries σ ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) H with ha
  have ha0 : MvPowerSeries.constantCoeff a = 0 := by
    simp [ha, hH]
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero ha0)]
  refine finsum_induction (fun x ↦ x / (p : ℚ) ∈ pLocal p hp) (by simp [zero_mem])
    (fun x y hx hy ↦ by rw [add_div]; exact add_mem hx hy) fun r ↦ ?_
  rcases r with _ | r
  · simp [zero_mem]
  · have hpow : a ^ (r + 1) = MvPowerSeries.C ((p : ℚ) ^ (r + 1)) *
        MvPowerSeries.map (Int.castRingHom ℚ) (H ^ (r + 1)) := by
      rw [ha, mul_pow, map_pow, map_pow, map_natCast]
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have heq : PowerSeries.coeff (r + 1) (PowerSeries.log ℚ) •
        MvPowerSeries.coeff n (a ^ (r + 1)) / (p : ℚ) = (p : ℚ) ^ r / ((r + 1 : ℕ) : ℚ) *
          (((-1) ^ (r + 2) * MvPowerSeries.coeff n (H ^ (r + 1)) : ℤ) : ℚ) := by
      rw [hpow, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, Int.coe_castRingHom,
        PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero r), smul_eq_mul]
      push_cast
      field_simp
      ring
    rw [heq]
    exact mul_mem (natCast_pow_div_succ_mem_pLocal hp r) (intCast_mem _ _)

/-- Dwork's congruence: if `exp Δ` is integral then `Δ(x) - Δ(x^p) / p` has coefficients in
`ℤ_(p)`. -/
theorem coeff_sub_coeff_expand_div_mem_pLocal {σ : Type*} {Δ : MvPowerSeries σ ℚ}
    (h₀ : MvPowerSeries.constantCoeff Δ = 0) (hint : HasIntegerCoeffs (formalExp Δ))
    {p : ℕ} (hp : p.Prime) (n : σ →₀ ℕ) :
    MvPowerSeries.coeff n Δ -
      MvPowerSeries.coeff n (MvPowerSeries.expand p hp.ne_zero Δ) / (p : ℚ) ∈ pLocal p hp := by
  obtain ⟨G, hG⟩ := hint
  have hp0 : p ≠ 0 := hp.ne_zero
  have hF1 : MvPowerSeries.constantCoeff (formalExp Δ) = 1 := by
    rw [formalExp, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h₀,
      PowerSeries.constantCoeff_exp, map_one]
  have hG1 : MvPowerSeries.constantCoeff G = 1 := by
    have h := congrArg MvPowerSeries.constantCoeff hG
    rw [MvPowerSeries.constantCoeff_map, hF1, Int.coe_castRingHom, Int.cast_eq_one] at h
    exact h
  choose H₀ hH₀ using fun k ↦ dvd_coeff_pow_sub_expand_mv G p hp k
  set Hs : MvPowerSeries σ ℤ := H₀
  set U : MvPowerSeries σ ℤ := MvPowerSeries.expand p hp0 G with hU
  have hGp : G ^ p = U + (p : MvPowerSeries σ ℤ) * Hs := by
    ext k
    rw [map_add, ← map_natCast (MvPowerSeries.C (σ := σ) (R := ℤ)), MvPowerSeries.coeff_C_mul]
    have hk := hH₀ k
    rw [map_sub] at hk
    change MvPowerSeries.coeff k (G ^ p) = MvPowerSeries.coeff k U + (p : ℤ) * H₀ k
    rw [← hk, hU]
    ring
  have hU1 : MvPowerSeries.constantCoeff U = 1 := by
    rw [hU, MvPowerSeries.constantCoeff_expand, hG1]
  set V : MvPowerSeries σ ℤ := MvPowerSeries.invOfUnit U 1
  have hUV : U * V = 1 := MvPowerSeries.mul_invOfUnit U 1 (by rw [hU1, Units.val_one])
  set H : MvPowerSeries σ ℤ := Hs * V with hHdef
  have hGpV : G ^ p * V = 1 + (p : MvPowerSeries σ ℤ) * H := by
    rw [hGp, add_mul, hUV, hHdef, mul_assoc]
  have hH0 : MvPowerSeries.constantCoeff H = 0 := by
    have hV1 : MvPowerSeries.constantCoeff V = 1 := by
      have h := congrArg MvPowerSeries.constantCoeff hUV
      rwa [map_mul, hU1, one_mul, map_one] at h
    have h := congrArg MvPowerSeries.constantCoeff hGpV
    rw [map_mul, map_pow, hG1, hV1, one_pow, one_mul, map_add, map_one, map_mul,
      map_natCast] at h
    have h' : (p : ℤ) * MvPowerSeries.constantCoeff H = 0 := by linarith
    exact (mul_eq_zero.mp h').resolve_left (by exact_mod_cast hp0)
  set Γ : MvPowerSeries σ ℚ := (p : MvPowerSeries σ ℚ) * Δ - MvPowerSeries.expand p hp0 Δ
    with hΓ
  have hE0 : MvPowerSeries.constantCoeff (MvPowerSeries.expand p hp0 Δ) = 0 := by
    rw [MvPowerSeries.constantCoeff_expand, h₀]
  have hΓ0 : MvPowerSeries.constantCoeff Γ = 0 := by
    rw [hΓ, map_sub, map_mul, h₀, mul_zero, hE0, sub_zero]
  have hpow : ∀ k : ℕ,
      (PowerSeries.exp ℚ).subst (((k + 1 : ℕ) : MvPowerSeries σ ℚ) * Δ) =
        (PowerSeries.exp ℚ).subst Δ ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk0 : MvPowerSeries.constantCoeff (((k + 1 : ℕ) : MvPowerSeries σ ℚ) * Δ) = 0 := by
        rw [map_mul, h₀, mul_zero]
      rw [Nat.cast_succ, add_mul, one_mul, exp_subst_add hk0 h₀, ih, ← pow_succ]
  have hexp : formalExp (MvPowerSeries.expand p hp0 Δ) =
      MvPowerSeries.expand p hp0 (formalExp Δ) := by
    rw [formalExp, formalExp, PowerSeries.subst, PowerSeries.subst,
      MvPowerSeries.expand_subst p hp0 (PowerSeries.HasSubst.of_constantCoeff_zero h₀).const]
  have hsplit : formalExp Δ ^ p = MvPowerSeries.expand p hp0 (formalExp Δ) * formalExp Γ := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [← hexp]
    unfold formalExp
    rw [← exp_subst_add hE0 hΓ0, hΓ, add_sub_cancel, hq, hpow q]
  have hEΓ : formalExp Γ =
      1 + (p : MvPowerSeries σ ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) H := by
    rw [← hG] at hsplit
    have h1 : MvPowerSeries.map (Int.castRingHom ℚ) (G ^ p * V) =
        MvPowerSeries.map (Int.castRingHom ℚ) (U * V) * formalExp Γ := by
      rw [map_mul, map_pow, hsplit, map_mul, hU, MvPowerSeries.map_expand]
      ring
    rw [hGpV, hUV, map_one, one_mul, map_add, map_one, map_mul, map_natCast] at h1
    exact h1.symm
  have hΓlog : Γ = (PowerSeries.log ℚ).subst
      ((p : MvPowerSeries σ ℚ) * MvPowerSeries.map (Int.castRingHom ℚ) H) := by
    rw [← add_sub_cancel_left 1 ((p : MvPowerSeries σ ℚ) * _), ← hEΓ, formalExp,
      log_subst_exp_subst_sub_one hΓ0]
  have hmem := coeff_log_subst_natCast_mul_div_mem_pLocal hp H hH0 n
  rw [← hΓlog, hΓ, map_sub, ← map_natCast (MvPowerSeries.C (σ := σ) (R := ℚ)),
    MvPowerSeries.coeff_C_mul] at hmem
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  convert hmem using 1
  field_simp

/-- If `exp Δ` is integral, the coefficient of `Δ` at an exponent with an entry prime to `p`
lies in `ℤ_(p)`. -/
theorem coeff_mem_pLocal_of_not_dvd {σ : Type*} {Δ : MvPowerSeries σ ℚ}
    (h₀ : MvPowerSeries.constantCoeff Δ = 0) (hint : HasIntegerCoeffs (formalExp Δ))
    {p : ℕ} (hp : p.Prime) {m : σ →₀ ℕ} {i : σ} (hi : ¬ p ∣ m i) :
    MvPowerSeries.coeff m Δ ∈ pLocal p hp := by
  have h := coeff_sub_coeff_expand_div_mem_pLocal h₀ hint hp m
  rwa [MvPowerSeries.coeff_expand_of_not_dvd p hp.ne_zero Δ hi, zero_div, sub_zero] at h

/-- If `exp Δ` is integral, then `Δ_{p m} - Δ_m / p ∈ ℤ_(p)`. -/
theorem coeff_nsmul_sub_coeff_div_mem_pLocal {σ : Type*} {Δ : MvPowerSeries σ ℚ}
    (h₀ : MvPowerSeries.constantCoeff Δ = 0) (hint : HasIntegerCoeffs (formalExp Δ))
    {p : ℕ} (hp : p.Prime) (m : σ →₀ ℕ) :
    MvPowerSeries.coeff (p • m) Δ - MvPowerSeries.coeff m Δ / (p : ℚ) ∈ pLocal p hp := by
  have h := coeff_sub_coeff_expand_div_mem_pLocal h₀ hint hp (p • m)
  rwa [MvPowerSeries.coeff_expand_smul] at h

end Ising3D
