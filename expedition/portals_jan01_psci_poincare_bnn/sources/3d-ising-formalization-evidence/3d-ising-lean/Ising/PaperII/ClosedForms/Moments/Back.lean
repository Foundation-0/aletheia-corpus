import Ising.PaperII.ClosedForms.Moments.Rho

/-!
# Stage ExAS (shared facts): density-back for two-variable complex series

The density-back identity of stage ExAO (`exAO_density_back_mul`, an identity in `(ℤ[y])⟦ζ⟧`)
is rewritten for the two-variable complex series of `ExARDefs.lean` (variable `0` is the
parameter, variable `1` is `y`):

`(1 - ζ) · Ã(g(ζ), y) = G₁(ζ, y) = ζ - (1 + ζ) ρ(y, ζ)`, `g(ζ) = ζ/(1+ζ)²`,

where `Ã = exAR_Cgf` is the generating function of the polynomials `C_n = (1 - y)^n B_n` and
`G₁ = exAS_G1`. The substitution `σ ↦ g(ζ)`, `y ↦ y` is `MvPowerSeries.subst exAS_sub`.

* `exAS_g`, `exAS_sub`, `exAS_g_mul` (`g (1 + ζ)² = ζ`), `exAS_sub_hasSubst`;
* `exAS_coeff_subst`: the coefficients of `F(g(ζ), y)` for ANY series `F`,
  `[ζ^N y^k] F(g(ζ), y) = Σ_{n ≤ N} [σ^n y^k] F · [ζ^N] g^n`, with
  `[ζ^N] g^n = (-1)^{N-n} binom(N+n-1, N-n)` for `1 ≤ n ≤ N` (`exAO_coeff_xi_pow`);
* `exAS_subst_pderiv`: the substitution commutes with `∂/∂y`;
* `exAS_density_back`: the identity.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-! ### The substitution `σ = ζ/(1+ζ)²` -/

/-- The series `g(ζ) = ζ/(1+ζ)²` as a two-variable complex series (variable `0` is `ζ`); the
inverse of `(1+ζ)²` is the one with constant coefficient `1`. -/
noncomputable def exAS_g : MvPowerSeries (Fin 2) ℂ :=
  MvPowerSeries.X 0 * MvPowerSeries.invOfUnit ((1 + MvPowerSeries.X 0) ^ 2) 1

/-- The substitution `(σ, y) ↦ (g(ζ), y)`, `g(ζ) = ζ/(1+ζ)²`: variable `0` goes to `exAS_g`,
variable `1` (`y`) is kept. -/
noncomputable def exAS_sub : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
  ![exAS_g, MvPowerSeries.X 1]

/-- `(1+ζ)²` times its inverse is `1`. -/
theorem exAS_one_add_sq_mul_inv :
    ((1 + MvPowerSeries.X 0) ^ 2 : MvPowerSeries (Fin 2) ℂ) *
      MvPowerSeries.invOfUnit ((1 + MvPowerSeries.X 0) ^ 2) 1 = 1 :=
  MvPowerSeries.mul_invOfUnit _ _ (by simp)

/-- `g(ζ) (1 + ζ)² = ζ`. -/
theorem exAS_g_mul : exAS_g * (1 + MvPowerSeries.X 0) ^ 2 = MvPowerSeries.X 0 := by
  unfold exAS_g
  linear_combination (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) * exAS_one_add_sq_mul_inv

/-- `g(ζ)` has constant coefficient `0`. -/
theorem exAS_g_constantCoeff : MvPowerSeries.constantCoeff exAS_g = 0 := by
  unfold exAS_g
  simp

/-- The value of the substitution at the variable `0`. -/
theorem exAS_sub_zero : exAS_sub 0 = exAS_g := rfl

/-- The value of the substitution at the variable `1`. -/
theorem exAS_sub_one : exAS_sub 1 = MvPowerSeries.X 1 := rfl

/-- The substitution `(σ, y) ↦ (g(ζ), y)` is admissible: both series have constant
coefficient `0`. -/
theorem exAS_sub_hasSubst : MvPowerSeries.HasSubst exAS_sub := by
  refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ ?_
  fin_cases s
  · exact exAS_g_constantCoeff
  · exact MvPowerSeries.constantCoeff_X 1

/-- `g` is the one-variable series `ξ(ζ) = ζ/(1+ζ)²` of stage ExAO in the variable `0`. -/
theorem exAS_g_eq :
    exAS_g = (exAO_xi ℂ).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) := by
  have hs : PowerSeries.HasSubst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) :=
    PowerSeries.HasSubst.X 0
  have h := congrArg (PowerSeries.substAlgHom hs) (exAO_xi_mul ℂ)
  rw [map_mul, map_pow, map_add, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hs] at h
  linear_combination
    (MvPowerSeries.invOfUnit ((1 + MvPowerSeries.X 0) ^ 2) 1) * exAS_g_mul -
      (MvPowerSeries.invOfUnit ((1 + MvPowerSeries.X 0) ^ 2) 1) * h -
      (exAS_g - (exAO_xi ℂ).subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ)) *
        exAS_one_add_sq_mul_inv

/-- The coefficients of `g^n`: `[ζ^a y^m] g^n = [m = 0] [ζ^a] ξ^n`. -/
theorem exAS_g_pow_coeff (n a m : ℕ) :
    MvPowerSeries.coeff (lowT_mono a m) (exAS_g ^ n) =
      if m = 0 then PowerSeries.coeff a (exAO_xi ℂ ^ n) else 0 := by
  have hs : PowerSeries.HasSubst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) :=
    PowerSeries.HasSubst.X 0
  have h : (Finsupp.single 0 a : Fin 2 →₀ ℕ) = lowT_mono a 0 := by
    rw [lowT_mono, Finsupp.single_zero, add_zero]
  rw [exAS_g_eq, ← PowerSeries.subst_pow hs, PowerSeries.coeff_subst_single, lowTM_mono_zero, h]
  simp only [lowTM_mono_inj, true_and]

/-- The coefficients of `g^n y^m`: `[ζ^N y^k] g^n y^m = [m = k] [ζ^N] ξ^n`. -/
theorem exAS_g_pow_mul_coeff (n m N k : ℕ) :
    MvPowerSeries.coeff (lowT_mono N k) (exAS_g ^ n * MvPowerSeries.X 1 ^ m) =
      if m = k then PowerSeries.coeff N (exAO_xi ℂ ^ n) else 0 := by
  by_cases hmk : m ≤ k
  · have h : lowT_mono N k = lowT_mono N (k - m) + Finsupp.single 1 m := by
      rw [lowT_mono, lowT_mono, add_assoc, ← Finsupp.single_add, Nat.sub_add_cancel hmk]
    rw [h, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_add_mul_monomial, mul_one,
      exAS_g_pow_coeff]
    have e : (k - m = 0) ↔ (m = k) := by omega
    simp only [e]
  · have hne : m ≠ k := by omega
    simp only [hne, ↓reduceIte]
    refine MvPowerSeries.X_pow_dvd_iff.1 (dvd_mul_left _ _) _ ?_
    rw [lowTM_mono_one]
    omega

/-- **Coefficients of `F(g(ζ), y)`.** For every two-variable series `F`,
`[ζ^N y^k] F(g(ζ), y) = Σ_{n=0}^{N} [σ^n y^k] F · [ζ^N] ξ^n`, with `ξ = ζ/(1+ζ)²`
(`exAO_xi ℂ`; `[ζ^N] ξ^n = (-1)^{N-n} binom(N+n-1, N-n)` for `1 ≤ n ≤ N` by
`exAO_coeff_xi_pow`, and `[ζ^N] ξ^0 = [N = 0]`). -/
theorem exAS_coeff_subst (F : MvPowerSeries (Fin 2) ℂ) (N k : ℕ) :
    MvPowerSeries.coeff (lowT_mono N k) (MvPowerSeries.subst exAS_sub F) =
      ∑ n ∈ Finset.range (N + 1), MvPowerSeries.coeff (lowT_mono n k) F *
        PowerSeries.coeff N (exAO_xi ℂ ^ n) := by
  have hterm : ∀ d : Fin 2 →₀ ℕ,
      MvPowerSeries.coeff d F •
        MvPowerSeries.coeff (lowT_mono N k) (d.prod fun s e ↦ exAS_sub s ^ e) =
      MvPowerSeries.coeff d F *
        (if d 1 = k then PowerSeries.coeff N (exAO_xi ℂ ^ d 0) else 0) := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Fin.prod_univ_two, exAS_sub_zero,
      exAS_sub_one, exAS_g_pow_mul_coeff, smul_eq_mul]
  have hsub : (Function.support fun d : Fin 2 →₀ ℕ ↦ MvPowerSeries.coeff d F •
      MvPowerSeries.coeff (lowT_mono N k) (d.prod fun s e ↦ exAS_sub s ^ e)) ⊆
      ↑((Finset.range (N + 1)).image fun n ↦ lowT_mono n k) := by
    intro d hd
    rw [Function.mem_support, hterm] at hd
    rw [Finset.coe_image, Set.mem_image]
    have hk : d 1 = k := by
      by_contra hk
      simp only [hk, ↓reduceIte, mul_zero, ne_eq, not_true_eq_false] at hd
    have hN : d 0 ≤ N := by
      by_contra hN
      rw [exAA_coeff_pow_eq_zero _ (exAO_xi_constantCoeff ℂ) N (d 0) (by omega)] at hd
      simp at hd
    refine ⟨d 0, ?_, ?_⟩
    · rw [Finset.coe_range, Set.mem_Iio]
      omega
    · rw [← hk, lowTM_mono_eq]
  rw [MvPowerSeries.coeff_subst exAS_sub_hasSubst, finsum_eq_sum_of_support_subset _ hsub,
    Finset.sum_image (fun a _ b _ hab ↦ (lowTM_mono_inj.1 hab).1)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hterm, lowTM_mono_one, lowTM_mono_zero]
  simp only [↓reduceIte]

/-- **The substitution commutes with `∂/∂y`:** `∂_y [F(g(ζ), y)] = (∂_y F)(g(ζ), y)` for every
series `F`. -/
theorem exAS_subst_pderiv (F : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.pderiv 1 (MvPowerSeries.subst exAS_sub F) =
      MvPowerSeries.subst exAS_sub (MvPowerSeries.pderiv 1 F) := by
  ext e
  have h1 : ∀ a m : ℕ, lowT_mono a m + Finsupp.single 1 1 = lowT_mono a (m + 1) := by
    intro a m
    rw [lowT_mono, lowT_mono, add_assoc, ← Finsupp.single_add]
  rw [← lowTM_mono_eq e, MvPowerSeries.coeff_pderiv, h1, exAS_coeff_subst, exAS_coeff_subst,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [MvPowerSeries.coeff_pderiv, h1, lowTM_mono_one, lowTM_mono_one]
  ring

/-- Iterated form: `∂_y^j [F(g(ζ), y)] = (∂_y^j F)(g(ζ), y)`. -/
theorem exAS_subst_pderiv_iterate (F : MvPowerSeries (Fin 2) ℂ) (j : ℕ) :
    (⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[j] (MvPowerSeries.subst exAS_sub F) =
      MvPowerSeries.subst exAS_sub ((⇑(MvPowerSeries.pderiv (R := ℂ) 1))^[j] F) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      exAS_subst_pderiv]

/-! ### Density-back -/

/-- The coefficients of `Ã(g(ζ), y)` are the complex images of the integer coefficients of the
one-variable substitution `Σ_n C_n ξ(ζ)^n` of stage ExAO. -/
theorem exAS_Cgf_subst_coeff (N k : ℕ) :
    MvPowerSeries.coeff (lowT_mono N k) (MvPowerSeries.subst exAS_sub exAR_Cgf) =
      (((PowerSeries.coeff N (exAO_Cser.subst (exAO_xi ℤ[X]))).coeff k : ℤ) : ℂ) := by
  have hC : ∀ n : ℕ, MvPowerSeries.coeff (lowT_mono n k) exAR_Cgf =
      (((exAE_C n).coeff k : ℤ) : ℂ) := by
    intro n
    rw [MvPowerSeries.coeff_apply, exAR_Cgf, lowTM_mono_zero, lowTM_mono_one]
  rw [exAS_coeff_subst, exAO_bk_coeff_Cser_subst, finsetSum_coeff, Int.cast_sum]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact Finset.mem_range.2 (by omega)
  · intro m hm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    rw [hC, exAO_C_zero, coeff_zero, Int.cast_zero, zero_mul]
  · intro m hm
    rw [Finset.mem_Icc] at hm
    have e : ((-1) ^ (N - m) * (Nat.choose (N + m - 1) (N - m) : ℤ[X])) =
        C ((-1) ^ (N - m) * (Nat.choose (N + m - 1) (N - m) : ℤ)) := by
      simp
    rw [hC, exAO_coeff_xi_pow ℂ m N hm.1 hm.2, e, Polynomial.coeff_mul_C]
    push_cast
    ring

/-- **Density-back for two-variable complex series.** With `Ã = exAR_Cgf` (the generating
function of `C_n = (1 - y)^n B_n`; variable `0` is `σ`, variable `1` is `y`) and the
substitution `σ = g(ζ) = ζ/(1+ζ)²`:
`(1 - ζ) · Ã(g(ζ), y) = ζ - (1 + ζ) ρ(y, ζ) = G₁(ζ, y)`.
This is `exAO_density_back_mul` of stage ExAO read coefficientwise. -/
theorem exAS_density_back :
    (1 - MvPowerSeries.X 0) * MvPowerSeries.subst exAS_sub exAR_Cgf = exAS_G1 := by
  ext e
  rw [← lowTM_mono_eq e]
  generalize e 0 = N
  generalize e 1 = k
  rw [sub_mul, one_mul, map_sub]
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    rw [exAS_coeff_X_mul_zero, exAS_G1_coeff_zero, exAS_Cgf_subst_coeff,
      exAO_bk_coeff_Cser_subst]
    simp
  · obtain ⟨b, rfl⟩ : ∃ b, N = b + 1 := ⟨N - 1, by omega⟩
    have h := congrArg (fun p : ℤ[X] ↦ ((p.coeff k : ℤ) : ℂ)) (exAO_bk_rec b)
    simp only [coeff_add, coeff_sub, Int.cast_add, Int.cast_sub, exAO_rhoY_coeff_coeff] at h
    have hd : (((if b = 0 then (1 : ℤ[X]) else 0).coeff k : ℤ) : ℂ) =
        if b = 0 ∧ k = 0 then 1 else 0 := by
      by_cases hb : b = 0 <;> by_cases hk : k = 0 <;> simp [hb, hk, Polynomial.coeff_one]
    rw [hd] at h
    rw [exAS_coeff_X_mul_succ, exAS_G1_coeff_succ, exAS_Cgf_subst_coeff, exAS_Cgf_subst_coeff,
      exAS_rho_coeff, exAS_rho_coeff]
    linear_combination h

end Ising3D
