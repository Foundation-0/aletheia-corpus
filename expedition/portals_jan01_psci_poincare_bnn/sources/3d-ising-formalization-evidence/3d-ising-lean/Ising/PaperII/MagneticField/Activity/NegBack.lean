import Ising.PaperII.MagneticField.Activity.NegPoly
import Ising.PaperII.Moments.Transforms.Main

/-!
# Stage ExAO, second run: the density-back formula (field:density-back)

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 4130-4137
(inventory J133): "Solving (field:D-transform) using (field:B-polynomial) gives the exact formal
identity
`ρ(y, ζ) = ζ/(1+ζ) - ((1-ζ)/(1+ζ)) Σ_{n ≥ 1} B_n(y) ((1-y) ζ/(1+ζ)²)^n`."

All series are power series in `ζ` (or in `ξ = ζ/(1+ζ)²`) with coefficients in `ℤ[y]`:
`exAO_rhoY` is the density, `exAO_xi R` the series `ξ(ζ) = ζ/(1+ζ)²` over a commutative ring
`R`, `exAO_Cser = Σ_n C_n ξ^n` the transformed density `D(y, ξ)` (its coefficients are the
moment polynomials `C_n = exAE_C n` by the definition (ons:moment-poly) and the Catalan
transform `exAA_C_transform` of stage ExAA).

* `exAO_D_transform`: (field:D-transform) for the stabilised series,
  `D (1 - ζ) = ζ - (1 + ζ) ρ(ζ)` with `ζ = ζ(ξ)` the Catalan series;
* `exAO_density_back_mul`: the division-free form `(1 + ζ) ρ = ζ - (1 - ζ) Σ_n C_n ξ(ζ)^n`;
* `exAO_density_back`: the formula as printed, with `C_n = (1 - y)^n B_n`;
* `exAO_coeff_xi_pow`: `[ζ^N] ξ^n = (-1)^{N-n} binom(N+n-1, N-n)` (the negative
  binomial theorem for `(1+ζ)^{-2n}`);
* `exAO_rho_mod_two`: the coefficients of the density modulo two,
  `[y^r ζ^N] ρ ≡ [N ≥ 1][r = 0] + Σ_{n=1}^{N} [y^r] C_n · binom(N+n-1, N-n)`.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-- The series `ξ(ζ) = ζ/(1+ζ)²` over a commutative ring `R` (tex 807); over `ℤ` it is
`exAA_xi`. -/
noncomputable def exAO_xi (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.X * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1

/-- `ξ(ζ) (1 + ζ)² = ζ`. -/
theorem exAO_xi_mul (R : Type*) [CommRing R] :
    exAO_xi R * (1 + PowerSeries.X) ^ 2 = PowerSeries.X := by
  have h : ((1 + PowerSeries.X) ^ 2 : PowerSeries R) *
      PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  unfold exAO_xi
  linear_combination (PowerSeries.X : PowerSeries R) * h

/-- `ξ(ζ)` has constant coefficient `0`. -/
theorem exAO_xi_constantCoeff (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (exAO_xi R) = 0 := by
  unfold exAO_xi
  simp

/-- `ζ(ξ(ζ)) = ζ` over any commutative ring: the Catalan series composed with
`ξ = ζ/(1+ζ)²` is the variable. -/
theorem exAO_cat_subst_xi (R : Type*) [CommRing R] :
    (exAA_catR R).subst (exAO_xi R) = PowerSeries.X := by
  have hs : PowerSeries.HasSubst (exAO_xi R) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (exAO_xi_constantCoeff R)
  have h := congrArg (PowerSeries.substAlgHom hs) (exAA_catR_eq R)
  rw [map_mul, map_pow, map_add, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hs] at h
  exact exAA_cat_unique (exAO_xi R) _ PowerSeries.X (exAO_xi_constantCoeff R) h
    (by linear_combination -exAO_xi_mul R)

/-- The negative binomial series with alternating signs: for every `d`,
`(Σ_i (-1)^i binom(d+i, d) ζ^i) (1 + ζ)^{d+1} = 1` over any commutative ring (the image of
`Σ_i binom(d+i, d) ζ^i · (1 - ζ)^{d+1} = 1` under `ζ ↦ -ζ`). -/
theorem exAO_bk_neg_binomial (R : Type*) [CommRing R] (d : ℕ) :
    (PowerSeries.mk fun i ↦ (-1 : R) ^ i * (Nat.choose (d + i) d : R)) *
      (1 + PowerSeries.X) ^ (d + 1) = 1 := by
  have h := congrArg (PowerSeries.rescale (-1 : R))
    (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one (S := R) (d := d))
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_mk,
    PowerSeries.rescale_neg_one_X, sub_neg_eq_add] at h
  exact h

/-- For `n ≥ 1`: `ξ^n = ζ^n (1+ζ)^{-2n} = ζ^n Σ_i (-1)^i binom(2n-1+i, 2n-1) ζ^i`. -/
theorem exAO_bk_xi_pow (R : Type*) [CommRing R] (n : ℕ) (hn : 1 ≤ n) :
    exAO_xi R ^ n = PowerSeries.X ^ n *
      PowerSeries.mk fun i ↦ (-1 : R) ^ i * (Nat.choose (2 * n - 1 + i) (2 * n - 1) : R) := by
  have h1 := exAO_bk_neg_binomial R (2 * n - 1)
  have h2 : (exAO_xi R * (1 + PowerSeries.X) ^ 2) ^ n = PowerSeries.X ^ n := by
    rw [exAO_xi_mul]
  have e : 2 * n - 1 + 1 = 2 * n := by omega
  rw [e] at h1
  rw [mul_pow, ← pow_mul] at h2
  linear_combination -(exAO_xi R ^ n) * h1 +
    (PowerSeries.mk fun i ↦ (-1 : R) ^ i * (Nat.choose (2 * n - 1 + i) (2 * n - 1) : R)) * h2

/-- **The negative binomial theorem for `ξ^n`:** for `1 ≤ n ≤ N`,
`[ζ^N] (ζ/(1+ζ)²)^n = (-1)^{N-n} binom(N+n-1, N-n)`. -/
theorem exAO_coeff_xi_pow (R : Type*) [CommRing R] (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    PowerSeries.coeff N (exAO_xi R ^ n) =
      (-1 : R) ^ (N - n) * (Nat.choose (N + n - 1) (N - n) : R) := by
  rw [exAO_bk_xi_pow R n hn, PowerSeries.coeff_X_pow_mul']
  simp only [hN, ↓reduceIte, PowerSeries.coeff_mk]
  have e : 2 * n - 1 + (N - n) = N + n - 1 := by omega
  rw [e, Nat.choose_symm_of_eq_add (by omega : N + n - 1 = 2 * n - 1 + (N - n))]

/-- The transformed density `D(y, ξ) = Σ_{n ≥ 1} C_n(y) ξ^n` as a power series in `ξ` with
coefficients in `ℤ[y]` (`C_0 = 0` by the convention of `exAE_C`). -/
noncomputable def exAO_Cser : PowerSeries ℤ[X] := PowerSeries.mk fun n ↦ exAE_C n

/-- The series `Σ_{m ≥ 1} q_m ζ^m`, with `ζ = ζ(ξ)` the Catalan series substituted, has
constant coefficient `0`. -/
theorem exAO_bk_qser_subst_constantCoeff :
    PowerSeries.constantCoeff ((PowerSeries.mk fun m ↦ if m = 0 then 0 else exAE_q m).subst
      (exAA_catR ℤ[X])) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    exAA_coeff_subst _ _ (exAA_catR_constantCoeff _) 0 0 le_rfl]
  simp

/-- The transformed density through the Catalan transform:
`D = Σ_n C_n ξ^n = ζ/(1-ζ) + ((1+ζ)/(1-ζ)) Σ_{m ≥ 1} q_m ζ^m` with `ζ = ζ(ξ)`; coefficientwise
this is the definition (ons:moment-poly) of `C_n` (`exAA_C_transform`), and both sides have
constant coefficient `0`. -/
theorem exAO_bk_Cser_eq :
    exAO_Cser = exAA_catR ℤ[X] * exAA_catInvR ℤ[X] +
      (1 + exAA_catR ℤ[X]) * exAA_catInvR ℤ[X] *
        (PowerSeries.mk fun m ↦ if m = 0 then 0 else exAE_q m).subst (exAA_catR ℤ[X]) := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    rw [exAO_Cser, PowerSeries.coeff_mk, exAO_C_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, map_mul, map_mul,
      exAO_bk_qser_subst_constantCoeff, exAA_catR_constantCoeff]
    simp
  · rw [exAA_C_transform (R := ℤ[X]) exAE_q n hn, exAO_Cser, PowerSeries.coeff_mk, exAE_C]
    simp only [map_natCast]

/-- The density is minus the generating series of the moment polynomials:
`ρ(y, ζ) = -Σ_{m ≥ 1} q_m(y) ζ^m`. -/
theorem exAO_bk_rhoY_eq :
    exAO_rhoY = -(PowerSeries.mk fun m ↦ if m = 0 then 0 else exAE_q m) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [exAO_rhoY_coeff, map_neg, PowerSeries.coeff_mk]
  by_cases h : n = 0
  · subst h
    simp [exAO_q_zero]
  · simp [h]

/-- **(field:D-transform) for the stabilised series** (tex 814-817): with `ζ = ζ(ξ)` the
Catalan series over `ℤ[y]`, `D (1 - ζ) = ζ - (1 + ζ) ρ(y, ζ)`, where `D = Σ_n C_n ξ^n`. This
is the definition (ons:moment-poly) of `C_n` read through the Catalan transform. -/
theorem exAO_D_transform :
    exAO_Cser * (1 - exAA_catR ℤ[X]) =
      exAA_catR ℤ[X] - (1 + exAA_catR ℤ[X]) * exAO_rhoY.subst (exAA_catR ℤ[X]) := by
  have hs := exAA_catR_hasSubst ℤ[X]
  have h1 : exAO_rhoY.subst (exAA_catR ℤ[X]) =
      -(PowerSeries.mk fun m ↦ if m = 0 then 0 else exAE_q m).subst (exAA_catR ℤ[X]) := by
    rw [exAO_bk_rhoY_eq, ← PowerSeries.coe_substAlgHom hs, map_neg]
  rw [h1, exAO_bk_Cser_eq]
  linear_combination (exAA_catR ℤ[X] + (1 + exAA_catR ℤ[X]) *
    (PowerSeries.mk fun m ↦ if m = 0 then 0 else exAE_q m).subst (exAA_catR ℤ[X])) *
      exAA_catInvR_mul ℤ[X]

/-- **Density-back, division-free form** (tex 4130-4137):
`(1 + ζ) ρ(y, ζ) = ζ - (1 - ζ) Σ_{n ≥ 1} C_n(y) ξ(ζ)^n`, `ξ(ζ) = ζ/(1+ζ)²`. -/
theorem exAO_density_back_mul :
    (1 + PowerSeries.X) * exAO_rhoY =
      PowerSeries.X - (1 - PowerSeries.X) * exAO_Cser.subst (exAO_xi ℤ[X]) := by
  have hs : PowerSeries.HasSubst (exAO_xi ℤ[X]) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (exAO_xi_constantCoeff ℤ[X])
  have h := congrArg (PowerSeries.substAlgHom hs) exAO_D_transform
  rw [map_mul, map_sub, map_sub, map_mul, map_add, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_comp_subst_apply (exAA_catR_hasSubst ℤ[X]) hs, exAO_cat_subst_xi,
    PowerSeries.X_subst] at h
  linear_combination h

/-- With `C_n = (1-y)^n B_n` (`n ≥ 1`) and `C_0 = 0`:
`Σ_{n ≥ 1} B_n(y) ((1-y) ξ)^n = Σ_n C_n(y) ξ^n` for `ξ = ζ/(1+ζ)²`, as power series in `ζ`. -/
theorem exAO_bk_Bser_subst :
    (PowerSeries.mk fun n ↦ if n = 0 then 0 else exAE_B n).subst
        (PowerSeries.C (1 - X : ℤ[X]) * exAO_xi ℤ[X]) = exAO_Cser.subst (exAO_xi ℤ[X]) := by
  have hg : PowerSeries.constantCoeff (PowerSeries.C (1 - X : ℤ[X]) * exAO_xi ℤ[X]) = 0 := by
    rw [map_mul, exAO_xi_constantCoeff, mul_zero]
  refine PowerSeries.ext fun N ↦ ?_
  rw [exAA_coeff_subst _ _ hg N N le_rfl,
    exAA_coeff_subst _ _ (exAO_xi_constantCoeff ℤ[X]) N N le_rfl]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mul_pow, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, exAO_Cser,
    PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos d with h0 | hd
  · subst h0
    simp [exAO_C_zero]
  · have hd0 : d ≠ 0 := by omega
    simp only [hd0, ↓reduceIte]
    rw [(exAE_height_divisibility d hd).1]
    ring

/-- **The density-back formula (field:density-back)** (paper tex 4130-4137, inventory J133),
as printed: in `(ℤ[y])⟦ζ⟧`,
`ρ(y, ζ) = ζ/(1+ζ) - ((1-ζ)/(1+ζ)) Σ_{n ≥ 1} B_n(y) ((1-y) ζ/(1+ζ)²)^n`.
The sum over `n ≥ 1` is the substitution of the series `(1-y) ζ/(1+ζ)²` (constant coefficient
`0`) into `Σ_{n ≥ 1} B_n(y) T^n`; `1/(1+ζ)` and `1/(1+ζ)²` are the inverses with constant
coefficient `1`. -/
theorem exAO_density_back :
    exAO_rhoY = PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 -
      (1 - PowerSeries.X) * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 *
        (PowerSeries.mk fun n ↦ if n = 0 then 0 else exAE_B n).subst
          (PowerSeries.C (1 - X : ℤ[X]) *
            (PowerSeries.X * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1)) := by
  have hu : (1 + PowerSeries.X : PowerSeries ℤ[X]) *
      PowerSeries.invOfUnit (1 + PowerSeries.X) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  change exAO_rhoY = PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 -
      (1 - PowerSeries.X) * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 *
        (PowerSeries.mk fun n ↦ if n = 0 then 0 else exAE_B n).subst
          (PowerSeries.C (1 - X : ℤ[X]) * exAO_xi ℤ[X])
  rw [exAO_bk_Bser_subst]
  linear_combination (PowerSeries.invOfUnit (1 + PowerSeries.X) 1) * exAO_density_back_mul -
    exAO_rhoY * hu

/-- The coefficient of `ζ^{N+1}` in the division-free density-back formula: with
`ρ_N = [ζ^N] ρ` and `d_N = [ζ^N] Σ_n C_n ξ(ζ)^n`, `ρ_{N+1} + ρ_N = [N = 0] - d_{N+1} + d_N`. -/
theorem exAO_bk_rec (N : ℕ) :
    PowerSeries.coeff (N + 1) exAO_rhoY + PowerSeries.coeff N exAO_rhoY =
      (if N = 0 then 1 else 0) - PowerSeries.coeff (N + 1) (exAO_Cser.subst (exAO_xi ℤ[X])) +
        PowerSeries.coeff N (exAO_Cser.subst (exAO_xi ℤ[X])) := by
  have h := congrArg (PowerSeries.coeff (N + 1)) exAO_density_back_mul
  rw [add_mul, one_mul, sub_mul, one_mul, map_add, map_sub, map_sub,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X] at h
  simp only [Nat.add_eq_right] at h
  linear_combination h

/-- The coefficients of the transformed density in the variable `ζ`:
`[ζ^N] Σ_n C_n ξ(ζ)^n = Σ_{n=1}^{N} C_n · (-1)^{N-n} binom(N+n-1, N-n)`. -/
theorem exAO_bk_coeff_Cser_subst (N : ℕ) :
    PowerSeries.coeff N (exAO_Cser.subst (exAO_xi ℤ[X])) =
      ∑ n ∈ Finset.Icc 1 N,
        exAE_C n * ((-1) ^ (N - n) * (Nat.choose (N + n - 1) (N - n) : ℤ[X])) := by
  rw [exAA_coeff_subst _ _ (exAO_xi_constantCoeff ℤ[X]) N N le_rfl]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact Finset.mem_range.2 (by omega)
  · intro m hm
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [exAO_Cser, exAO_C_zero]
  · intro m hm
    rw [Finset.mem_Icc] at hm
    rw [exAO_coeff_xi_pow ℤ[X] m N hm.1 hm.2, exAO_Cser, PowerSeries.coeff_mk]

/-- The density modulo two against the transformed density: for all `r, N`,
`[y^r] [ζ^N] ρ ≡ [N ≥ 1][r = 0] + [y^r] [ζ^N] Σ_n C_n ξ(ζ)^n (mod 2)` (induction on `N` with
the relation `ρ_{N+1} + ρ_N = [N = 0] - d_{N+1} + d_N`). -/
theorem exAO_bk_rho_two (r N : ℕ) :
    (((PowerSeries.coeff N exAO_rhoY).coeff r : ℤ) : ZMod 2) =
      (if 1 ≤ N ∧ r = 0 then 1 else 0) +
        (((PowerSeries.coeff N (exAO_Cser.subst (exAO_xi ℤ[X]))).coeff r : ℤ) : ZMod 2) := by
  have h2 : (2 : ZMod 2) = 0 := CharTwo.two_eq_zero
  induction N with
  | zero =>
    rw [exAO_rhoY_coeff, exAO_q_zero, exAO_bk_coeff_Cser_subst]
    simp
  | succ N ih =>
    have h := congrArg (fun p : ℤ[X] ↦ ((p.coeff r : ℤ) : ZMod 2)) (exAO_bk_rec N)
    simp only [coeff_add, coeff_sub, Int.cast_add, Int.cast_sub] at h
    have hd : (((if N = 0 then (1 : ℤ[X]) else 0).coeff r : ℤ) : ZMod 2) =
        (if 1 ≤ N + 1 ∧ r = 0 then 1 else 0) + (if 1 ≤ N ∧ r = 0 then 1 else 0) := by
      by_cases hN : N = 0 <;> by_cases hr : r = 0
      · simp [hN, hr]
      · simp [hN, hr, Polynomial.coeff_one]
      · have hN1 : 1 ≤ N := by omega
        simp only [hN, hr, hN1, ↓reduceIte, coeff_zero, Int.cast_zero, Nat.le_add_left,
          and_self]
        exact (CharTwo.add_self_eq_zero (1 : ZMod 2)).symm
      · simp [hN, hr]
    rw [hd] at h
    linear_combination h - ih -
      (((PowerSeries.coeff (N + 1) (exAO_Cser.subst (exAO_xi ℤ[X]))).coeff r : ℤ) : ZMod 2) * h2

/-- **The density modulo two** (the form of (field:density-back) used for the negative half
of Theorem field:affine-dichotomy, tex 4137): for all `r, N`,
`[y^r ζ^N] ρ ≡ [N ≥ 1][r = 0] + Σ_{n=1}^{N} [y^r] C_n · binom(N+n-1, N-n) (mod 2)`
(modulo two `(1-ζ)/(1+ζ) = 1`, `ζ/(1+ζ) = Σ_{N ≥ 1} ζ^N` and
`[ζ^N] ξ^n = binom(N+n-1, N-n)`). -/
theorem exAO_rho_mod_two (r N : ℕ) :
    ((MvPowerSeries.coeff (lowT_mono r N) exAO_rho : ℤ) : ZMod 2) =
      (if 1 ≤ N ∧ r = 0 then 1 else 0) +
        ∑ n ∈ Finset.Icc 1 N, (((exAE_C n).coeff r : ℤ) : ZMod 2) *
          (Nat.choose (N + n - 1) (N - n) : ZMod 2) := by
  rw [← exAO_rhoY_coeff_coeff, exAO_bk_rho_two, exAO_bk_coeff_Cser_subst, finsetSum_coeff,
    Int.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have e : ((-1) ^ (N - n) * (Nat.choose (N + n - 1) (N - n) : ℤ[X])) =
      C ((-1) ^ (N - n) * (Nat.choose (N + n - 1) (N - n) : ℤ)) := by
    simp
  have h1 : (-1 : ZMod 2) = 1 := CharTwo.neg_eq 1
  rw [e, Polynomial.coeff_mul_C, Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, h1, one_pow, one_mul]

end Ising3D
