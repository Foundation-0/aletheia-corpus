import Ising.Shared.Theta.Series.Definitions
import Ising.Shared.Theta.Products.BulkModTwoSeries

/-!
# Stages C1-C2: chain rule, Frobenius and multiplicativity for Hasse derivatives over `F₂`

Stages C1 and C2 of the characteristic-two field theorem (see `ThetaTowerDefs.lean`).

## General commutative rings

* `modTwo_coeff_subst`: for `S(0) = 0`, `[Xⁿ] F(S) = Σ_{d ≤ n} F_d [Xⁿ] Sᵈ` (a finite sum), with
  `modTwo_coeff_pow_of_lt` (`[Xⁿ] Sᵈ = 0` for `n < d`) and `modTwo_coeff_pow_self`
  (`[Xⁿ] Sⁿ = σ₁ⁿ`).
* `modTwoSubstHom S` is the substitution `F ↦ F(S)` as a ring endomorphism of `R⟦X⟧`; it is used
  for `R⟦z⟧` and for `R⟦z⟧⟦t⟧` (over `R⟦z⟧`), which avoids the two different `R⟦z⟧`-algebra
  structures on `R⟦z⟧⟦t⟧`.
* `modTwo_taylor_subst_poly`: for a polynomial `P`,
  `(P ∘ g)(z + t) = Σ_j (∂^{[j]} P ∘ g)(z) (g(z + t) - g(z))^j` (both sides are ring
  homomorphisms in `P` agreeing on constants and on the variable).
* `modTwo_hasse_subst_ring`: the chain rule over any commutative ring, by truncation: the
  coefficient of `z^m` of either side depends only on `f` modulo `X^{m+n}`
  (`modTwo_X_pow_dvd_hasse`, `bulkModTwo_X_pow_dvd_subst`).
* `modTwo_coeff_sq`: in characteristic two `(Σ F_i Xⁱ)² = Σ F_i² X^{2i}`.

## The field with two elements

* `modTwo_hasse_subst` (C1): the chain rule for `modTwoComp`.
* `modTwo_hasse_pow_two_pow` (C2): Hasse derivatives of a `2^e`-th power.
* `modTwo_normTaylor_mul` (C2): multiplicativity of normalised Taylor series.
-/

open PowerSeries

namespace Ising3D

section General

variable {R : Type*} [CommRing R]

/-- For a series `S` without constant term, `Xᵈ ∣ Sᵈ`: the coefficients of `Sᵈ` of index `< d`
vanish. -/
theorem modTwo_coeff_pow_of_lt (S : R⟦X⟧) (hS : constantCoeff S = 0) {n d : ℕ} (h : n < d) :
    coeff n (S ^ d) = 0 := by
  obtain ⟨S', rfl⟩ := PowerSeries.X_dvd_iff.mpr hS
  rw [mul_pow, coeff_X_pow_mul']
  simp only [Nat.not_le.mpr h, ↓reduceIte]

/-- For a series `S = σ₁ X + …` without constant term, `[Xⁿ] Sⁿ = σ₁ⁿ`. -/
theorem modTwo_coeff_pow_self (S : R⟦X⟧) (hS : constantCoeff S = 0) (n : ℕ) :
    coeff n (S ^ n) = coeff 1 S ^ n := by
  obtain ⟨S', rfl⟩ := PowerSeries.X_dvd_iff.mpr hS
  rw [mul_pow, coeff_X_pow_mul', coeff_succ_X_mul]
  simp

/-- **Coefficients of a substitution** as a finite sum: for `S(0) = 0`,
`[Xⁿ] F(S) = Σ_{d ≤ n} F_d [Xⁿ] Sᵈ`. -/
theorem modTwo_coeff_subst (F S : R⟦X⟧) (hS : constantCoeff S = 0) (n : ℕ) :
    coeff n (F.subst S) = ∑ d ∈ Finset.range (n + 1), coeff d F * coeff n (S ^ d) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hS),
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1))]
  · simp only [smul_eq_mul]
  · intro d hd
    rw [Function.mem_support] at hd
    by_contra hlt
    rw [Finset.mem_coe, Finset.mem_range, not_lt] at hlt
    exact hd (by rw [modTwo_coeff_pow_of_lt S hS (by omega), smul_zero])

/-- Hasse derivatives preserve congruences: if `f ≡ f' mod X^{m+n}` then
`∂^{[n]} f ≡ ∂^{[n]} f' mod X^m`. -/
theorem modTwo_X_pow_dvd_hasse (m n : ℕ) (f f' : R⟦X⟧)
    (h : (X : R⟦X⟧) ^ (m + n) ∣ f - f') :
    (X : R⟦X⟧) ^ m ∣ hasseObsDeriv n f - hasseObsDeriv n f' := by
  rw [bulkModTwo_X_pow_dvd_sub_iff] at h ⊢
  intro k hk
  rw [hasseObs_coeff_deriv, hasseObs_coeff_deriv, h (k + n) (by omega)]

/-- The substitution `F ↦ F(S)` of a series `S` without constant term, as a ring endomorphism
of `R⟦X⟧`. -/
noncomputable def modTwoSubstHom (S : R⟦X⟧) (hS : constantCoeff S = 0) : R⟦X⟧ →+* R⟦X⟧ :=
  (substAlgHom (HasSubst.of_constantCoeff_zero' hS) : R⟦X⟧ →ₐ[R] R⟦X⟧).toRingHom

/-- The ring homomorphism `modTwoSubstHom S` is the substitution `F ↦ F(S)`. -/
theorem modTwoSubstHom_apply (S : R⟦X⟧) (hS : constantCoeff S = 0) (F : R⟦X⟧) :
    modTwoSubstHom S hS F = F.subst S := by
  rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' hS)]
  rfl

/-- Substituting `S` into the variable gives `S`. -/
theorem modTwoSubstHom_X (S : R⟦X⟧) (hS : constantCoeff S = 0) :
    modTwoSubstHom S hS X = S := by
  rw [modTwoSubstHom_apply, subst_X (HasSubst.of_constantCoeff_zero' hS)]

/-- Substitution fixes constants. -/
theorem modTwoSubstHom_C (S : R⟦X⟧) (hS : constantCoeff S = 0) (a : R) :
    modTwoSubstHom S hS (C a) = C a :=
  (substAlgHom (HasSubst.of_constantCoeff_zero' hS) : R⟦X⟧ →ₐ[R] R⟦X⟧).commutes a

/-- Coefficients of `F(S)` as a finite sum, for the ring homomorphism `modTwoSubstHom`:
`[Xⁿ] F(S) = Σ_{d ≤ n} F_d [Xⁿ] Sᵈ`. -/
theorem modTwoSubstHom_coeff (S : R⟦X⟧) (hS : constantCoeff S = 0) (F : R⟦X⟧) (n : ℕ) :
    coeff n (modTwoSubstHom S hS F) =
      ∑ d ∈ Finset.range (n + 1), coeff d F * coeff n (S ^ d) := by
  rw [modTwoSubstHom_apply, modTwo_coeff_subst F S hS]

/-- The Taylor increment `g(z+t) - g(z)` has no constant term in `t`. -/
theorem modTwo_taylor_sub_constantCoeff (g : R⟦X⟧) :
    constantCoeff (hasseObsTaylor g - C g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, map_sub, hasseObs_coeff_taylor, hasseObsDeriv_zero,
    coeff_zero_C, sub_self]

/-- Chain rule for the Taylor shift of a composition `P ∘ g`, `P` a polynomial and `g(0) = 0`:
`(P ∘ g)(z+t) = Σ_j (∂^{[j]}P ∘ g)(z) (g(z+t) - g(z))^j` in `R⟦z⟧⟦t⟧`. Both sides are ring
homomorphisms in `P`; they agree on constants and send the variable to `g(z+t)`. -/
theorem modTwo_taylor_subst_poly (g : R⟦X⟧) (hg : constantCoeff g = 0) (P : Polynomial R) :
    hasseObsTaylor (modTwoSubstHom g hg (P : R⟦X⟧)) =
      modTwoSubstHom (hasseObsTaylor g - C g) (modTwo_taylor_sub_constantCoeff g)
        (PowerSeries.map (modTwoSubstHom g hg) (hasseObsTaylor (P : R⟦X⟧))) := by
  have key : (hasseObsTaylor.comp (modTwoSubstHom g hg)).comp
        Polynomial.coeToPowerSeries.ringHom =
      (((modTwoSubstHom (hasseObsTaylor g - C g) (modTwo_taylor_sub_constantCoeff g)).comp
        (PowerSeries.map (modTwoSubstHom g hg))).comp hasseObsTaylor).comp
          Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, modTwoSubstHom_C, hasseObsTaylor_C, PowerSeries.map_C]
    · simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_X, modTwoSubstHom_X, hasseObsTaylor_X, PowerSeries.map_X, map_add,
        PowerSeries.map_C, modTwoSubstHom_C]
      ring
  exact RingHom.congr_fun key P

/-- **Chain rule** for Hasse derivatives over any commutative ring: for `g(0) = 0`,
`∂^{[n]}(f ∘ g) = Σ_{j ≤ n} (∂^{[j]}f ∘ g) · [tⁿ](g(z+t) - g(z))^j`. The coefficient of `z^m`
of either side depends only on `f` modulo `X^{m+n}`, which reduces the claim to the polynomial
case `modTwo_taylor_subst_poly`. -/
theorem modTwo_hasse_subst_ring (f g : R⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    hasseObsDeriv n (f.subst g) =
      ∑ j ∈ Finset.range (n + 1),
        (hasseObsDeriv j f).subst g * coeff n ((hasseObsTaylor g - C g) ^ j) := by
  refine bulkModTwo_eq_of_forall_X_pow_dvd _ _ fun m ↦ ?_
  have hP : (X : R⟦X⟧) ^ (m + n) ∣ f - (trunc (m + n) f : Polynomial R) := by
    rw [bulkModTwo_X_pow_dvd_sub_iff]
    intro k hk
    rw [Polynomial.coeff_coe, coeff_trunc]
    simp only [hk, ↓reduceIte]
  have hpoly : hasseObsDeriv n ((trunc (m + n) f : R⟦X⟧).subst g) =
      ∑ j ∈ Finset.range (n + 1), (hasseObsDeriv j (trunc (m + n) f : R⟦X⟧)).subst g *
        coeff n ((hasseObsTaylor g - C g) ^ j) := by
    have h := congrArg (coeff n) (modTwo_taylor_subst_poly g hg (trunc (m + n) f))
    rw [hasseObs_coeff_taylor, modTwoSubstHom_coeff, modTwoSubstHom_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_map, hasseObs_coeff_taylor, modTwoSubstHom_apply]
  have hL : (X : R⟦X⟧) ^ m ∣ hasseObsDeriv n (f.subst g) -
      hasseObsDeriv n ((trunc (m + n) f : R⟦X⟧).subst g) :=
    modTwo_X_pow_dvd_hasse m n _ _ (bulkModTwo_X_pow_dvd_subst (m + n) g f _ hg hP)
  have hR : (X : R⟦X⟧) ^ m ∣
      ∑ j ∈ Finset.range (n + 1),
          (hasseObsDeriv j f).subst g * coeff n ((hasseObsTaylor g - C g) ^ j) -
        ∑ j ∈ Finset.range (n + 1), (hasseObsDeriv j (trunc (m + n) f : R⟦X⟧)).subst g *
          coeff n ((hasseObsTaylor g - C g) ^ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun j hj ↦ ?_
    rw [← sub_mul]
    refine Dvd.dvd.mul_right (bulkModTwo_X_pow_dvd_subst m g _ _ hg ?_) _
    refine modTwo_X_pow_dvd_hasse m j f _ (dvd_trans (pow_dvd_pow X ?_) hP)
    have := Finset.mem_range.mp hj
    omega
  rw [← hpoly] at hR
  have h := dvd_sub hL hR
  rwa [sub_sub_sub_cancel_right] at h

/-- Coefficients of a square in characteristic two: `(Σ F_i Xⁱ)² = Σ F_i² X^{2i}`. -/
theorem modTwo_coeff_sq [CharP R 2] (F : R⟦X⟧) (i : ℕ) :
    coeff i (F ^ 2) = if 2 ∣ i then coeff (i / 2) F ^ 2 else 0 := by
  have hexp : ExpChar R 2 := ExpChar.prime Nat.prime_two
  have h := map_frobenius_expand (R := R) 2 two_ne_zero (f := F)
  rw [← h, coeff_map, coeff_expand]
  split_ifs with hd
  · rw [frobenius_def]
  · rw [map_zero]

end General

/-- **Chain rule** (Faà di Bruno form for Hasse derivatives): for `g(0) = 0`,
`∂^{[n]}(f ∘ g) = Σ_{j ≤ n} (∂^{[j]}f ∘ g) · [tⁿ](g(z+t) - g(z))^j`. -/
theorem modTwo_hasse_subst (f g : (ZMod 2)⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    hasseObsDeriv n (modTwoComp f g) =
      ∑ j ∈ Finset.range (n + 1),
        modTwoComp (hasseObsDeriv j f) g * coeff n ((hasseObsTaylor g - C g) ^ j) :=
  modTwo_hasse_subst_ring f g hg n

/-- **Frobenius and Hasse derivatives**:
`∂^{[j]}(f^{2^e}) = (∂^{[j/2^e]} f)^{2^e}` if `2^e ∣ j`, and `0` otherwise. -/
theorem modTwo_hasse_pow_two_pow (f : (ZMod 2)⟦X⟧) (e j : ℕ) :
    hasseObsDeriv j (f ^ 2 ^ e) =
      if 2 ^ e ∣ j then hasseObsDeriv (j / 2 ^ e) f ^ 2 ^ e else 0 := by
  have hchar : CharP ((ZMod 2)⟦X⟧) 2 := bulkModTwo_charP
  have h := map_iterateFrobenius_expand (R := (ZMod 2)⟦X⟧) 2 two_ne_zero (hasseObsTaylor f) e
  rw [← hasseObs_coeff_taylor, map_pow, ← h, coeff_map, coeff_expand]
  split_ifs with hd
  · rw [hasseObs_coeff_taylor, iterateFrobenius_def]
  · rw [map_zero]

/-- Normalised Taylor series are multiplicative (Leibniz rule `hasseObsDeriv_mul`). -/
theorem modTwo_normTaylor_mul (f g : (ZMod 2)⟦X⟧) (hf : constantCoeff f ≠ 0)
    (hg : constantCoeff g ≠ 0) :
    modTwoNormTaylor (f * g) = modTwoNormTaylor f * modTwoNormTaylor g := by
  have hne : ∀ h : (ZMod 2)⟦X⟧, constantCoeff h ≠ 0 → (h : LaurentSeries (ZMod 2)) ≠ 0 := by
    intro h hh h0
    have h1 : h = 0 := HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
    exact hh (by rw [h1, map_zero])
  have hfg := mul_ne_zero (hne f hf) (hne g hg)
  refine PowerSeries.ext fun n ↦ ?_
  simp only [modTwoNormTaylor, coeff_mk, coeff_mul, modTwoJet]
  rw [hasseObsDeriv_mul, map_sum, map_mul, div_eq_iff hfg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [map_mul, div_mul_div_comm, div_mul_cancel₀ _ hfg]

end Ising3D
