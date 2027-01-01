import Ising.PaperII.Arithmetic.CyclotomicNorms.Log

set_option autoImplicit false

/-!
# Paper II, stage P2B: the product over the rotations of `t` (formal part of `thm:cyclo`)

Source: `sections/03-galois-construction.tex`, l.377-464 (Theorem `thm:cyclo`, its proof and
the paragraphs after it) and `appendices/A-finite-lattice.tex`, l.26-44 (Corollary `cor:Hrec`)
of the paper in `IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

This file contains the part of Theorem `thm:cyclo` that does not use field extensions. The
product `∏_{j<m} Q(ζ_m^j t)` of (eq:allroots) is

* `p2B_rotProd Q ζ m`, when the ring contains a primitive `m`-th root of unity `ζ`;
* `p2B_normPoly Q m`, the resultant in `x` of `x^m - t^m` and `Q(x)`, over any commutative ring.

Main statements, for a domain `R` of characteristic zero, `Q ∈ R[t]` with `Q(0) = 1`, `m ≥ 1`:

* `p2B_normPoly_eq_rotProd`, `p2B_normPoly_eval₂`: the two descriptions agree, also after a
  ring map into a domain with a primitive `m`-th root of unity;
* `p2B_normPoly_map`: compatibility with ring maps (hence with the evaluation `y ↦ M`);
* `p2B_H_normPoly`: `D 𝒞_m/𝒞_m = m Σ_r H_{rm}[Q] t^{rm}` (display after (eq:allroots));
* `p2B_normPoly_log`: `log 𝒞_m[Q] = Σ_{r ≥ 1} H_{rm}[Q]/r · t^{rm}` (eq:cyclo, first part);
* `p2B_normPoly_coeff`: `H_m[Q] = [t^m] 𝒞_m[Q]` (eq:cyclo, boxed);
* `p2B_normPoly_expand`, `p2B_normPoly_low`: `𝒞_m[Q] ∈ R[t^m]` and
  `𝒞_m[Q] = 1 + H_m[Q] t^m + O(t^{2m})`;
* `p2B_truncated_product`: the truncated product formula for `H_m[Q]`;
* `p2B_Hrec`: Corollary `cor:Hrec`, the logarithmic recursion.

`thm:cyclo` itself (with the norms over the cyclotomic extensions of `E(t)`) is in
`P2BCyclo.lean`, which identifies the paper's `𝒞_m[Q]` with `p2B_normPoly Q m`.
-/

open Polynomial

namespace Ising3D

section rotProd

variable {R : Type*} [CommRing R]

/-- The product `∏_{j<m} Q(ζ^j t)` has constant term one if `Q` has
("Since `𝒞_m[Q](0, y) = 1`"). -/
theorem p2B_rotProd_coeff_zero (Q : R[X]) (hQ : Q.coeff 0 = 1) (ζ : R) (m : ℕ) :
    (p2B_rotProd Q ζ m).coeff 0 = 1 := by
  rw [p2B_rotProd, coeff_zero_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [comp_C_mul_X_coeff, hQ, pow_zero, mul_one]

/-- The product over the rotations is compatible with ring maps. -/
theorem p2B_rotProd_map {S : Type*} [CommRing S] (φ : R →+* S) (Q : R[X]) (ζ : R) (m : ℕ) :
    (p2B_rotProd Q ζ m).map φ = p2B_rotProd (Q.map φ) (φ ζ) m := by
  simp [p2B_rotProd, Polynomial.map_prod, Polynomial.map_comp]

/-- "Replacing `t` by `ζ_m t` permutes the factors cyclically": for `ζ^m = 1` the product
`∏_{j<m} Q(ζ^j t)` is invariant under `t ↦ ζ t`. -/
theorem p2B_rotProd_comp (Q : R[X]) (ζ : R) (m : ℕ) (hζ : ζ ^ m = 1) :
    (p2B_rotProd Q ζ m).comp (C ζ * X) = p2B_rotProd Q ζ m := by
  have hstep : ∀ j : ℕ, (Q.comp (C (ζ ^ j) * X)).comp (C ζ * X) = Q.comp (C (ζ ^ (j + 1)) * X) := by
    intro j
    rw [comp_assoc]
    congr 1
    rw [mul_comp, C_comp, X_comp, pow_succ, C_mul, mul_assoc]
  rw [p2B_rotProd, prod_comp, Finset.prod_congr rfl fun j _ ↦ hstep j]
  rcases m with _ | k
  · simp
  · rw [Finset.prod_range_succ, Finset.prod_range_succ' (fun j ↦ Q.comp (C (ζ ^ j) * X)), hζ,
      pow_zero]

/-- For `m = 1` the product is `Q` itself ("the divisor `d = 1` contributes `Q(t, y)`,
including when `m = 1`"). -/
theorem p2B_rotProd_one (Q : R[X]) (ζ : R) : p2B_rotProd Q ζ 1 = Q := by
  simp [p2B_rotProd]

end rotProd

section normPoly

variable {R : Type*} [CommRing R]

/-- The resultant description of `∏_{j<m} Q(ζ_m^j t)` is compatible with ring maps, for
`m ≥ 1`. -/
theorem p2B_normPoly_map {S : Type*} [CommRing S] (φ : R →+* S) (Q : R[X]) (m : ℕ)
    (hm : 0 < m) : (p2B_normPoly Q m).map φ = p2B_normPoly (Q.map φ) m := by
  have hc : (X ^ m - C (X ^ m) : S[X][X]).coeff m = 1 := by
    rw [coeff_sub, coeff_X_pow, coeff_C]
    simp [hm.ne']
  have hdeg : (Q.map φ).natDegree ≤ Q.natDegree := natDegree_map_le
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdeg
  have hg : ((Q.map φ).map (C : S →+* S[X])).natDegree ≤ (Q.map φ).natDegree := natDegree_map_le
  have h1 := resultant_add_right_deg (X ^ m - C (X ^ m) : S[X][X]) ((Q.map φ).map C) m
    (Q.map φ).natDegree k hg
  rw [hc, one_pow, one_mul, ← hk] at h1
  have hf : (X ^ m - C (X ^ m) : R[X][X]).map (mapRingHom φ) = X ^ m - C (X ^ m) := by
    simp
  have hgm : (Q.map (C : R →+* R[X])).map (mapRingHom φ) = (Q.map φ).map C := by
    rw [map_map, map_map, mapRingHom_comp_C]
  have h2 : (p2B_normPoly Q m).map φ =
      resultant ((X ^ m - C (X ^ m) : R[X][X]).map (mapRingHom φ))
        ((Q.map (C : R →+* R[X])).map (mapRingHom φ)) m Q.natDegree := by
    rw [resultant_map_map]
    rfl
  rw [h2, hf, hgm, h1]
  rfl

/-- **(eq:allroots), in any domain.** If `ψ : R → M` is a ring map into a domain, `ζ ∈ M` a
primitive `m`-th root of unity and `τ ∈ M`, then the image of `p2B_normPoly Q m` under
`t ↦ τ` is `∏_{j<m} Q(ζ^j τ)`. -/
theorem p2B_normPoly_eval₂ {M : Type*} [CommRing M] [IsDomain M] (ψ : R →+* M) (Q : R[X])
    (m : ℕ) (hm : 0 < m) {ζ : M} (hζ : IsPrimitiveRoot ζ m) (τ : M) :
    (p2B_normPoly Q m).eval₂ ψ τ = ∏ j ∈ Finset.range m, Q.eval₂ ψ (ζ ^ j * τ) := by
  have hf : (X ^ m - C (X ^ m) : R[X][X]).map (eval₂RingHom ψ τ) = X ^ m - C (τ ^ m) := by
    simp
  have hgm : (Q.map (C : R →+* R[X])).map (eval₂RingHom ψ τ) = Q.map ψ := by
    rw [map_map]
    congr 1
    ext x
    simp
  have hdeg : (Q.map ψ).natDegree ≤ Q.natDegree := natDegree_map_le
  have hprod := X_pow_sub_C_eq_prod hζ hm (rfl : τ ^ m = τ ^ m)
  have hnd : (∏ i ∈ Finset.range m, (X - C (ζ ^ i * τ))).natDegree = m := by
    rw [← hprod, natDegree_X_pow_sub_C]
  have hlc : ∏ i ∈ Finset.range m, (X - C (ζ ^ i * τ)).leadingCoeff ≠ 0 := by
    rw [Finset.prod_congr rfl fun i _ ↦ leadingCoeff_X_sub_C (ζ ^ i * τ), Finset.prod_const_one]
    exact one_ne_zero
  have h1 := resultant_prod_left (Finset.range m) (fun i ↦ X - C (ζ ^ i * τ)) (Q.map ψ)
    Q.natDegree hlc hdeg
  rw [hnd, ← hprod] at h1
  rw [← coe_eval₂RingHom, p2B_normPoly, ← resultant_map_map, hf, hgm, h1]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hdeg, eval_map]

/-- **(eq:allroots), polynomial form.** Over a domain containing a primitive `m`-th root of
unity `ζ`, `p2B_normPoly Q m = ∏_{j<m} Q(ζ^j t)`. -/
theorem p2B_normPoly_eq_rotProd [IsDomain R] (Q : R[X]) (m : ℕ) (hm : 0 < m) {ζ : R}
    (hζ : IsPrimitiveRoot ζ m) : p2B_normPoly Q m = p2B_rotProd Q ζ m := by
  have h := p2B_normPoly_eval₂ (C : R →+* R[X]) Q m hm
    (hζ.map_of_injective (C_injective (R := R))) X
  rw [eval₂_C_X] at h
  rw [h, p2B_rotProd]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [comp, C_pow]

/-- For `m = 1` the product is `Q` ("the divisor `d = 1` contributes `Q(t, y)`, including when
`m = 1`"). -/
theorem p2B_normPoly_one (Q : R[X]) : p2B_normPoly Q 1 = Q := by
  have hdeg : (Q.map (C : R →+* R[X])).natDegree ≤ Q.natDegree := natDegree_map_le
  have h := resultant_X_sub_C_left (Q.map (C : R →+* R[X])) Q.natDegree (X : R[X]) hdeg
  rw [p2B_normPoly, pow_one, pow_one, h, eval_map, eval₂_C_X]

variable [IsDomain R] [CharZero R]

/-- A domain of characteristic zero embeds in a field `M` containing a primitive `m`-th root
of unity `ζ`, and there the resultant `p2B_normPoly Q m` becomes the product
`∏_{j<m} Q(ζ^j t)`. -/
theorem p2B_normPoly_embed.{u} (R : Type u) [CommRing R] [IsDomain R] [CharZero R] (m : ℕ)
    (hm : 0 < m) :
    ∃ (M : Type u) (_ : Field M) (φ : R →+* M) (ζ : M), Function.Injective φ ∧
      IsPrimitiveRoot ζ m ∧ ∀ Q : R[X], (p2B_normPoly Q m).map φ = p2B_rotProd (Q.map φ) ζ m := by
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨CyclotomicField m (FractionRing R), inferInstance,
    (algebraMap (FractionRing R) (CyclotomicField m (FractionRing R))).comp
      (algebraMap R (FractionRing R)),
    IsCyclotomicExtension.zeta m (FractionRing R) (CyclotomicField m (FractionRing R)),
    (algebraMap (FractionRing R) (CyclotomicField m (FractionRing R))).injective.comp
      (IsFractionRing.injective R (FractionRing R)),
    IsCyclotomicExtension.zeta_spec m (FractionRing R) (CyclotomicField m (FractionRing R)),
    fun Q ↦ ?_⟩
  rw [p2B_normPoly_map _ Q m hm]
  exact p2B_normPoly_eq_rotProd _ m hm
    (IsCyclotomicExtension.zeta_spec m (FractionRing R) (CyclotomicField m (FractionRing R)))

/-- `𝒞_m[Q](0, y) = 1`. -/
theorem p2B_normPoly_coeff_zero (Q : R[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m) :
    (p2B_normPoly Q m).coeff 0 = 1 := by
  obtain ⟨M, _, φ, ζ, hφ, hζ, h⟩ := p2B_normPoly_embed R m hm
  apply hφ
  rw [← coeff_map, h, p2B_rotProd_coeff_zero _ (by rw [coeff_map, hQ, map_one]), map_one]

/-- **Display after (eq:allroots).** `D 𝒞_m[Q]/𝒞_m[Q] = Σ_s H_s[Q] t^s Σ_{j<m} ζ_m^{js}
= m Σ_{r ≥ 1} H_{rm}[Q] t^{rm}`: the coefficient of `t^n` is `m H_n[Q]` if `m ∣ n` and `0`
otherwise. -/
theorem p2B_H_normPoly (Q : R[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m) (n : ℕ) :
    p2B_H (p2B_normPoly Q m) n = if m ∣ n then (m : R) * p2B_H Q n else 0 := by
  obtain ⟨M, _, φ, ζ, hφ, hζ, h⟩ := p2B_normPoly_embed R m hm
  apply hφ
  have hQ' : (Q.map φ).coeff 0 = 1 := by rw [coeff_map, hQ, map_one]
  have h0 := p2B_normPoly_coeff_zero Q hQ m hm
  have hsum : p2B_H (p2B_rotProd (Q.map φ) ζ m) n =
      ∑ j ∈ Finset.range m, p2B_H ((Q.map φ).comp (C (ζ ^ j) * X)) n := by
    rw [p2B_H, p2B_rotProd, p2B_logDer_prod _ _ (fun j _ ↦ by
      rw [comp_C_mul_X_coeff, hQ', pow_zero, mul_one]), map_sum]
    rfl
  have hgeo : ∑ j ∈ Finset.range m, (ζ ^ j) ^ n = if m ∣ n then (m : M) else 0 := by
    have hrw : ∀ j : ℕ, (ζ ^ j) ^ n = (ζ ^ n) ^ j := fun j ↦ by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j _ ↦ hrw j]
    by_cases hd : m ∣ n
    · simp only [hd, ↓reduceIte]
      rw [(hζ.pow_eq_one_iff_dvd n).mpr hd]
      simp
    · simp only [hd, ↓reduceIte]
      have hne : ζ ^ n ≠ 1 := fun h1 ↦ hd ((hζ.pow_eq_one_iff_dvd n).mp h1)
      have hg := geom_sum_mul (ζ ^ n) m
      rw [← pow_mul, mul_comm n m, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at hg
      rcases mul_eq_zero.mp hg with h2 | h2
      · exact h2
      · exact absurd (sub_eq_zero.mp h2) hne
  rw [← p2B_H_map φ _ h0, h, hsum,
    Finset.sum_congr rfl fun j _ ↦ p2B_H_comp_C_mul_X (Q.map φ) hQ' (ζ ^ j) n, ← Finset.sum_mul,
    p2B_H_map φ Q hQ, hgeo]
  by_cases hd : m ∣ n
  · simp only [hd, ↓reduceIte, map_mul, map_natCast]
  · simp only [hd, ↓reduceIte, zero_mul, map_zero]

/-- `𝒞_m[Q]` contains only powers of `t^m`: the coefficient of `t^n` vanishes unless
`m ∣ n`. -/
theorem p2B_normPoly_coeff_of_not_dvd (Q : R[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m)
    (n : ℕ) (hn : ¬m ∣ n) : (p2B_normPoly Q m).coeff n = 0 := by
  have h0 := p2B_normPoly_coeff_zero Q hQ m hm
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hnew := p2B_newton (p2B_normPoly Q m) h0 n
    rw [p2B_H_normPoly Q hQ m hm n] at hnew
    simp only [hn, ↓reduceIte, zero_add] at hnew
    have hsum : ∑ j ∈ Finset.Ico 1 n,
        (p2B_normPoly Q m).coeff j * p2B_H (p2B_normPoly Q m) (n - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      by_cases hd : m ∣ j
      · have hnd : ¬m ∣ n - j := fun h ↦ hn (by
          have h3 := Nat.dvd_add h hd
          rwa [Nat.sub_add_cancel hj.2.le] at h3)
        rw [p2B_H_normPoly Q hQ m hm]
        simp only [hnd, ↓reduceIte, mul_zero]
      · rw [ih j hj.2 hd, zero_mul]
    rw [hsum] at hnew
    have hn0 : (n : R) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      rintro rfl
      exact hn (dvd_zero m)
    exact (mul_eq_zero.mp hnew).resolve_left hn0

/-- **`𝒞_m[Q] ∈ R[t^m]`** (integrality paragraph of §3.2, for the coefficient ring `R` of
`Q`). -/
theorem p2B_normPoly_expand (Q : R[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m) :
    ∃ P : R[X], p2B_normPoly Q m = expand R m P := by
  refine ⟨contract m (p2B_normPoly Q m), ?_⟩
  ext n
  rw [coeff_expand hm, coeff_contract hm.ne']
  by_cases hd : m ∣ n
  · simp only [hd, ↓reduceIte]
    rw [Nat.div_mul_cancel hd]
  · simp only [hd, ↓reduceIte]
    exact p2B_normPoly_coeff_of_not_dvd Q hQ m hm n hd

/-- **(eq:cyclo), boxed identity, formal part.** `H_m[Q] = [t^m] 𝒞_m[Q]` for `m ≥ 1`. -/
theorem p2B_normPoly_coeff (Q : R[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m) :
    (p2B_normPoly Q m).coeff m = p2B_H Q m := by
  have h0 := p2B_normPoly_coeff_zero Q hQ m hm
  have hnew := p2B_newton (p2B_normPoly Q m) h0 m
  rw [p2B_H_normPoly Q hQ m hm m] at hnew
  simp only [dvd_refl, ↓reduceIte] at hnew
  have hsum : ∑ j ∈ Finset.Ico 1 m,
      (p2B_normPoly Q m).coeff j * p2B_H (p2B_normPoly Q m) (m - j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [p2B_normPoly_coeff_of_not_dvd Q hQ m hm j (Nat.not_dvd_of_pos_of_lt hj.1 hj.2),
      zero_mul]
  rw [hsum, add_zero] at hnew
  have hm0 : (m : R) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact mul_left_cancel₀ hm0 hnew

/-- **End of the proof of `thm:cyclo`.** `𝒞_m[Q] = 1 + H_m[Q] t^m + O(t^{2m})`. -/
theorem p2B_normPoly_low (Q : R[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m) :
    ∃ P : R[X], p2B_normPoly Q m = 1 + C (p2B_H Q m) * X ^ m + X ^ (2 * m) * P := by
  obtain ⟨P, hP⟩ := p2B_normPoly_expand Q hQ m hm
  have hc0 : P.coeff 0 = 1 := by
    have h := p2B_normPoly_coeff_zero Q hQ m hm
    rw [hP, coeff_expand hm] at h
    simpa using h
  have hc1 : P.coeff 1 = p2B_H Q m := by
    have h := p2B_normPoly_coeff Q hQ m hm
    rw [hP, coeff_expand hm] at h
    simpa [Nat.div_self hm] using h
  refine ⟨expand R m P.divX.divX, ?_⟩
  have hP2 : P = 1 + C (P.coeff 1) * X + X ^ 2 * P.divX.divX := by
    have h1 := divX_mul_X_add P
    have h2 := divX_mul_X_add P.divX
    rw [coeff_divX, zero_add] at h2
    rw [hc0] at h1
    calc P = P.divX * X + C 1 := h1.symm
      _ = (P.divX.divX * X + C (P.coeff 1)) * X + C 1 := by rw [h2]
      _ = 1 + C (P.coeff 1) * X + X ^ 2 * P.divX.divX := by
        rw [C_1]
        ring
  rw [hP]
  conv_lhs => rw [hP2]
  rw [hc1]
  simp only [map_add, map_one, map_mul, expand_C, expand_X, map_pow]
  rw [← pow_mul, mul_comm m 2]

/-- **Truncated product (display after the proof of `thm:cyclo`).** With `Q_s = [t^s] Q`
(zero above the degree) and `ζ` a primitive `m`-th root of unity,
`H_m[Q] = [t^m] ∏_{j<m} (Σ_{s=0}^{m} Q_s ζ^{js} t^s)`. No relation between `m` and the degree
of `Q` is assumed (the formula "also applies when `m > V`"). -/
theorem p2B_truncated_product (Q : R[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m) {ζ : R}
    (hζ : IsPrimitiveRoot ζ m) :
    p2B_H Q m = (∏ j ∈ Finset.range m,
      ∑ s ∈ Finset.range (m + 1), C (Q.coeff s * ζ ^ (j * s)) * X ^ s).coeff m := by
  rw [← p2B_normPoly_coeff Q hQ m hm, p2B_normPoly_eq_rotProd Q m hm hζ, p2B_rotProd]
  have hfg : ∀ j : ℕ, Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (m + 1)})
      (Q.comp (C (ζ ^ j) * X)) = Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (m + 1)})
        (∑ s ∈ Finset.range (m + 1), C (Q.coeff s * ζ ^ (j * s)) * X ^ s) := by
    intro j
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, comp_C_mul_X_coeff, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, hd, ↓reduceIte]
    rw [pow_mul, sub_self]
  have hprod : Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (m + 1)})
      (∏ j ∈ Finset.range m, Q.comp (C (ζ ^ j) * X)) =
      Ideal.Quotient.mk (Ideal.span {(X : R[X]) ^ (m + 1)}) (∏ j ∈ Finset.range m,
        ∑ s ∈ Finset.range (m + 1), C (Q.coeff s * ζ ^ (j * s)) * X ^ s) := by
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ hfg j
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff] at hprod
  have h := hprod m (Nat.lt_succ_self m)
  rw [coeff_sub, sub_eq_zero] at h
  exact h

/-- **Corollary `cor:Hrec` (logarithmic recursion), formal part.** For `Q = Σ_j Q_j t^j` with
`Q_0 = 1`, `[t^m] 𝒞_m[Q] = m Q_m - Σ_{j=1}^{m-1} Q_j [t^{m-j}] 𝒞_{m-j}[Q]`. -/
theorem p2B_Hrec (Q : R[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 0 < m) :
    (p2B_normPoly Q m).coeff m = (m : R) * Q.coeff m -
      ∑ j ∈ Finset.Ico 1 m, Q.coeff j * (p2B_normPoly Q (m - j)).coeff (m - j) := by
  rw [p2B_normPoly_coeff Q hQ m hm, p2B_H_rec Q hQ m]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  rw [p2B_normPoly_coeff Q hQ (m - j) (by omega)]

end normPoly

/-- **(eq:cyclo), first identity, formal part.** Over a field of characteristic zero,
`log 𝒞_m[Q] = Σ_{r ≥ 1} H_{rm}[Q]/r · t^{rm}`: the coefficient of `t^n` is `H_n[Q]/(n/m)` if
`m ∣ n` and `0` otherwise (in particular for `n = 0`). -/
theorem p2B_normPoly_log {F : Type*} [Field F] [CharZero F] (Q : F[X]) (hQ : Q.coeff 0 = 1)
    (m : ℕ) (hm : 0 < m) :
    PowerSeries.logOf ((p2B_normPoly Q m : F[X]) : PowerSeries F) =
      PowerSeries.mk fun n ↦ if m ∣ n then (((n / m : ℕ) : ℚ)⁻¹) • p2B_H Q n else 0 := by
  rw [p2B_log_eq _ (p2B_normPoly_coeff_zero Q hQ m hm)]
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, p2B_H_normPoly Q hQ m hm n]
  by_cases hd : m ∣ n
  · simp only [hd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left k hm]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have h1 : (m : F) * p2B_H Q (m * k) = (m : ℚ) • p2B_H Q (m * k) := by
        rw [Algebra.smul_def, map_natCast]
      rw [h1, smul_smul]
      congr 1
      have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      push_cast
      field_simp
  · simp only [hd, ↓reduceIte, smul_zero]

end Ising3D
