import Ising.PaperII.Arithmetic.CyclotomicNorms.Int

set_option autoImplicit false

/-!
# Paper II, stage P2L: specialisation of the cyclotomic norms (eq:reconstruction-norm)

Source: `appendices/B-integer-reconstruction.tex`, proof of Theorem `thm:main` (l.437-451), of the
paper in `IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

For `Q ∈ ℤ[t, y]` (an element of `(ℤ[X])[X]`, `t` the outer variable) and `d ≥ 1` the norm
`Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t, y)`, `E = ℚ(y)`, is the image of a polynomial of `ℤ[y][t]`; setting
`y = M` in that polynomial gives `∏_{j ∈ (ℤ/d)^×} Q(ζ_d^j t, M) = Nm_{ℚ(t)(ζ_d)/ℚ(t)} Q(ζ_d t, M)`.

* `p2L_normFactor Q d`: the product `∏_μ Q(μ t)` over the primitive `d`-th roots of unity, without
  roots of unity: the resultant in `x` of `t^{φ(d)} Φ_d(x/t)` and `Q(x)`, over any commutative ring;
* `p2L_normFactor_map`, `p2L_normFactor_eval₂`, `p2L_normFactor_evalRot`: compatibility with ring
  maps and its value in a domain (an extension of `E(t)`) with a primitive `d`-th root of unity;
* `p2L_cycFactor_eq_normFactor`: it is the field norm of stage P2B when `Φ_d` is irreducible;
* `p2L_spec Q M = Q(t, M) ∈ ℚ[t]`;
* `p2L_reconstruction_norm` (eq:reconstruction-norm), `p2L_reconstruction_coeff` ("setting `y = M`
  commutes both with their multiplication and with extraction of the coefficient of `t^m`"), with
  `p2L_normPoly_eq_prod` (the product over `d ∣ m` of the factors is `𝒞_m[Q]`);
* `p2L_eval_H`: `H_m[Q](M) = [t^m] 𝒞_m[Q](t, M)` with the norms over `ℚ(t)`.
-/

open Polynomial

namespace Ising3D

/-- The product `∏_μ Q(μ t)` over the primitive `d`-th roots of unity `μ`, written without roots
of unity: the resultant in `x` of `t^{φ(d)} Φ_d(x/t)` (the polynomial `Φ_d` with its roots
multiplied by `t`) and `Q(x)`, a polynomial in `t` over the ring of coefficients of `Q`. -/
noncomputable def p2L_normFactor {R : Type*} [CommRing R] (Q : R[X]) (d : ℕ) : R[X] :=
  resultant (scaleRoots (cyclotomic d R[X]) (X : R[X])) (Q.map C) d.totient Q.natDegree

/-- `Q(t, M) ∈ ℚ[t]` for `Q ∈ ℤ[t, y]` and an integer `M`. -/
noncomputable def p2L_spec (Q : (ℤ[X])[X]) (M : ℤ) : ℚ[X] :=
  (Q.map (evalRingHom M)).map (Int.castRingHom ℚ)

/-- `p2L_normFactor` is compatible with ring maps. -/
theorem p2L_normFactor_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S)
    (Q : R[X]) (d : ℕ) : (p2L_normFactor Q d).map φ = p2L_normFactor (Q.map φ) d := by
  have hc : (scaleRoots (cyclotomic d S[X]) (X : S[X])).coeff d.totient = 1 := by
    rw [← natDegree_cyclotomic d S[X], coeff_scaleRoots_natDegree]
    exact cyclotomic.monic d S[X]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_map_le : (Q.map φ).natDegree ≤ Q.natDegree)
  have hg : ((Q.map φ).map (C : S →+* S[X])).natDegree ≤ (Q.map φ).natDegree := natDegree_map_le
  have h1 := resultant_add_right_deg (scaleRoots (cyclotomic d S[X]) (X : S[X]))
    ((Q.map φ).map C) d.totient (Q.map φ).natDegree k hg
  rw [hc, one_pow, one_mul, ← hk] at h1
  have hR : Nontrivial R := φ.domain_nontrivial
  have hf : (scaleRoots (cyclotomic d R[X]) (X : R[X])).map (mapRingHom φ) =
      scaleRoots (cyclotomic d S[X]) (X : S[X]) := by
    rw [map_scaleRoots _ _ _ (by rw [cyclotomic.monic d R[X], map_one]; exact one_ne_zero),
      map_cyclotomic, coe_mapRingHom, map_X]
  have hgm : (Q.map (C : R →+* R[X])).map (mapRingHom φ) = (Q.map φ).map C := by
    rw [map_map, map_map, mapRingHom_comp_C]
  have h2 : (p2L_normFactor Q d).map φ =
      resultant ((scaleRoots (cyclotomic d R[X]) (X : R[X])).map (mapRingHom φ))
        ((Q.map (C : R →+* R[X])).map (mapRingHom φ)) d.totient Q.natDegree := by
    rw [resultant_map_map]
    rfl
  rw [h2, hf, hgm, h1]
  rfl

/-- In a domain `M` with a primitive `d`-th root of unity, the value of `p2L_normFactor Q d` at
`t = τ` is `∏_μ Q(μ τ)`, `μ` running over the primitive `d`-th roots of unity of `M`. -/
theorem p2L_normFactor_eval₂ {R M : Type*} [CommRing R] [CommRing M] [IsDomain M] (ψ : R →+* M)
    (Q : R[X]) (d : ℕ) {ζ : M} (hζ : IsPrimitiveRoot ζ d) (τ : M) :
    (p2L_normFactor Q d).eval₂ ψ τ = ∏ μ ∈ primitiveRoots d M, Q.eval₂ ψ (μ * τ) := by
  classical
  have hR : Nontrivial R := ψ.domain_nontrivial
  have hf : (scaleRoots (cyclotomic d R[X]) (X : R[X])).map (eval₂RingHom ψ τ) =
      ∏ μ ∈ primitiveRoots d M, (X - C (μ * τ)) := by
    rw [map_scaleRoots _ _ _ (by rw [cyclotomic.monic d R[X], map_one]; exact one_ne_zero),
      map_cyclotomic, coe_eval₂RingHom, eval₂_X, cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
    have hprod : ∀ s : Finset M, scaleRoots (∏ μ ∈ s, (X - C μ)) τ = ∏ μ ∈ s, (X - C (μ * τ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_scaleRoots_of_noZeroDivisors, ih,
          X_sub_C_scaleRoots]
    exact hprod _
  have hgm : (Q.map (C : R →+* R[X])).map (eval₂RingHom ψ τ) = Q.map ψ := by
    rw [map_map]
    congr 1
    ext x
    simp
  have hdeg : (Q.map ψ).natDegree ≤ Q.natDegree := natDegree_map_le
  have hnd : (∏ μ ∈ primitiveRoots d M, (X - C (μ * τ))).natDegree = d.totient := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hζ.card_primitiveRoots]
  have hlc : ∏ μ ∈ primitiveRoots d M, (X - C (μ * τ)).leadingCoeff ≠ 0 := by
    rw [Finset.prod_congr rfl fun i _ ↦ leadingCoeff_X_sub_C (i * τ), Finset.prod_const_one]
    exact one_ne_zero
  have h1 := resultant_prod_left (primitiveRoots d M) (fun μ ↦ X - C (μ * τ)) (Q.map ψ)
    Q.natDegree hlc hdeg
  rw [hnd] at h1
  rw [← coe_eval₂RingHom, p2L_normFactor, ← resultant_map_map, hf, hgm, h1]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hdeg, eval_map]

/-- In an extension `F` of `E(t)` with a primitive `d`-th root of unity, the image of
`p2L_normFactor Q d ∈ E[t]` is `∏_μ Q(μ t)` over the primitive `d`-th roots of unity `μ`. -/
theorem p2L_normFactor_evalRot {E : Type*} [Field E] (Q : E[X]) (d : ℕ) {F : Type*} [Field F]
    [Algebra (RatFunc E) F] {ζ : F} (hζ : IsPrimitiveRoot ζ d) :
    algebraMap (RatFunc E) F (algebraMap E[X] (RatFunc E) (p2L_normFactor Q d)) =
      ∏ μ ∈ primitiveRoots d F, p2B_evalRot Q μ := by
  have h := p2L_normFactor_eval₂ ((algebraMap (RatFunc E) F).comp (algebraMap E (RatFunc E))) Q d
    hζ (algebraMap (RatFunc E) F RatFunc.X)
  rw [← RatFunc.aeval_X_left_eq_algebraMap, aeval_def, hom_eval₂, h]
  rfl

/-- The field norm `Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t)` is the image in `E(t)` of the polynomial
`p2L_normFactor Q d ∈ E[t]`, if `Φ_d` is irreducible over `E(t)`. -/
theorem p2L_cycFactor_eq_normFactor (E : Type*) [Field E] [CharZero E] (Q : E[X]) (d : ℕ)
    (hd : 0 < d) (hirr : Irreducible (cyclotomic d (RatFunc E))) :
    p2B_cycFactor E Q d = algebraMap E[X] (RatFunc E) (p2L_normFactor Q d) := by
  have hne : NeZero d := ⟨hd.ne'⟩
  have hζ := IsCyclotomicExtension.zeta_spec d (RatFunc E) (CyclotomicField d (RatFunc E))
  apply (algebraMap (RatFunc E) (CyclotomicField d (RatFunc E))).injective
  rw [← p2B_cycFactor_eq hirr hζ Q, p2B_cycFactor_conj hirr hζ Q,
    p2B_prod_units hζ fun η ↦ p2B_evalRot Q η, p2L_normFactor_evalRot Q d hζ]

/-- `Φ_d` is irreducible over `ℚ(t)`. -/
theorem p2L_cyclotomic_irreducible (d : ℕ) (hd : 0 < d) :
    Irreducible (cyclotomic d (RatFunc ℚ)) := by
  have h1 := p2B_irreducible_map_ratFunc (cyclotomic d ℚ) (cyclotomic.monic d ℚ)
    (cyclotomic.irreducible_rat hd)
  rwa [map_cyclotomic] at h1

/-- **(eq:reconstruction-norm).** Let `Q ∈ ℤ[t, y]`, `d ≥ 1`, `M ∈ ℤ`, and let
`P = p2L_normFactor Q d ∈ ℤ[y][t]`. The norm `Nm_{E(t)(ζ_d)/E(t)} Q(ζ_d t, y)`, `E = ℚ(y)`, is the
image of `P` in `E(t)` (and `P` is the only polynomial of `ℤ[y][t]` with this image, so its value
at `y = M` is the value at `y = M` of the norm). The polynomial `P(t, M)` is
`Nm_{ℚ(t)(ζ_d)/ℚ(t)} Q(ζ_d t, M)`, and in `ℚ(t)(ζ_d)` it is the product of the conjugates
`∏_{j ∈ (ℤ/d)^×} Q(ζ_d^j t, M)`. -/
theorem p2L_reconstruction_norm (Q : (ℤ[X])[X]) (d : ℕ) [NeZero d] (M : ℤ) :
    p2B_cycFactor (RatFunc ℚ) (Q.map p2B_iota) d =
        algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) ((p2L_normFactor Q d).map p2B_iota) ∧
      (∀ P : (ℤ[X])[X], p2B_cycFactor (RatFunc ℚ) (Q.map p2B_iota) d =
        algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (P.map p2B_iota) →
          P = p2L_normFactor Q d) ∧
      algebraMap ℚ[X] (RatFunc ℚ) (p2L_spec (p2L_normFactor Q d) M) =
        p2B_cycFactor ℚ (p2L_spec Q M) d ∧
      ∀ {F : Type*} [Field F] [Algebra (RatFunc ℚ) F] {ζ : F}, IsPrimitiveRoot ζ d →
        algebraMap (RatFunc ℚ) F (algebraMap ℚ[X] (RatFunc ℚ) (p2L_spec (p2L_normFactor Q d) M)) =
          ∏ j : (ZMod d)ˣ, p2B_evalRot (p2L_spec Q M) (ζ ^ (j : ZMod d).val) := by
  have hd : 0 < d := NeZero.pos d
  have h1 : p2B_cycFactor (RatFunc ℚ) (Q.map p2B_iota) d =
      algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) ((p2L_normFactor Q d).map p2B_iota) := by
    rw [p2L_cycFactor_eq_normFactor _ _ d hd (p2B_cyclotomic_irreducible d hd),
      p2L_normFactor_map]
  have h3 : algebraMap ℚ[X] (RatFunc ℚ) (p2L_spec (p2L_normFactor Q d) M) =
      p2B_cycFactor ℚ (p2L_spec Q M) d := by
    rw [p2L_cycFactor_eq_normFactor _ _ d hd (p2L_cyclotomic_irreducible d hd), p2L_spec,
      p2L_normFactor_map, p2L_normFactor_map, p2L_spec]
  refine ⟨h1, fun P hP ↦ ?_, h3, ?_⟩
  · rw [h1] at hP
    exact (Polynomial.map_injective _ p2B_iota_injective
      (RatFunc.algebraMap_injective (RatFunc ℚ) hP)).symm
  · intro F _ _ ζ hζ
    rw [p2B_prod_units hζ fun η ↦ p2B_evalRot (p2L_spec Q M) η,
      ← p2L_normFactor_evalRot (p2L_spec Q M) d hζ, p2L_spec, p2L_normFactor_map,
      p2L_normFactor_map, p2L_spec]

/-- The product of the factors over the divisors of `m` is the polynomial `𝒞_m[Q]`, in the
resultant form `p2B_normPoly Q m` of stage P2B. -/
theorem p2L_normPoly_eq_prod {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (Q : R[X])
    (m : ℕ) (hm : 1 ≤ m) : p2B_normPoly Q m = ∏ d ∈ m.divisors, p2L_normFactor Q d := by
  obtain ⟨F, _, φ, ζ, hφ, hζ, h⟩ := p2B_normPoly_embed R m hm
  apply Polynomial.map_injective φ hφ
  rw [h, Polynomial.map_prod, ← p2B_normPoly_eq_rotProd _ m hm hζ]
  have h1 := p2B_normPoly_eval₂ (C : F →+* F[X]) (Q.map φ) m hm
    (hζ.map_of_injective (C_injective (R := F))) X
  rw [eval₂_C_X] at h1
  rw [h1, ← p2B_prod_range_roots hm (hζ.map_of_injective (C_injective (R := F)))
    fun η ↦ (Q.map φ).eval₂ C (η * X)]
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hζd : IsPrimitiveRoot (ζ ^ (m / d)) d := hζ.pow hm (Nat.div_mul_cancel hdm).symm
  have h2 := p2L_normFactor_eval₂ (C : F →+* F[X]) (Q.map φ) d
    (hζd.map_of_injective (C_injective (R := F))) X
  rw [eval₂_C_X] at h2
  rw [p2L_normFactor_map, h2]

/-- **"All the factors are polynomials in `t` and `y` before evaluation. Thus setting `y = M`
commutes both with their multiplication and with extraction of the coefficient of `t^m`"**
(l.448-451). For `Q ∈ ℤ[t, y]`, `m ≥ 1` and `M ∈ ℤ`, with `P_d = p2L_normFactor Q d` and
`𝒞_m[Q](t, M) ∈ ℚ[t]` the product over `d ∣ m` of the norms `Nm_{ℚ(t)(ζ_d)/ℚ(t)} Q(ζ_d t, M)`:
`𝒞_m[Q] = ∏_{d ∣ m} P_d` over `E = ℚ(y)`; `(∏_d P_d)(t, M) = ∏_d P_d(t, M) = 𝒞_m[Q](t, M)`; and
`([t^m] 𝒞_m[Q])(M) = [t^m] 𝒞_m[Q](t, M)`. -/
theorem p2L_reconstruction_coeff (Q : (ℤ[X])[X]) (m : ℕ) (hm : 1 ≤ m) (M : ℤ) :
    p2B_cycPoly (RatFunc ℚ) (Q.map p2B_iota) m =
        (∏ d ∈ m.divisors, p2L_normFactor Q d).map p2B_iota ∧
      p2L_spec (∏ d ∈ m.divisors, p2L_normFactor Q d) M =
        ∏ d ∈ m.divisors, p2L_spec (p2L_normFactor Q d) M ∧
      algebraMap ℚ[X] (RatFunc ℚ) (p2B_cycPoly ℚ (p2L_spec Q M) m) =
        ∏ d ∈ m.divisors, p2B_cycFactor ℚ (p2L_spec Q M) d ∧
      p2B_cycPoly ℚ (p2L_spec Q M) m = p2L_spec (∏ d ∈ m.divisors, p2L_normFactor Q d) M ∧
      (p2B_cycPoly ℚ (p2L_spec Q M) m).coeff m =
        ((((∏ d ∈ m.divisors, p2L_normFactor Q d).coeff m).eval M : ℤ) : ℚ) := by
  have hcyc : p2B_cycPoly ℚ (p2L_spec Q M) m =
      p2L_spec (∏ d ∈ m.divisors, p2L_normFactor Q d) M := by
    rw [p2B_cycPoly_eq_normPoly _ m hm
      fun d hd ↦ p2L_cyclotomic_irreducible d (Nat.pos_of_mem_divisors hd),
      ← p2L_normPoly_eq_prod Q m hm, p2L_spec, p2L_spec, p2B_normPoly_map _ Q m hm,
      p2B_normPoly_map _ _ m hm]
  refine ⟨?_, ?_, ?_, hcyc, ?_⟩
  · rw [p2B_cycPoly_int Q m hm, p2L_normPoly_eq_prod Q m hm]
  · simp only [p2L_spec, Polynomial.map_prod]
  · rw [p2B_cycNorm_eq_cycPoly _ m hm
      fun d hd ↦ p2L_cyclotomic_irreducible d (Nat.pos_of_mem_divisors hd)]
    rfl
  · rw [hcyc, p2L_spec, coeff_map, coeff_map]
    simp

/-- **`H_m[Q](M) = [t^m] 𝒞_m[Q](t, M)`** for `Q ∈ ℤ[t, y]` with `Q(0, y) = 1`, `m ≥ 1` and every
integer `M`, the right side being formed with the norms over `ℚ(t)` ("Applying (eq:cyclo)"). -/
theorem p2L_eval_H (Q : (ℤ[X])[X]) (hQ : Q.coeff 0 = 1) (m : ℕ) (hm : 1 ≤ m) (M : ℤ) :
    (((p2B_H Q m).eval M : ℤ) : ℚ) = (p2B_cycPoly ℚ (p2L_spec Q M) m).coeff m := by
  rw [(p2L_reconstruction_coeff Q m hm M).2.2.2.2, ← p2L_normPoly_eq_prod Q m hm,
    p2B_normPoly_coeff Q hQ m hm]

end Ising3D
