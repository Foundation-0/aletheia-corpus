import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.FieldDefs

/-!
# André–Chudnovsky–Katz over `ℚ`, stage E: a split prime gives `d` primes of norm `p`

`ack_exists_primes_of_splits`: let `h ∈ ℤ[X]` be irreducible over `ℚ` of degree `d` and `K` a
number field of degree `d` containing a root of `h`. For all primes `p` outside a finite set,
if `h` splits modulo `p` then `𝓞 K` has `d` distinct prime ideals of absolute norm `p`.

Helpers (all through Mathlib's Kummer–Dedekind for number fields):

* `ack_split_primes_of_roots` — distinct roots modulo `p` of `minpoly ℤ θ` give as many distinct
  primes of norm `p`, for `p ∤ exponent θ`;
* `ack_split_exists_int_mem_conductor`, `ack_split_exponent_ne_zero` — the exponent of an
  integral generator is nonzero (via the discriminant of the power basis);
* `ack_split_exists_integral_generator` — the integral generator `lc(h) θ`, with minimal
  polynomial `Polynomial.integralNormalization h`;
* `ack_split_exists_bezout` — a Bézout identity `U h + V h' = N ≠ 0` over `ℤ`.

The integer of the main theorem is `Δ = lc(h) · N · exponent θ'`; the Bézout identity is taken
for `h` itself (not for the minimal polynomial `g` of `θ'`): the `d` roots of `h mod p` are then
distinct, and multiplying them by `lc(h) ≠ 0` gives `d` distinct roots of `g mod p`.
-/

open Polynomial NumberField

namespace Ising3D

section Helpers

open IntermediateField

/-- Kummer–Dedekind for linear factors: let `θ ∈ 𝓞 K` and let `p` be a prime not dividing
`exponent θ`. Every finite set `T` of roots in `ZMod p` of `minpoly ℤ θ` modulo `p` gives `#T`
distinct prime ideals of `𝓞 K` of absolute norm `p` (the primes corresponding to the monic
linear factors `X - r`, `r ∈ T`, which have inertia degree `1`). -/
theorem ack_split_primes_of_roots {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (p : ℕ)
    [Fact p.Prime] (hp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ) (T : Finset (ZMod p))
    (hT : ∀ r ∈ T, ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot r) :
    ∃ S : Finset (Ideal (𝓞 K)), S.card = T.card ∧
      ∀ I ∈ S, I.IsPrime ∧ Ideal.absNorm I = p := by
  classical
  have hmem : ∀ r : T,
      X - C (r : ZMod p) ∈ NumberField.RingOfIntegers.monicFactorsMod θ p := fun r ↦
    NumberField.RingOfIntegers.mem_monicFactorsMod_iff.mpr
      ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr (hT r r.2)⟩
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp
  let F : T → Ideal (𝓞 K) := fun r ↦ (e.symm ⟨X - C (r : ZMod p), hmem r⟩ : Ideal (𝓞 K))
  have hF : Function.Injective F := by
    intro r s hrs
    have h1 : e.symm ⟨X - C (r : ZMod p), hmem r⟩ = e.symm ⟨X - C (s : ZMod p), hmem s⟩ :=
      Subtype.ext hrs
    have h2 := congrArg Subtype.val (e.symm.injective h1)
    have h3 : (r : ZMod p) = s := by
      have := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 0) h2
      simpa using this
    exact Subtype.ext h3
  refine ⟨Finset.univ.image F, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hF, Finset.card_univ, Fintype.card_coe]
  · intro I hI
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hI
    have h1 : (F r).IsPrime := (e.symm ⟨X - C (r : ZMod p), hmem r⟩).prop.1
    have h2 : (F r).LiesOver (Ideal.span {(p : ℤ)}) :=
      (e.symm ⟨X - C (r : ZMod p), hmem r⟩).prop.2
    refine ⟨h1, ?_⟩
    rw [← Ideal.pow_inertiaDeg p (F r)]
    have h3 : (F r).inertiaDeg ℤ = 1 := by
      have := NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp
        (hmem r)
      rw [natDegree_X_sub_C] at this
      exact this
    rw [h3, pow_one]

/-- If the algebraic integer `θ` generates `K` over `ℚ`, some nonzero integer `n` (the
discriminant of the power basis `1, θ, …`) multiplies `𝓞 K` into `ℤ[θ]`, i.e. lies in the
conductor of `ℤ[θ]`. -/
theorem ack_split_exists_int_mem_conductor {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (hgen : ℚ⟮(θ : K)⟯ = ⊤) :
    ∃ n : ℤ, n ≠ 0 ∧ ((n : ℤ) : 𝓞 K) ∈ conductor ℤ θ := by
  have hθQ : IsIntegral ℚ (θ : K) := IsIntegral.of_finite ℚ _
  let B : PowerBasis ℚ K := PowerBasis.ofAdjoinSimpleEqTop hθQ hgen
  have hBgen : B.gen = (θ : K) := PowerBasis.ofAdjoinSimpleEqTop_gen hθQ hgen
  have hint : IsIntegral ℤ B.gen := hBgen ▸ θ.isIntegral_coe
  have hdint : IsIntegral ℤ (Algebra.discr ℚ B.basis) :=
    Algebra.discr_isIntegral ℚ fun i ↦ by
      rw [B.basis_eq_pow]
      exact hint.pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdint
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ B.basis (by rw [← hn, map_zero])
  refine ⟨n, hn0, fun b ↦ ?_⟩
  have h1 := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hint b.isIntegral_coe
  rw [hBgen, ← hn] at h1
  have h2 : Algebra.adjoin ℤ {(θ : K)} =
      (Algebra.adjoin ℤ {θ}).map (IsScalarTower.toAlgHom ℤ (𝓞 K) K) := by
    rw [AlgHom.map_adjoin_singleton]
    rfl
  rw [h2] at h1
  obtain ⟨y, hy, hyb⟩ := h1
  have h3 : y = (n : 𝓞 K) * b := by
    apply RingOfIntegers.coe_injective
    rw [map_mul]
    simpa [Algebra.smul_def] using hyb
  exact h3 ▸ hy

/-- If the algebraic integer `θ` generates `K` over `ℚ`, then
`NumberField.RingOfIntegers.exponent θ ≠ 0` (`ℤ[θ]` has finite index in `𝓞 K`). -/
theorem ack_split_exponent_ne_zero {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (hgen : ℚ⟮(θ : K)⟯ = ⊤) : NumberField.RingOfIntegers.exponent θ ≠ 0 := by
  obtain ⟨n, hn0, hn⟩ := ack_split_exists_int_mem_conductor θ hgen
  intro h0
  rw [Int.cast_mem_ideal_iff] at hn
  rw [NumberField.RingOfIntegers.exponent] at h0
  rw [h0] at hn
  exact hn0 (by simpa using hn)

/-- The integral generator: for `h ∈ ℤ[X]` irreducible over `ℚ` with a root `θ` in a number
field `K` of degree `deg h`, the element `θ' = lc(h) θ` is an algebraic integer generating `K`,
whose minimal polynomial over `ℤ` is the integral normalization
`lc(h) ^ (d - 1) h(X / lc(h))` of `h`. -/
theorem ack_split_exists_integral_generator (h : ℤ[X])
    (hirr : Irreducible (h.map (Int.castRingHom ℚ))) (K : Type*) [Field K] [NumberField K]
    (θ : K) (hθ : aeval θ h = 0) (hdeg : Module.finrank ℚ K = h.natDegree) :
    ∃ θ' : 𝓞 K, ℚ⟮(θ' : K)⟯ = ⊤ ∧ minpoly ℤ θ' = h.integralNormalization := by
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hlc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hh0
  have hnat : (h.map (Int.castRingHom ℚ)).natDegree = h.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective h
  have hpos : 1 ≤ h.natDegree := hnat ▸ hirr.natDegree_pos
  have hθQ : aeval θ (h.map (Int.castRingHom ℚ)) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap, hθ]
  -- `θ` generates `K`
  have hmin : minpoly ℚ θ = h.map (Int.castRingHom ℚ) *
      C (h.map (Int.castRingHom ℚ)).leadingCoeff⁻¹ := (minpoly.eq_of_irreducible hirr hθQ).symm
  have hgenθ : ℚ⟮θ⟯ = ⊤ := by
    rw [Field.primitive_element_iff_minpoly_natDegree_eq, hmin, hdeg,
      natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hirr.ne_zero)), hnat]
  -- the integral generator
  have hint : IsIntegral ℤ (h.leadingCoeff • θ) := isIntegral_leadingCoeff_smul h θ hθ
  have hgen : ℚ⟮h.leadingCoeff • θ⟯ = ⊤ := by
    have hmem : θ ∈ ℚ⟮h.leadingCoeff • θ⟯ := by
      have h1 : θ = ((h.leadingCoeff : ℚ))⁻¹ • (h.leadingCoeff • θ) := by
        rw [zsmul_eq_mul, Algebra.smul_def, map_inv₀, map_intCast, ← mul_assoc,
          inv_mul_cancel₀ (Int.cast_ne_zero.mpr hlc), one_mul]
      have h2 := IntermediateField.smul_mem (ℚ⟮h.leadingCoeff • θ⟯)
        (mem_adjoin_simple_self ℚ (h.leadingCoeff • θ)) (x := ((h.leadingCoeff : ℚ))⁻¹)
      rwa [← h1] at h2
    have hle : ℚ⟮θ⟯ ≤ ℚ⟮h.leadingCoeff • θ⟯ := adjoin_simple_le_iff.mpr hmem
    exact top_le_iff.mp (hgenθ ▸ hle)
  refine ⟨⟨h.leadingCoeff • θ, hint⟩, hgen, ?_⟩
  set θ' : 𝓞 K := ⟨h.leadingCoeff • θ, hint⟩
  have hcoe : algebraMap (𝓞 K) K θ' = h.leadingCoeff • θ := rfl
  have hroot : aeval θ' h.integralNormalization = 0 := by
    apply RingOfIntegers.coe_injective
    rw [← aeval_algebraMap_apply, hcoe, integralNormalization_aeval_smul hpos, hθ, smul_zero,
      map_zero]
  have hdvd : minpoly ℤ θ' ∣ h.integralNormalization :=
    minpoly.isIntegrallyClosed_dvd θ'.isIntegral hroot
  have hdegmin : (minpoly ℤ θ').natDegree = h.natDegree := by
    have h1 := minpoly.isIntegrallyClosed_eq_field_fractions ℚ K θ'.isIntegral
    have h2 : (minpoly ℚ (algebraMap (𝓞 K) K θ')).natDegree = Module.finrank ℚ K :=
      (Field.primitive_element_iff_minpoly_natDegree_eq ℚ _).mp (hcoe ▸ hgen)
    rw [h1, (minpoly.monic θ'.isIntegral).natDegree_map, hdeg] at h2
    exact h2
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic θ'.isIntegral)
    (monic_integralNormalization hh0) hdvd
    (by rw [natDegree_integralNormalization, hdegmin])).symm

/-- A Bézout identity over `ℤ`: if `h ∈ ℤ[X]` is irreducible over `ℚ`, some nonzero integer is a
`ℤ[X]`-combination of `h` and its derivative. -/
theorem ack_split_exists_bezout (h : ℤ[X]) (hirr : Irreducible (h.map (Int.castRingHom ℚ))) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ U V : ℤ[X], U * h + V * derivative h = C N := by
  obtain ⟨u, v, huv⟩ := (separable_def' _).mp hirr.separable
  obtain ⟨b₁, hb₁, hU⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u
  obtain ⟨b₂, hb₂, hV⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) v
  refine ⟨b₁ * b₂, mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂),
    C b₂ * IsLocalization.integerNormalization (nonZeroDivisors ℤ) u,
    C b₁ * IsLocalization.integerNormalization (nonZeroDivisors ℤ) v, ?_⟩
  apply map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [← algebraMap_int_eq] at huv ⊢
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hU, hV]
  rw [derivative_map] at huv
  have : C (algebraMap ℤ ℚ (b₁ * b₂)) = C (algebraMap ℤ ℚ (b₁ * b₂)) *
      (u * h.map (algebraMap ℤ ℚ) + v * (derivative h).map (algebraMap ℤ ℚ)) := by
    rw [huv, mul_one]
  rw [this, map_mul, C_mul]
  simp only [Algebra.smul_def, Polynomial.algebraMap_apply]
  ring

end Helpers

/-- **L-E1, arithmetic half.** Let `h ∈ ℤ[X]` be irreducible over `ℚ`, and let `K` be a number
field with `[K : ℚ] = deg h` containing a root `θ` of `h` (so `K = ℚ(θ)`). There is a nonzero
integer `Δ` such that for every prime `p ∤ Δ` at which `h mod p` splits over `ZMod p`, the ring
of integers `𝓞 K` has (at least) `deg h` distinct prime ideals of absolute norm `p`.

Proof: `θ' = lc(h) θ` is integral, with minimal polynomial `g` over `ℤ` of degree `d`, and
each root `r` of `h mod p` gives the root `lc(h) r` of `g mod p`. Take
`Δ = lc(h) · N · exponent θ'`, where `N ≠ 0` is an integer with `U h + V h' = N` in `ℤ[X]`
(`h` is separable over `ℚ`), so that the roots of `h mod p` are distinct, and
`NumberField.RingOfIntegers.exponent θ' ≠ 0` because `ℤ[θ']` has
finite index in `𝓞 K`. For `p ∤ Δ` the `d` distinct monic linear factors of `g mod p` give, by
Kummer–Dedekind (`NumberField.Ideal.primesOverSpanEquivMonicFactorsMod` and
`NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'`), `d` distinct
primes over `p` of inertia degree `1`, hence of absolute norm `p`. -/
theorem ack_exists_primes_of_splits (h : ℤ[X])
    (hirr : Irreducible (h.map (Int.castRingHom ℚ))) (K : Type*) [Field K] [NumberField K]
    (θ : K) (hθ : aeval θ h = 0) (hdeg : Module.finrank ℚ K = h.natDegree) :
    ∃ Δ : ℤ, Δ ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ Δ →
      (h.map (Int.castRingHom (ZMod p))).Splits →
      ∃ S : Finset (Ideal (𝓞 K)), S.card = h.natDegree ∧
        ∀ I ∈ S, I.IsPrime ∧ Ideal.absNorm I = p := by
  classical
  obtain ⟨θ', hgen, hmin⟩ := ack_split_exists_integral_generator h hirr K θ hθ hdeg
  obtain ⟨N, hN0, U, V, hUV⟩ := ack_split_exists_bezout h hirr
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hlc : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hh0
  have hnat : (h.map (Int.castRingHom ℚ)).natDegree = h.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective h
  have hpos : 1 ≤ h.natDegree := hnat ▸ hirr.natDegree_pos
  refine ⟨h.leadingCoeff * N * (NumberField.RingOfIntegers.exponent θ' : ℤ),
    mul_ne_zero (mul_ne_zero hlc hN0)
      (Int.natCast_ne_zero.mpr (ack_split_exponent_ne_zero θ' hgen)), ?_⟩
  intro p hp hpΔ hsplit
  have : Fact p.Prime := ⟨hp⟩
  have hpa : ¬ (p : ℤ) ∣ h.leadingCoeff := fun hd ↦ hpΔ ((hd.mul_right _).mul_right _)
  have hpN : ¬ (p : ℤ) ∣ N := fun hd ↦ hpΔ ((hd.mul_left _).mul_right _)
  have hpe : ¬ p ∣ NumberField.RingOfIntegers.exponent θ' := fun hd ↦
    hpΔ ((Int.natCast_dvd_natCast.mpr hd).mul_left _)
  have ha : Int.castRingHom (ZMod p) h.leadingCoeff ≠ 0 := by
    rw [eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hpa
  have hNp : ((N : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hpN
  have hdegp : (h.map (Int.castRingHom (ZMod p))).natDegree = h.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ ha
  have hsep : (h.map (Int.castRingHom (ZMod p))).Separable := by
    rw [separable_def']
    refine ⟨C ((N : ZMod p)⁻¹) * U.map (Int.castRingHom (ZMod p)),
      C ((N : ZMod p)⁻¹) * V.map (Int.castRingHom (ZMod p)), ?_⟩
    have h1 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hUV
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map,
      eq_intCast] at h1
    rw [mul_assoc, mul_assoc, ← mul_add, h1, ← C_mul, inv_mul_cancel₀ hNp, C_1]
  have hcard : (h.map (Int.castRingHom (ZMod p))).roots.toFinset.card = h.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← hsplit.natDegree_eq_card_roots,
      hdegp]
  obtain ⟨S, hS, hSp⟩ := ack_split_primes_of_roots θ' p hpe
    ((h.map (Int.castRingHom (ZMod p))).roots.toFinset.image
      (fun r ↦ Int.castRingHom (ZMod p) h.leadingCoeff * r)) (by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
    have hr' : eval r (h.map (Int.castRingHom (ZMod p))) = 0 :=
      (mem_roots'.mp (Multiset.mem_toFinset.mp hr)).2
    rw [hmin, IsRoot.def, eval_map, integralNormalization_eval₂_leadingCoeff_mul hpos,
      ← eval_map, hr', mul_zero])
  refine ⟨S, ?_, hSp⟩
  rw [hS, Finset.card_image_of_injective _ (mul_right_injective₀ ha), hcard]

end Ising3D
