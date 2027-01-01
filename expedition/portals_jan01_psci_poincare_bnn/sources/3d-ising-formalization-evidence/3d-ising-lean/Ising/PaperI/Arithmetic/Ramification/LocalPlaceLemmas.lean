import Ising.PaperI.Arithmetic.Ramification.Definitions

/-!
# Helpers for `CombRDLocPlace.lean`

Facts used for the place of a finite separable extension `E` of `𝕃 = 𝔽₂((w))`, with
`O_E = combRD_OE E` the integral closure of `𝕆 = 𝔽₂[[w]]`:

* completeness: a finite module over an adically complete Noetherian ring is adically complete
  (`combRD_locPlace_isPrecomplete`), so `O_E` is `w`-adically complete
  (`combRD_locPlace_isAdicComplete`) and Henselian along `w O_E` (`combRD_locPlace_henselian`);
* uniqueness of the place: in a Dedekind domain Henselian along `I ≠ 0`, at most one maximal
  ideal contains `I` (`combRD_locPlace_eq_of_henselian`; idempotent lifting);
* every place lies over `(w)` (`combRD_locPlace_under`); separability transported to the
  abstract fraction fields (`combRD_locPlace_fracSep`);
* the `p`-basis: `𝕃 = 𝕃² ⊕ 𝕃² w` (`combRD_locPlace_laurent_decomp`), and a decomposition
  `a² + b² u` of the base field extends to all of `E` by separability
  (`combRD_locPlace_pbasis_of_base`); parity of exponents in `ℤᵐ⁰`
  (`combRD_locPlace_sq_ne`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- A finite free module `Rⁿ` over an `I`-adically precomplete Noetherian ring is precomplete:
every element of its `I`-adic completion comes from the module. -/
theorem combRD_locPlace_of_surjective_pi {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [IsPrecomplete I R] (n : ℕ) :
    Function.Surjective (AdicCompletion.of I (Fin n → R)) := by
  intro y
  obtain ⟨t, rfl⟩ :=
    (AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I (Fin n → R)).2 y
  induction t using TensorProduct.inductionOn with
  | tmul r x =>
    obtain ⟨s, rfl⟩ := AdicCompletion.of_surjective I R r
    refine ⟨s • x, ?_⟩
    rw [AdicCompletion.ofTensorProduct_tmul, map_smul]
    have : AdicCompletion.of I R s = algebraMap R (AdicCompletion I R) s := rfl
    rw [this, algebraMap_smul]
  | add a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩

/-- A finite module over an `I`-adically precomplete Noetherian ring is precomplete. -/
theorem combRD_locPlace_isPrecomplete {R M : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) [IsPrecomplete I R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsPrecomplete I M := by
  rw [← AdicCompletion.of_surjective_iff]
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  intro y
  obtain ⟨z, rfl⟩ := AdicCompletion.map_surjective I hf y
  obtain ⟨x, rfl⟩ := combRD_locPlace_of_surjective_pi I n z
  exact ⟨f x, (AdicCompletion.map_of I f x).symm⟩

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

open IsDedekindDomain

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

/-- In a Dedekind domain `B` that is Henselian along a nonzero ideal `I`, two maximal ideals
containing `I` coincide: otherwise the Chinese remainder theorem gives `a` with `a² ≡ a`
modulo `I`, `a ∈ P`, `a ≡ 1` modulo `Q`, and the idempotent lifting `a` is neither `0` nor `1`. -/
theorem combRD_locPlace_eq_of_henselian {B : Type*} [CommRing B] [IsDedekindDomain B]
    (I : Ideal B) [HenselianRing B I] (hI : I ≠ ⊥) (P Q : Ideal B) [hP : P.IsMaximal]
    [hQ : Q.IsMaximal] (hIP : I ≤ P) (hIQ : I ≤ Q) : P = Q := by
  by_contra hne
  obtain ⟨J, hPJ, hIJ⟩ := Ideal.eq_prime_pow_mul_coprime hI P
  set k := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) with hk
  have hJQ : J ≤ Q := by
    rcases (Ideal.IsPrime.mul_le hQ.isPrime).1 (hIJ ▸ hIQ) with h | h
    · exact absurd (hP.eq_of_le hQ.ne_top (Ideal.IsPrime.le_of_pow_le h)) hne
    · exact h
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top, Ideal.top_mul] at hIJ
    rw [← hIJ, sup_eq_left.2 hIP] at hPJ
    exact hP.ne_top hPJ
  have hcop : P ^ k ⊔ J = ⊤ := by
    rw [← Ideal.isCoprime_iff_sup_eq] at hPJ ⊢
    exact hPJ.pow_left
  obtain ⟨a, ha, j, hj, haj⟩ :=
    Submodule.mem_sup.1 (hcop ▸ Submodule.mem_top : (1 : B) ∈ P ^ k ⊔ J)
  have hfa : a * a - a ∈ I := by
    have : a * a - a = -(a * j) := by linear_combination a * haj
    rw [this, hIJ]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_mul ha hj)
  have hu : IsUnit (Ideal.Quotient.mk I (2 * a - 1)) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I (2 * a - 1)) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    have : (2 * a - 1) * (2 * a - 1) - 1 = 4 * (a * a - a) := by ring
    rw [this]
    exact I.mul_mem_left 4 hfa
  have hder : (Polynomial.X ^ 2 - Polynomial.X : Polynomial B).derivative.eval a = 2 * a - 1 := by
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  obtain ⟨e, he, hea⟩ := HenselianRing.is_henselian (I := I)
    (Polynomial.X ^ 2 - Polynomial.X) (Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X]; norm_num)) a (by simpa [sq] using hfa) (hder ▸ hu)
  have he' : e * (e - 1) = 0 := by
    have : e ^ 2 - e = 0 := by simpa using he
    linear_combination this
  rcases mul_eq_zero.1 he' with h0 | h1
  · subst h0
    have haQ : a ∈ Q := by simpa using hIQ hea
    exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 (haj ▸ Q.add_mem haQ (hJQ hj)))
  · rw [sub_eq_zero] at h1
    subst h1
    have h1a : 1 - a ∈ P := hIP hea
    have haP : a ∈ P := Ideal.pow_le_self hk0 ha
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using P.add_mem h1a haP))

/-! ## The `p`-basis `{1, w}` of `𝔽₂((w))` and its extension to `E` -/

/-- Every power series over `𝔽₂` is `A² + w B²` (even and odd parts). -/
theorem combRD_locPlace_powerSeries_decomp (g : 𝕆) :
    ∃ A B : 𝕆, g = A ^ 2 + PowerSeries.X * B ^ 2 := by
  refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (2 * n) g,
    PowerSeries.mk fun n ↦ PowerSeries.coeff (2 * n + 1) g, ?_⟩
  ext n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [map_add, bulkModTwo_coeff_two_mul_sq, PowerSeries.coeff_mk]
    rcases k with _ | k
    · rw [PowerSeries.coeff_zero_X_mul, add_zero]
    · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul,
        bulkModTwo_coeff_two_mul_add_one_sq, add_zero]
  · rw [map_add, bulkModTwo_coeff_two_mul_add_one_sq, PowerSeries.coeff_succ_X_mul,
      bulkModTwo_coeff_two_mul_sq, PowerSeries.coeff_mk, zero_add]

/-- Every Laurent series over `𝔽₂` is `A² + B² w` (`𝕃 = 𝕃² ⊕ 𝕃² w`). -/
theorem combRD_locPlace_laurent_decomp (f : 𝕃) :
    ∃ A B : 𝕃, f = A ^ 2 + B ^ 2 * combRD_ww := by
  obtain ⟨A, B, hAB⟩ := combRD_locPlace_powerSeries_decomp f.powerSeriesPart
  have hf := LaurentSeries.single_order_mul_powerSeriesPart f
  rw [hAB, map_add, map_mul, map_pow, map_pow, HahnSeries.ofPowerSeries_X] at hf
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' f.order
  · have hs : (HahnSeries.single f.order (1 : ZMod 2) : 𝕃) = HahnSeries.single k 1 ^ 2 := by
      rw [hk, sq, HahnSeries.single_mul_single, one_mul, two_mul]
    refine ⟨HahnSeries.single k 1 * HahnSeries.ofPowerSeries ℤ (ZMod 2) A,
      HahnSeries.single k 1 * HahnSeries.ofPowerSeries ℤ (ZMod 2) B, ?_⟩
    rw [← hf, hs, combRD_ww]
    ring
  · have hs : (HahnSeries.single f.order (1 : ZMod 2) : 𝕃) =
        HahnSeries.single k 1 ^ 2 * combRD_ww := by
      rw [hk, combRD_ww, sq, HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul,
        one_mul, two_mul]
    refine ⟨HahnSeries.single k 1 * HahnSeries.ofPowerSeries ℤ (ZMod 2) B * combRD_ww,
      HahnSeries.single k 1 * HahnSeries.ofPowerSeries ℤ (ZMod 2) A, ?_⟩
    rw [← hf, hs, combRD_ww]
    ring

/-- `2 = 0` in an algebra over `𝔽₂((w))`. -/
theorem combRD_locPlace_two_eq_zero (E : Type*) [Field E] [Algebra 𝕃 E] : (2 : E) = 0 := by
  have := modTwo_laurent_charP
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap 𝕃 E).injective 2
  exact CharTwo.two_eq_zero

/-- For a finite separable extension `E` of `𝔽₂((w))` and `u ∈ E`: if every element of
`𝔽₂((w))` is `a² + b² u` with `a, b ∈ E`, then so is every element of `E`. (The set of such
elements is a subfield containing `𝔽₂((w))` and `α²` for a primitive element `α`, and
`𝔽₂((w))(α²) = 𝔽₂((w))(α) = E` by separability.) -/
theorem combRD_locPlace_pbasis_of_base (E : Type*) [Field E] [Algebra 𝕃 E]
    [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E] (u : E)
    (hu : ∀ f : 𝕃, ∃ a b : E, algebraMap 𝕃 E f = a ^ 2 + b ^ 2 * u) (g : E) :
    ∃ a b : E, g = a ^ 2 + b ^ 2 * u := by
  have h2 := combRD_locPlace_two_eq_zero E
  let S : Subalgebra 𝕃 E :=
    { carrier := {x | ∃ a b : E, x = a ^ 2 + b ^ 2 * u}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a * c + b * d * u, a * d + b * c, by
          linear_combination (-(2 * a * b * c * d * u)) * h2⟩
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a + c, b + d, by linear_combination (-(a * c) - b * d * u) * h2⟩
      algebraMap_mem' := hu }
  let T : IntermediateField 𝕃 E := S.toIntermediateField (by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨a * (a ^ 2 + b ^ 2 * u)⁻¹, b * (a ^ 2 + b ^ 2 * u)⁻¹, ?_⟩
    rcases eq_or_ne (a ^ 2 + b ^ 2 * u) 0 with h | h
    · rw [h]
      simp
    · field_simp)
  have := modTwo_laurent_charP
  have : ExpChar 𝕃 2 := ExpChar.prime Nat.prime_two
  obtain ⟨α, hα⟩ := Field.exists_primitive_element 𝕃 E
  have hadj := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable 𝕃 E
    (Algebra.IsSeparable.isSeparable 𝕃 α) 2 1
  rw [pow_one, hα] at hadj
  have hle : IntermediateField.adjoin 𝕃 {α ^ 2} ≤ T :=
    IntermediateField.adjoin_simple_le_iff.2 ⟨α, 0, by ring⟩
  rw [← hadj] at hle
  exact hle IntermediateField.mem_top

/-- In `ℤᵐ⁰`, `x² ≠ y² · exp(-1)` unless `x = y = 0`: the exponents have different parity. -/
theorem combRD_locPlace_sq_ne {x y : WithZero (Multiplicative ℤ)} (h : x ≠ 0 ∨ y ≠ 0) :
    x ^ 2 ≠ y ^ 2 * WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with hx | hx
  · have hy : y ≠ 0 := h.resolve_left (not_not.2 hx)
    rw [hx]
    simp [hy]
  rcases eq_or_ne y 0 with hy | hy
  · rw [hy]
    simp [hx]
  rw [← WithZero.exp_log hx, ← WithZero.exp_log hy, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul,
    ← WithZero.exp_add]
  intro heq
  have := WithZero.exp_injective heq
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at this
  omega

section Place

/-- The maximal ideal of `𝔽₂[[w]]` is `(w)`. -/
theorem combRD_locPlace_maximalIdeal :
    IsLocalRing.maximalIdeal 𝕆 = Ideal.span {PowerSeries.X} :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 PowerSeries.prime_X.irreducible

/-- Every nonzero prime of the integral closure of `𝔽₂[[w]]` in a field `E` lies over the
maximal ideal `(w)` of `𝔽₂[[w]]`. -/
theorem combRD_locPlace_under {E : Type*} [Field E] [Algebra 𝕆 E]
    (P : HeightOneSpectrum ↥(combRD_OE E)) :
    P.asIdeal.under 𝕆 = IsLocalRing.maximalIdeal 𝕆 := by
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
  have hne : P.asIdeal.under 𝕆 ≠ ⊥ :=
    Ideal.under_ne_bot_of_integral_mem hx0 hxP (Algebra.IsIntegral.isIntegral x)
  exact IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance hne)

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- `O_E` is a finite `𝔽₂[[w]]`-module. -/
theorem combRD_locPlace_finite : Module.Finite 𝕆 ↥(combRD_OE E) :=
  IsIntegralClosure.finite 𝕆 𝕃 E _

/-- `O_E` is `w`-adically complete (a finite module over the complete ring `𝔽₂[[w]]`). -/
theorem combRD_locPlace_isAdicComplete :
    IsAdicComplete (Ideal.span {(PowerSeries.X : 𝕆)}) ↥(combRD_OE E) := by
  have := combRD_locPlace_finite E
  have hX : Ideal.span {(PowerSeries.X : 𝕆)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact PowerSeries.prime_X.not_isUnit
  have := combRD_locPlace_isPrecomplete (Ideal.span {(PowerSeries.X : 𝕆)})
    (M := ↥(combRD_OE E))
  have := IsHausdorff.of_isTorsionFree (Ideal.span {(PowerSeries.X : 𝕆)}) ↥(combRD_OE E) hX
  exact {}

/-- `O_E` is Henselian along `w O_E`. -/
theorem combRD_locPlace_henselian :
    HenselianRing ↥(combRD_OE E)
      ((IsLocalRing.maximalIdeal 𝕆).map (algebraMap 𝕆 ↥(combRD_OE E))) := by
  rw [combRD_locPlace_maximalIdeal]
  have := (IsAdicComplete.map_algebraMap_iff (Ideal.span {(PowerSeries.X : 𝕆)})
    ↥(combRD_OE E) (S := ↥(combRD_OE E))).2 (combRD_locPlace_isAdicComplete E)
  infer_instance

/-- Separability of `E/𝔽₂((w))` transported to the abstract fraction fields of `𝔽₂[[w]]` and
`O_E` (the form required by Mathlib's lemmas on the different ideal). -/
theorem combRD_locPlace_fracSep :
    Algebra.IsSeparable (FractionRing 𝕆) (FractionRing ↥(combRD_OE E)) := by
  refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv 𝕆 𝕃).symm.toRingEquiv
    (FractionRing.algEquiv ↥(combRD_OE E) E).symm.toRingEquiv ?_
  ext x
  exact IsFractionRing.algEquiv_commutes (FractionRing.algEquiv 𝕆 𝕃).symm
    (FractionRing.algEquiv ↥(combRD_OE E) E).symm x

end Place

end

end Ising3D
