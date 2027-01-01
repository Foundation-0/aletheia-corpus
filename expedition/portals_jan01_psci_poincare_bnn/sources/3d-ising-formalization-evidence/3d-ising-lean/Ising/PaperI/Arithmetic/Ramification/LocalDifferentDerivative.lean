import Ising.PaperI.Arithmetic.Ramification.LocalDifferentMonogeneity

/-!
# Stage L2, helpers: the derivation `∂_t` and the lower bound `δ ≥ v(dw/dt)`

Helpers for `combRD_loc_different_eq` and `combRD_loc_delta_ge` (`CombRDLocDiff.lean`).

For a uniformiser `t` of `E`, every `g ∈ E` is uniquely `a² + b² t` (`combRD_loc_pbasis`,
uniqueness from `combRD_loc_val_pbasis`), and `∂_t g = b²` (`combRD_locDiff_dt`) is a derivation
of `E` (characteristic two) with `∂_t t = 1`, `∂_t (c² g) = c² ∂_t g`, `∂_t O_E ⊆ O_E`. If
`w = a² + b² t`, then `∂_t q ∈ b² O_E` for `q ∈ 𝔽₂[[w]]` (`q = A² + w B²`), so `∂_t` induces an
`𝔽₂[[w]]`-derivation `D : O_E → O_E/(b²)` (`combRD_locDiff_der`). For `O_E = 𝕆[θ]` with
`Q = minpoly θ` and `t = R(θ)`: `Q'(θ) = Q'(θ) R'(θ) Dθ = R'(θ) D(Q(θ)) = 0` in `O_E/(b²)`
(`combRD_locDiff_key`), i.e. `b² ∣ Q'(θ)`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Polynomial IsDedekindDomain

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

/-- In `ℤᵐ⁰`, `x² exp(-1) ≤ 1` forces `x² ≤ 1` (exponents of squares are even). -/
theorem combRD_locDiff_sq_le_one {x : WithZero (Multiplicative ℤ)}
    (h : x ^ 2 * WithZero.exp (-1) ≤ 1) : x ^ 2 ≤ 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [← WithZero.exp_log hx] at h ⊢
  rw [← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_le_one_iff] at h
  rw [← WithZero.exp_nsmul, WithZero.exp_le_one_iff]
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h ⊢
  omega

/-- Even/odd split over `𝔽₂`: `q = A² + X B²` with `A = Σ q_{2i} X^i`, `B = Σ q_{2i+1} X^i`. -/
theorem combRD_locDiff_even_odd (q : 𝕆) :
    q = (PowerSeries.mk fun i ↦ PowerSeries.coeff (2 * i) q) ^ 2 +
      PowerSeries.X * (PowerSeries.mk fun i ↦ PowerSeries.coeff (2 * i + 1) q) ^ 2 := by
  ext n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · simp [ZMod.pow_card]
    · rw [map_add, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul,
        modTwo_coeff_sq, modTwo_coeff_sq]
      have h1 : ¬ 2 ∣ 2 * k + 1 := by omega
      have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      simp [h1, h2, ZMod.pow_card]
      ring_nf
  · rw [map_add, PowerSeries.coeff_succ_X_mul, modTwo_coeff_sq, modTwo_coeff_sq]
    have h1 : ¬ 2 ∣ 2 * k + 1 := by omega
    simp [h1, ZMod.pow_card]

/-- `E` has characteristic two. -/
theorem combRD_locDiff_charP (E : Type*) [Field E] [Algebra 𝕃 E] : CharP E 2 := by
  have := modTwo_laurent_charP
  exact charP_of_injective_algebraMap (algebraMap 𝕃 E).injective 2

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- The derivation `∂_t` of the `p`-basis `{t}`: `∂_t (a² + b² t) = b²`. -/
def combRD_locDiff_dt (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (g : E) : E :=
  (combRD_loc_pbasis E P ht g).choose_spec.choose ^ 2

/-- `∂_t` is well defined: if `g = a² + b² t` then `∂_t g = b²` (no cancellation). -/
theorem combRD_locDiff_dt_eq (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) {g a b : E} (hg : g = a ^ 2 + b ^ 2 * t) :
    combRD_locDiff_dt E P ht g = b ^ 2 := by
  have := combRD_locDiff_charP E
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  set a' := (combRD_loc_pbasis E P ht g).choose
  set b' := (combRD_loc_pbasis E P ht g).choose_spec.choose
  have h' : g = a' ^ 2 + b' ^ 2 * t := (combRD_loc_pbasis E P ht g).choose_spec.choose_spec
  have h0 : (a + a') ^ 2 + (b + b') ^ 2 * t = 0 := by
    linear_combination (-1 : E) * hg + (-1 : E) * h' + (g + a * a' + b * b' * t) * h2
  have hv := combRD_loc_val_pbasis E P ht (a + a') (b + b')
  rw [h0, map_zero] at hv
  have hb : P.valuation E (b + b') ^ 2 * P.valuation E t = 0 :=
    le_antisymm (hv ▸ le_max_right _ _) zero_le
  rw [ht, mul_eq_zero, or_iff_left WithZero.exp_ne_zero, pow_eq_zero_iff two_ne_zero,
    map_eq_zero] at hb
  have : b' = b := by linear_combination hb - b * h2
  change b' ^ 2 = b ^ 2
  rw [this]

/-- A decomposition `g = a² + b² t` with `∂_t g = b²`. -/
theorem combRD_locDiff_dt_spec (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (g : E) :
    ∃ a b : E, g = a ^ 2 + b ^ 2 * t ∧ combRD_locDiff_dt E P ht g = b ^ 2 := by
  obtain ⟨a, b, h⟩ := combRD_loc_pbasis E P ht g
  exact ⟨a, b, h, combRD_locDiff_dt_eq E P ht h⟩

/-- `∂_t` is additive. -/
theorem combRD_locDiff_dt_add (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (g h : E) :
    combRD_locDiff_dt E P ht (g + h) =
      combRD_locDiff_dt E P ht g + combRD_locDiff_dt E P ht h := by
  have := combRD_locDiff_charP E
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  obtain ⟨a, b, hg, hb⟩ := combRD_locDiff_dt_spec E P ht g
  obtain ⟨c, d, hh, hd⟩ := combRD_locDiff_dt_spec E P ht h
  rw [hb, hd, combRD_locDiff_dt_eq E P ht (a := a + c) (b := b + d)]
  · linear_combination (b * d) * h2
  · linear_combination hg + hh - (a * c + b * d * t) * h2

/-- Leibniz rule for `∂_t`. -/
theorem combRD_locDiff_dt_mul (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (g h : E) :
    combRD_locDiff_dt E P ht (g * h) =
      g * combRD_locDiff_dt E P ht h + h * combRD_locDiff_dt E P ht g := by
  have := combRD_locDiff_charP E
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  obtain ⟨a, b, hg, hb⟩ := combRD_locDiff_dt_spec E P ht g
  obtain ⟨c, d, hh, hd⟩ := combRD_locDiff_dt_spec E P ht h
  rw [hb, hd, combRD_locDiff_dt_eq E P ht (a := a * c + b * d * t) (b := a * d + b * c), hg, hh]
  · linear_combination (a * b * c * d - b ^ 2 * d ^ 2 * t) * h2
  · rw [hg, hh]
    linear_combination (-2 * a * b * c * d * t) * h2

/-- Squares are constants for `∂_t`: `∂_t (c² g) = c² ∂_t g`. -/
theorem combRD_locDiff_dt_sq_mul (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (c g : E) :
    combRD_locDiff_dt E P ht (c ^ 2 * g) = c ^ 2 * combRD_locDiff_dt E P ht g := by
  rw [combRD_locDiff_dt_mul,
    combRD_locDiff_dt_eq E P ht (g := c ^ 2) (a := c) (b := 0) (by ring)]
  ring

/-- `∂_t t = 1`. -/
theorem combRD_locDiff_dt_self (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) : combRD_locDiff_dt E P ht t = 1 := by
  rw [combRD_locDiff_dt_eq E P ht (a := 0) (b := 1) (by ring)]
  ring

/-- `∂_t 1 = 0`. -/
theorem combRD_locDiff_dt_one (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) : combRD_locDiff_dt E P ht 1 = 0 := by
  rw [combRD_locDiff_dt_eq E P ht (a := 1) (b := 0) (by ring)]
  ring

/-- `∂_t` maps `O_E` into `O_E` (if `v(a² + b² t) ≤ 1` then `v(b²) ≤ 1`). -/
theorem combRD_locDiff_dt_mem (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) {g : E} (hg : g ∈ combRD_OE E) :
    combRD_locDiff_dt E P ht g ∈ combRD_OE E := by
  obtain ⟨a, b, hab, hb⟩ := combRD_locDiff_dt_spec E P ht g
  rw [hb]
  apply combRD_locDiff_mem_of_val E P
  have hv : P.valuation E g ≤ 1 := by
    rw [← combRD_locDiff_intVal E P ⟨g, hg⟩]
    exact P.intValuation_le_one _
  rw [hab, combRD_loc_val_pbasis E P ht, ht] at hv
  rw [map_pow]
  exact combRD_locDiff_sq_le_one (le_trans (le_max_right _ _) hv)

/-- On the base ring: for `w = a² + b² t` and `q ∈ 𝔽₂[[w]]`, `∂_t q ∈ b² O_E`. -/
theorem combRD_locDiff_dt_base (P : HeightOneSpectrum ↥(combRD_OE E)) {t a b : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    (hw : algebraMap 𝕃 E combRD_ww = a ^ 2 + b ^ 2 * t) (q : 𝕆) :
    ∃ c ∈ combRD_OE E, combRD_locDiff_dt E P ht (algebraMap 𝕆 E q) = b ^ 2 * c := by
  have hq := congrArg (algebraMap 𝕆 E) (combRD_locDiff_even_odd q)
  set A : 𝕆 := PowerSeries.mk fun i ↦ PowerSeries.coeff (2 * i) q
  set B : 𝕆 := PowerSeries.mk fun i ↦ PowerSeries.coeff (2 * i + 1) q
  rw [map_add, map_mul, map_pow, map_pow, combRD_locDiff_algebraMap_X] at hq
  refine ⟨algebraMap 𝕆 E B ^ 2, pow_mem (Subalgebra.algebraMap_mem _ B) 2, ?_⟩
  rw [hq, combRD_locDiff_dt_add, ← mul_one (algebraMap 𝕆 E A ^ 2), combRD_locDiff_dt_sq_mul,
    combRD_locDiff_dt_one, mul_comm (algebraMap 𝕃 E combRD_ww), combRD_locDiff_dt_sq_mul,
    combRD_locDiff_dt_eq E P ht hw]
  ring

/-- `∂_t` restricted to `O_E`. -/
def combRD_locDiff_dO (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (y : ↥(combRD_OE E)) : ↥(combRD_OE E) :=
  ⟨combRD_locDiff_dt E P ht y, combRD_locDiff_dt_mem E P ht y.2⟩

/-- The `𝔽₂[[w]]`-derivation `O_E → O_E/(β)` induced by `∂_t`, when `∂_t 𝕆 ⊆ (β)`. -/
def combRD_locDiff_der (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (β : ↥(combRD_OE E))
    (hβ : ∀ q : 𝕆, combRD_locDiff_dO E P ht (algebraMap 𝕆 _ q) ∈ Ideal.span {β}) :
    Derivation 𝕆 ↥(combRD_OE E) (↥(combRD_OE E) ⧸ Ideal.span {β}) where
  toFun y := Ideal.Quotient.mk _ (combRD_locDiff_dO E P ht y)
  map_add' x y := by
    rw [← RingHom.map_add]
    congr 1
    exact Subtype.ext (combRD_locDiff_dt_add E P ht _ _)
  map_smul' q y := by
    have h : combRD_locDiff_dO E P ht (q • y) =
        algebraMap 𝕆 _ q * combRD_locDiff_dO E P ht y +
          y * combRD_locDiff_dO E P ht (algebraMap 𝕆 _ q) :=
      Subtype.ext (by
        simp only [combRD_locDiff_dO, Algebra.smul_def, MulMemClass.coe_mul, AddMemClass.coe_add]
        exact combRD_locDiff_dt_mul E P ht _ _)
    rw [h, RingHom.map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ y (hβ q)),
      add_zero, RingHom.id_apply, Algebra.smul_def (A := ↥(combRD_OE E) ⧸ Ideal.span {β}),
      RingHom.map_mul, Ideal.Quotient.mk_algebraMap]
  map_one_eq_zero' := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Ideal.Quotient.eq_zero_iff_mem]
    convert zero_mem (Ideal.span {β})
    exact Subtype.ext (combRD_locDiff_dt_one E P ht)
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have h : combRD_locDiff_dO E P ht (x * y) =
        x * combRD_locDiff_dO E P ht y + y * combRD_locDiff_dO E P ht x :=
      Subtype.ext (combRD_locDiff_dt_mul E P ht _ _)
    rw [h, RingHom.map_add, RingHom.map_mul, RingHom.map_mul]
    rfl

/-- **Key step**: for `O_E = 𝕆[θ]`, `Q'(θ) ∈ (β)` (`Q = minpoly θ`), as `Q'(θ) R'(θ) Dθ = 1`
modulo `β` would contradict `Q'(θ) Dθ = D(Q(θ)) = 0`, where `t = R(θ)` and `Dt = 1`. -/
theorem combRD_locDiff_key (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (β : ↥(combRD_OE E))
    (hβ : ∀ q : 𝕆, combRD_locDiff_dO E P ht (algebraMap 𝕆 _ q) ∈ Ideal.span {β})
    (θ : ↥(combRD_OE E)) (hθ : Algebra.adjoin 𝕆 {θ} = ⊤) :
    aeval θ (derivative (minpoly 𝕆 θ)) ∈ Ideal.span {β} := by
  set D := combRD_locDiff_der E P ht β hβ
  have htO : t ∈ combRD_OE E := combRD_locDiff_mem_of_val E P (by rw [ht]; simp)
  have hQ : aeval θ (derivative (minpoly 𝕆 θ)) • D θ = 0 := by
    rw [← Derivation.map_aeval, minpoly.aeval, map_zero]
  have hmem : (⟨t, htO⟩ : ↥(combRD_OE E)) ∈ (aeval (R := 𝕆) θ).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval, hθ]
    trivial
  obtain ⟨R, hR⟩ := (AlgHom.mem_range _).mp hmem
  have hDt : D ⟨t, htO⟩ = 1 := by
    change Ideal.Quotient.mk _ (combRD_locDiff_dO E P ht ⟨t, htO⟩) = 1
    rw [← RingHom.map_one (Ideal.Quotient.mk (Ideal.span {β}))]
    congr 1
    exact Subtype.ext (combRD_locDiff_dt_self E P ht)
  have h1 : aeval θ (derivative R) • D θ = 1 := by
    rw [← Derivation.map_aeval, hR, hDt]
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  calc Ideal.Quotient.mk (Ideal.span {β}) (aeval θ (derivative (minpoly 𝕆 θ)))
      = aeval θ (derivative (minpoly 𝕆 θ)) • (1 : ↥(combRD_OE E) ⧸ Ideal.span {β}) := by
        rw [← Ideal.Quotient.algebraMap_eq, Algebra.algebraMap_eq_smul_one]
    _ = aeval θ (derivative (minpoly 𝕆 θ)) • (aeval θ (derivative R) • D θ) := by rw [h1]
    _ = aeval θ (derivative R) • (aeval θ (derivative (minpoly 𝕆 θ)) • D θ) := by
        rw [smul_smul, smul_smul, mul_comm]
    _ = 0 := by rw [hQ, smul_zero]

omit [FiniteDimensional 𝕃 E] in
/-- If `O_E = 𝕆[θ]` then `E = 𝕃[θ]` (`E` is the localisation of `O_E` at `𝕆 ∖ {0}`). -/
theorem combRD_locDiff_adjoin_field (θ : ↥(combRD_OE E)) (hθ : Algebra.adjoin 𝕆 {θ} = ⊤) :
    Algebra.adjoin 𝕃 {algebraMap ↥(combRD_OE E) E θ} = ⊤ := by
  have := IsIntegralClosure.isLocalization 𝕆 𝕃 E ↥(combRD_OE E)
  rw [eq_top_iff]
  intro y _
  obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Algebra.algebraMapSubmonoid ↥(combRD_OE E) (nonZeroDivisors 𝕆)) y
  obtain ⟨c, hc, hcs⟩ := s.2
  have hx : algebraMap ↥(combRD_OE E) E x ∈
      Algebra.adjoin 𝕃 {algebraMap ↥(combRD_OE E) E θ} := by
    have hmem : x ∈ (aeval (R := 𝕆) θ).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval, hθ]
      trivial
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).mp hmem
    rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap 𝕃]
    exact aeval_mem_adjoin_singleton 𝕃 _
  have hc0 : algebraMap 𝕃 E (algebraMap 𝕆 𝕃 c) ≠ 0 := by
    rw [_root_.map_ne_zero, ne_eq, IsFractionRing.to_map_eq_zero_iff]
    exact nonZeroDivisors.ne_zero hc
  have hs : algebraMap ↥(combRD_OE E) E s = algebraMap 𝕃 E (algebraMap 𝕆 𝕃 c) := by
    rw [← hcs, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hmk : IsLocalization.mk' E x s =
      algebraMap ↥(combRD_OE E) E x * algebraMap 𝕃 E (algebraMap 𝕆 𝕃 c)⁻¹ := by
    rw [IsLocalization.mk'_eq_iff_eq_mul, hs, map_inv₀, inv_mul_cancel_right₀ hc0]
  change IsLocalization.mk' E x s ∈ _
  rw [hmk]
  exact mul_mem hx (Subalgebra.algebraMap_mem _ _)

omit [FiniteDimensional 𝕃 E] in
/-- `Q'(θ) ≠ 0` for the minimal polynomial `Q` of `θ ∈ O_E` over `𝕆` (separability). -/
theorem combRD_locDiff_derivative_ne_zero (θ : ↥(combRD_OE E)) :
    aeval θ (derivative (minpoly 𝕆 θ)) ≠ 0 := by
  have hAx : IsIntegral 𝕆 θ := IsIntegralClosure.isIntegral 𝕆 E θ
  have hne : aeval (algebraMap ↥(combRD_OE E) E θ)
      (derivative (minpoly 𝕃 (algebraMap ↥(combRD_OE E) E θ))) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable _ _).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have : algebraMap ↥(combRD_OE E) E (aeval θ (derivative (minpoly 𝕆 θ))) ≠ 0 := by
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions 𝕃 E hAx, derivative_map,
      aeval_map_algebraMap, aeval_algebraMap_apply] at hne
  exact fun h ↦ this (by rw [h, map_zero])

end

end Ising3D
