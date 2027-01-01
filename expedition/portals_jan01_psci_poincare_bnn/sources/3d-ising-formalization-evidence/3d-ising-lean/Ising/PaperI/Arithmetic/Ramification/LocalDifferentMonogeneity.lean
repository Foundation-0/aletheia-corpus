import Ising.PaperI.Arithmetic.Ramification.LocalPlace

/-!
# Stage L2, helpers: `O_E` is monogenic over `𝔽₂[[w]]`

Helpers for `combRD_loc_monogenic` (`CombRDLocDiff.lean`), following Serre, *Local Fields*,
III §6 Prop. 12. Let `P` be the place of `E` (`combRD_loc_unique_place`), `v = v_P`.

* `O_E = {x : v(x) ≤ 1}` (`combRD_locDiff_mem_of_val`), so `v(z) ≤ v(d)` gives `d ∣ z` in
  `O_E` (`combRD_locDiff_dvd_of_val`).
* The residue field `O_E/P` is finite (`combRD_locDiff_finite_residue`); a generator `γ` of its
  cyclic unit group, of order `m = q - 1` (odd: `m = -1` in `O_E/P`), lifts to `α` with
  `α^m ≡ 1`, `m α^(m-1) ≢ 0 (mod P)` (`combRD_locDiff_residue_gen`).
* Replacing `α` by `α + t` if needed, `π = θ^m - 1` is a uniformiser
  (`combRD_locDiff_gen_unif`).
* Every `u ∈ O_E` is congruent modulo `P^j` to an element of `𝕆[θ]`
  (`combRD_locDiff_approx`; expand in powers of `π` with digits `0` or `θ^n`), and for `j = e`
  this gives `O_E = 𝕆[θ] + w O_E`; Nakayama gives `O_E = 𝕆[θ]`
  (`combRD_locDiff_adjoin_eq_top`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Polynomial IsDedekindDomain

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

/-- Discreteness of `ℤᵐ⁰`: `x < exp n` implies `x ≤ exp (n - 1)`. -/
theorem combRD_locDiff_le_of_lt_exp {x : WithZero (Multiplicative ℤ)} {n : ℤ}
    (h : x < WithZero.exp n) : x ≤ WithZero.exp (n - 1) := by
  rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  simpa using h

/-- The image of the power series variable `X` in `E` is `w = combRD_ww`. -/
theorem combRD_locDiff_algebraMap_X (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E]
    [IsScalarTower 𝕆 𝕃 E] : algebraMap 𝕆 E PowerSeries.X = algebraMap 𝕃 E combRD_ww := by
  rw [IsScalarTower.algebraMap_apply 𝕆 𝕃 E, LaurentSeries.coe_algebraMap,
    HahnSeries.ofPowerSeries_X]
  rfl

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- Integrality is `v_P ≤ 1` (the place `P` is unique): `v_P(x) ≤ 1` implies `x ∈ O_E`. -/
theorem combRD_locDiff_mem_of_val (P : HeightOneSpectrum ↥(combRD_OE E)) {x : E}
    (hx : P.valuation E x ≤ 1) : x ∈ combRD_OE E := by
  obtain ⟨P0, hP0⟩ := combRD_loc_unique_place E
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E x (fun Q ↦ by
    rw [hP0 Q, ← hP0 P]; exact hx)
  exact y.2

/-- The integral valuation of `y ∈ O_E` is the valuation of `y` in `E`. -/
theorem combRD_locDiff_intVal (P : HeightOneSpectrum ↥(combRD_OE E)) (y : ↥(combRD_OE E)) :
    P.intValuation y = P.valuation E (y : E) :=
  (P.valuation_of_algebraMap y).symm

/-- Divisibility from valuations in `O_E`: if `v(z) ≤ v(d)` and `d ≠ 0` then `d ∣ z`. -/
theorem combRD_locDiff_dvd_of_val (P : HeightOneSpectrum ↥(combRD_OE E))
    {z d : ↥(combRD_OE E)} (hd : d ≠ 0) (h : P.intValuation z ≤ P.intValuation d) :
    ∃ y : ↥(combRD_OE E), z = d * y := by
  have hd' : (d : E) ≠ 0 := fun h0 ↦ hd (Subtype.ext h0)
  have hv : P.valuation E ((z : E) / d) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).mpr hd'), ← combRD_locDiff_intVal,
      ← combRD_locDiff_intVal]
    exact h
  refine ⟨⟨(z : E) / d, combRD_locDiff_mem_of_val E P hv⟩, Subtype.ext ?_⟩
  simp only [MulMemClass.coe_mul]
  field_simp

/-- Elements of `P` have valuation at most `exp(-1)`. -/
theorem combRD_locDiff_le_of_mem (P : HeightOneSpectrum ↥(combRD_OE E)) {y : ↥(combRD_OE E)}
    (hy : y ∈ P.asIdeal) : P.intValuation y ≤ WithZero.exp (-1) := by
  have := (P.intValuation_lt_one_iff_mem y).mpr hy
  exact combRD_locDiff_le_of_lt_exp (n := 0) (by simpa using this)

/-- The valuation of `w` computed in `O_E`: `v_P(w) = exp(-1)^e`. -/
theorem combRD_locDiff_intVal_X (P : HeightOneSpectrum ↥(combRD_OE E)) :
    P.intValuation (algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X) =
      WithZero.exp (-1) ^ combRD_locE E P := by
  rw [combRD_locDiff_intVal, ← WithZero.exp_nsmul]
  change P.valuation E (algebraMap 𝕆 E PowerSeries.X) = _
  rw [combRD_locDiff_algebraMap_X, combRD_loc_val_w]
  simp

/-- The residue field `O_E/P` is finite (it is finite over `𝔽₂[[w]]/(w) ≅ 𝔽₂`). -/
theorem combRD_locDiff_finite_residue (P : HeightOneSpectrum ↥(combRD_OE E)) :
    Finite (↥(combRD_OE E) ⧸ P.asIdeal) := by
  have : Module.Finite 𝕆 ↥(combRD_OE E) := IsIntegralClosure.finite 𝕆 𝕃 E _
  have := P.isMaximal
  have hunder : P.asIdeal.under 𝕆 = IsLocalRing.maximalIdeal 𝕆 :=
    IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under 𝕆 P.asIdeal)
  have : Finite (𝕆 ⧸ P.asIdeal.under 𝕆) := by
    rw [hunder]
    exact Finite.of_equiv _ PowerSeries.residueFieldOfPowerSeries.symm.toEquiv
  have : Module.Finite (𝕆 ⧸ P.asIdeal.under 𝕆) (↥(combRD_OE E) ⧸ P.asIdeal) :=
    Module.Finite.of_restrictScalars_finite 𝕆 _ _
  exact Module.finite_of_finite (𝕆 ⧸ P.asIdeal.under 𝕆)

/-- A lift `α` of a generator of the (cyclic) unit group of the residue field: with
`m = q - 1`, `α^m ≡ 1`, `m α^(m-1) ≢ 0`, and every `u ∈ O_E` is `≡ 0` or `≡ α^n` mod `P`. -/
theorem combRD_locDiff_residue_gen (P : HeightOneSpectrum ↥(combRD_OE E)) :
    ∃ (α : ↥(combRD_OE E)) (m : ℕ), α ^ m - 1 ∈ P.asIdeal ∧
      (m : ↥(combRD_OE E)) * α ^ (m - 1) ∉ P.asIdeal ∧
      ∀ u : ↥(combRD_OE E), u ∈ P.asIdeal ∨ ∃ n : ℕ, u - α ^ n ∈ P.asIdeal := by
  have : Finite (↥(combRD_OE E) ⧸ P.asIdeal) := combRD_locDiff_finite_residue E P
  have := P.isMaximal
  let _ : Field (↥(combRD_OE E) ⧸ P.asIdeal) := Ideal.Quotient.field _
  let _ := Fintype.ofFinite (↥(combRD_OE E) ⧸ P.asIdeal)
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_monoid_generator (α := (↥(combRD_OE E) ⧸ P.asIdeal)ˣ)
  obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective (γ : ↥(combRD_OE E) ⧸ P.asIdeal)
  refine ⟨α, Fintype.card (↥(combRD_OE E) ⧸ P.asIdeal) - 1, ?_, ?_, ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hα, map_one,
      FiniteField.pow_card_sub_one_eq_one _ γ.ne_zero, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, hα, map_natCast,
      Nat.cast_sub Fintype.card_pos, FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]
    simp [γ.ne_zero]
  · intro u
    by_cases hu : Ideal.Quotient.mk P.asIdeal u = 0
    · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mp hu)
    · right
      obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp (hγ (Units.mk0 _ hu))
      refine ⟨n, ?_⟩
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hα]
      have := congrArg Units.val hn
      rw [Units.val_pow_eq_pow_val, Units.val_mk0] at this
      rw [this, sub_self]

/-- A residue generator `θ` such that `π = θ^m - 1` is a uniformiser (`v(π) = exp(-1)`), and
every `u ∈ O_E` is `≡ 0` or `≡ θ^n` modulo `P`. -/
theorem combRD_locDiff_gen_unif (P : HeightOneSpectrum ↥(combRD_OE E)) :
    ∃ (θ : ↥(combRD_OE E)) (m : ℕ), P.intValuation (θ ^ m - 1) = WithZero.exp (-1) ∧
      ∀ u : ↥(combRD_OE E), u ∈ P.asIdeal ∨ ∃ n : ℕ, u - θ ^ n ∈ P.asIdeal := by
  obtain ⟨α, m, h1, h2, h3⟩ := combRD_locDiff_residue_gen E P
  obtain ⟨t, ht⟩ := combRD_loc_exists_uniformizer E P
  have htO : t ∈ combRD_OE E := combRD_locDiff_mem_of_val E P (by rw [ht]; simp)
  set τ : ↥(combRD_OE E) := ⟨t, htO⟩
  have hτ : P.intValuation τ = WithZero.exp (-1) := by rw [combRD_locDiff_intVal]; exact ht
  have hτP : τ ∈ P.asIdeal := by
    rw [← P.intValuation_lt_one_iff_mem, hτ]; simp
  have hx : P.intValuation (α ^ m - 1) ≤ WithZero.exp (-1) := combRD_locDiff_le_of_mem E P h1
  have hu : P.intValuation ((m : ↥(combRD_OE E)) * α ^ (m - 1)) = 1 :=
    le_antisymm (P.intValuation_le_one _)
      (not_lt.mp fun h ↦ h2 ((P.intValuation_lt_one_iff_mem _).mp h))
  rcases hx.eq_or_lt with hx | hx
  · exact ⟨α, m, hx, h3⟩
  refine ⟨α + τ, m, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := Polynomial.binomExpansion (X ^ m) α τ
    simp only [eval_pow, eval_X, derivative_X_pow, eval_mul, eval_C] at hk
    have hsum : (α + τ) ^ m - 1 = (m * α ^ (m - 1)) * τ + ((α ^ m - 1) + k * τ ^ 2) := by
      rw [hk]; ring
    have hk2 : P.intValuation (k * τ ^ 2) < WithZero.exp (-1) := by
      rw [map_mul, map_pow, hτ, sq, ← WithZero.exp_add]
      calc P.intValuation k * WithZero.exp (-1 + -1) ≤ 1 * WithZero.exp (-1 + -1) :=
            mul_le_mul_left (P.intValuation_le_one k) _
        _ < WithZero.exp (-1) := by rw [one_mul, WithZero.exp_lt_exp]; norm_num
    rw [hsum, Valuation.map_add_eq_of_lt_left]
    · rw [map_mul, hu, one_mul, hτ]
    · rw [map_mul, hu, one_mul, hτ]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hk2)
  · intro u
    rcases h3 u with h | ⟨n, hn⟩
    · exact Or.inl h
    right
    refine ⟨n, ?_⟩
    have hd : (α + τ) ^ n - α ^ n ∈ P.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_pow, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr hτP, add_zero, sub_self]
    have := sub_mem hn hd
    convert this using 1
    ring

/-- `π`-adic expansion: every `u ∈ O_E` is congruent modulo `P^j` to an element of `𝕆[θ]`. -/
theorem combRD_locDiff_approx (P : HeightOneSpectrum ↥(combRD_OE E)) {θ : ↥(combRD_OE E)}
    {m : ℕ} (hπ : P.intValuation (θ ^ m - 1) = WithZero.exp (-1))
    (hres : ∀ u : ↥(combRD_OE E), u ∈ P.asIdeal ∨ ∃ n : ℕ, u - θ ^ n ∈ P.asIdeal) (j : ℕ)
    (u : ↥(combRD_OE E)) :
    ∃ s ∈ Algebra.adjoin 𝕆 {θ}, P.intValuation (u - s) ≤ WithZero.exp (-1) ^ j := by
  induction j with
  | zero => exact ⟨0, zero_mem _, by simpa using P.intValuation_le_one _⟩
  | succ j ih =>
    obtain ⟨s, hs, hv⟩ := ih
    have hπ0 : (θ ^ m - 1) ^ j ≠ 0 := by
      refine pow_ne_zero _ fun h ↦ ?_
      rw [h, map_zero] at hπ
      exact WithZero.exp_ne_zero hπ.symm
    obtain ⟨y, hy⟩ := combRD_locDiff_dvd_of_val E P (z := u - s) hπ0
      (by rw [map_pow, hπ]; exact hv)
    have hθS : θ ∈ Algebra.adjoin 𝕆 {θ} := Algebra.self_mem_adjoin_singleton 𝕆 θ
    have hπS : θ ^ m - 1 ∈ Algebra.adjoin 𝕆 {θ} := sub_mem (pow_mem hθS _) (one_mem _)
    rcases hres y with hyP | ⟨n, hn⟩
    · refine ⟨s, hs, ?_⟩
      rw [hy, map_mul, map_pow, hπ, pow_succ]
      exact mul_le_mul_right (combRD_locDiff_le_of_mem E P hyP) _
    · refine ⟨s + (θ ^ m - 1) ^ j * θ ^ n,
        add_mem hs (mul_mem (pow_mem hπS _) (pow_mem hθS _)), ?_⟩
      have h : u - (s + (θ ^ m - 1) ^ j * θ ^ n) = (θ ^ m - 1) ^ j * (y - θ ^ n) := by
        linear_combination hy
      rw [h, map_mul, map_pow, hπ, pow_succ]
      exact mul_le_mul_right (combRD_locDiff_le_of_mem E P hn) _

/-- Nakayama: if every `u ∈ O_E` is congruent to an element of `𝕆[θ]` modulo `w O_E`, then
`O_E = 𝕆[θ]`. -/
theorem combRD_locDiff_adjoin_eq_top (P : HeightOneSpectrum ↥(combRD_OE E))
    {θ : ↥(combRD_OE E)}
    (happrox : ∀ u : ↥(combRD_OE E), ∃ s ∈ Algebra.adjoin 𝕆 {θ},
      P.intValuation (u - s) ≤ P.intValuation (algebraMap 𝕆 _ PowerSeries.X)) :
    Algebra.adjoin 𝕆 {θ} = ⊤ := by
  have : Module.Finite 𝕆 ↥(combRD_OE E) := IsIntegralClosure.finite 𝕆 𝕃 E _
  have hX0 : algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X ≠ 0 := by
    intro h
    have := combRD_locDiff_intVal_X E P
    rw [h, map_zero] at this
    exact (pow_ne_zero _ WithZero.exp_ne_zero) this.symm
  have key : (⊤ : Submodule 𝕆 ↥(combRD_OE E)) ≤
      Subalgebra.toSubmodule (Algebra.adjoin 𝕆 {θ}) ⊔ IsLocalRing.maximalIdeal 𝕆 • ⊤ := by
    intro u _
    obtain ⟨s, hs, hv⟩ := happrox u
    obtain ⟨r, hr⟩ := combRD_locDiff_dvd_of_val E P (z := u - s) hX0 hv
    rw [Submodule.mem_sup]
    refine ⟨s, hs, PowerSeries.X • r, Submodule.smul_mem_smul ?_ Submodule.mem_top, ?_⟩
    · rw [PowerSeries.maximalIdeal_eq_span_X]
      exact Ideal.mem_span_singleton_self _
    · rw [Algebra.smul_def, ← hr]
      ring
  have h := Submodule.le_of_le_smul_of_le_jacobson (Module.finite_def.mp inferInstance)
    (IsLocalRing.ringJacobson_eq_maximalIdeal 𝕆).ge key
  exact eq_top_iff.mpr fun x _ ↦ h Submodule.mem_top

/-- **`O_E` is monogenic** over `𝔽₂[[w]]` (assembled from the helpers above). -/
theorem combRD_locDiff_monogenic : ∃ θ : ↥(combRD_OE E), Algebra.adjoin 𝕆 {θ} = ⊤ := by
  obtain ⟨P, -⟩ := combRD_loc_unique_place E
  obtain ⟨θ, m, hπ, hres⟩ := combRD_locDiff_gen_unif E P
  refine ⟨θ, combRD_locDiff_adjoin_eq_top E P fun u ↦ ?_⟩
  obtain ⟨s, hs, hv⟩ := combRD_locDiff_approx E P hπ hres (combRD_locE E P) u
  exact ⟨s, hs, hv.trans (combRD_locDiff_intVal_X E P).ge⟩

end

end Ising3D
