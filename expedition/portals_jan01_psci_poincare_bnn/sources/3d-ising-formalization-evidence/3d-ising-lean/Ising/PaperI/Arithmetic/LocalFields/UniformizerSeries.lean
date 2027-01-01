import Ising.PaperI.Arithmetic.LocalFields.WeierstrassCoefficients

/-!
# `O_E = K₀⟦t⟧`: power series in a uniformiser (audit LOp1, l.3178-3184)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3178-3184: the
manuscript writes elements of `E` as power series in the uniformiser `t` over the residue
field ("`w = t^e ε(t)`", "`W(T) = T^e ε(T)` over the residue field", "division in the complete
power-series ring"), i.e. it uses `O_E ≅ k'⟦t⟧`. Here this identification is constructed for
the field `E` of `lem:local` (finite separable over `𝕃 = 𝔽₂((w))`, `O_E = combRD_OE E`, place
`P`, a uniformiser `t`), with the coefficient field `K₀ ⊆ O_E` of `CombQ2XWeierCoeff.lean`.

* `combQ2X_we_phi`: a ring homomorphism `φ : K₀⟦T⟧ → O_E` with `φ(c) = c` on `K₀` and
  `φ(T) = t` (`combQ2X_we_phi_C`, `combQ2X_we_phi_X`): `φ(Σ f_i Tⁱ) = Σ f_i tⁱ`, the
  `w`-adic limit (`O_E` is `w`-adically complete, Mathlib's `IsAdicComplete.liftRingHom`).
* For every ring homomorphism `Φ` with these two properties (`combQ2X_we_IsExpansion`):
  `Φ f ≡ Σ_{i<N} f_i tⁱ (mod tᴺ)` (`combQ2X_we_expansion_approx`), `v(Φ f) = exp(-ord f)`
  (`combQ2X_we_expansion_val`), `Φ` is bijective (`combQ2X_we_expansion_bijective`; surjective
  by Teichmüller digits), and `Φ` is unique (`combQ2X_we_expansion_unique`).
* `combQ2X_we_phiEquiv`: the ring isomorphism `K₀⟦T⟧ ≃+* O_E`, `T ↦ t`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries IsDedekindDomain

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

/-! ## Truncations of power series and of polynomials -/

/-- A polynomial is its truncation below `Tᴺ` plus a multiple of `Tᴺ`. -/
theorem combQ2X_we_trunc_split {R : Type*} [CommRing R] (G : Polynomial R) (N : ℕ) :
    ∃ H : Polynomial R, G = trunc N (G : PowerSeries R) + Polynomial.X ^ N * H := by
  obtain ⟨H, hH⟩ : Polynomial.X ^ N ∣ G - trunc N (G : PowerSeries R) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_trunc, Polynomial.coeff_coe]
    simp [hd]
  exact ⟨H, by rw [← hH]; ring⟩

/-- Truncations below `Tᴺ` and `Tᴹ` (`N ≤ M`) differ by a multiple of `Tᴺ`. -/
theorem combQ2X_we_trunc_le {R : Type*} [CommRing R] (f : PowerSeries R) {N M : ℕ}
    (h : N ≤ M) : ∃ H : Polynomial R, trunc M f = trunc N f + Polynomial.X ^ N * H := by
  obtain ⟨H, hH⟩ : Polynomial.X ^ N ∣ trunc M f - trunc N f := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_trunc, coeff_trunc]
    simp [hd, show d < M by omega]
  exact ⟨H, by rw [← hH]; ring⟩

/-- A power series is its truncation below `Tᴺ` plus a multiple of `Tᴺ`. -/
theorem combQ2X_we_series_split {R : Type*} [CommRing R] (f : PowerSeries R) (N : ℕ) :
    ∃ h : PowerSeries R, f = (trunc N f : PowerSeries R) + X ^ N * h := by
  obtain ⟨h, hh⟩ : X ^ N ∣ f - (trunc N f : PowerSeries R) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, coeff_trunc]
    simp [hm]
  exact ⟨h, by rw [← hh]; ring⟩

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-! ## Valuations in `O_E` -/

/-- The uniformiser `t` as an element of `O_E`. -/
def combQ2X_we_unif (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) : ↥(combRD_OE E) :=
  ⟨t, combRD_locDiff_mem_of_val E P (by rw [ht]; exact WithZero.exp_le_one_iff.2 (by norm_num))⟩

/-- `v(t) = exp(-1)` in `O_E`. -/
theorem combQ2X_we_unif_val (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) :
    P.intValuation (combQ2X_we_unif E P ht) = WithZero.exp (-1) := by
  rw [combRD_locDiff_intVal]
  exact ht

/-- `v(tᴺ z) ≤ exp(-1)ᴺ` for `z ∈ O_E`. -/
theorem combQ2X_we_val_unif_mul (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (N : ℕ) (z : ↥(combRD_OE E)) :
    P.intValuation (combQ2X_we_unif E P ht ^ N * z) ≤ WithZero.exp (-1) ^ N := by
  rw [map_mul, map_pow, combQ2X_we_unif_val]
  exact mul_le_of_le_one_right' (P.intValuation_le_one z)

/-- `t`-adic separation: if `v(x - y) ≤ exp(-1)ᴺ` for every `N`, then `x = y`. -/
theorem combQ2X_we_eq_of_val (P : HeightOneSpectrum ↥(combRD_OE E)) {x y : ↥(combRD_OE E)}
    (h : ∀ N : ℕ, P.intValuation (x - y) ≤ WithZero.exp (-1) ^ N) : x = y := by
  by_contra hne
  have hv : P.intValuation (x - y) ≠ 0 :=
    P.intValuation_ne_zero _ (sub_ne_zero.2 hne)
  obtain ⟨a, ha⟩ : ∃ a : ℤ, P.intValuation (x - y) = WithZero.exp a :=
    ⟨_, (WithZero.exp_log hv).symm⟩
  have h1 := h ((-a).toNat + 1)
  rw [ha, ← WithZero.exp_nsmul, WithZero.exp_le_exp, smul_neg, nsmul_eq_mul, mul_one] at h1
  omega

/-! ## The ideal `J = w O_E` -/

/-- The ideal `J = w O_E` (`w = 1/x`). -/
def combQ2X_we_J : Ideal ↥(combRD_OE E) :=
  Ideal.span {algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X}

/-- `O_E` is `J`-adically complete. -/
theorem combQ2X_we_J_complete : IsAdicComplete (combQ2X_we_J E) ↥(combRD_OE E) := by
  have h := (IsAdicComplete.map_algebraMap_iff (Ideal.span {(PowerSeries.X : 𝕆)})
    ↥(combRD_OE E) (S := ↥(combRD_OE E))).2 (combRD_locPlace_isAdicComplete E)
  rwa [Ideal.map_span, Set.image_singleton] at h

/-- `y ∈ Jⁿ` iff `v(y) ≤ exp(-1)^{e n}`. -/
theorem combQ2X_we_mem_J_pow (P : HeightOneSpectrum ↥(combRD_OE E)) (n : ℕ)
    (y : ↥(combRD_OE E)) :
    y ∈ combQ2X_we_J E ^ n ↔ P.intValuation y ≤ WithZero.exp (-1) ^ (combRD_locE E P * n) := by
  rw [combQ2X_we_J, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hw : P.intValuation (algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X ^ n) =
      WithZero.exp (-1) ^ (combRD_locE E P * n) := by
    rw [map_pow, combRD_locDiff_intVal_X, ← pow_mul]
  have hw0 : algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X ^ n ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hw
    exact (pow_ne_zero _ WithZero.exp_ne_zero) hw.symm
  constructor
  · rintro ⟨z, rfl⟩
    rw [map_mul, hw]
    exact mul_le_of_le_one_right' (P.intValuation_le_one z)
  · intro h
    obtain ⟨z, hz⟩ := combRD_locDiff_dvd_of_val E P hw0 (h.trans hw.ge)
    exact ⟨z, hz⟩

/-- `t^{e n} z ∈ Jⁿ`. -/
theorem combQ2X_we_unif_mem_J_pow (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (n : ℕ) (z : ↥(combRD_OE E)) :
    combQ2X_we_unif E P ht ^ (combRD_locE E P * n) * z ∈ combQ2X_we_J E ^ n :=
  (combQ2X_we_mem_J_pow E P n _).2 (combQ2X_we_val_unif_mul E P ht _ z)

/-! ## Truncated sums `s_N(f) = Σ_{i<N} f_i tⁱ` -/

/-- The truncated sum `s_N(f) = Σ_{i<N} f_i tⁱ ∈ O_E` of `f ∈ K₀⟦T⟧`. -/
def combQ2X_we_sN (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (N : ℕ)
    (f : PowerSeries ↥(combQ2X_we_K E P)) : ↥(combRD_OE E) :=
  (trunc N f).eval₂ (combQ2X_we_iota E P) (combQ2X_we_unif E P ht)

/-- For a polynomial `G`, `G(t) = s_N(G) + tᴺ z`. -/
theorem combQ2X_we_eval_sN (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (N : ℕ) (G : Polynomial ↥(combQ2X_we_K E P)) :
    ∃ z : ↥(combRD_OE E), G.eval₂ (combQ2X_we_iota E P) (combQ2X_we_unif E P ht) =
      combQ2X_we_sN E P ht N (G : PowerSeries ↥(combQ2X_we_K E P)) +
        combQ2X_we_unif E P ht ^ N * z := by
  obtain ⟨H, hH⟩ := combQ2X_we_trunc_split G N
  refine ⟨H.eval₂ (combQ2X_we_iota E P) (combQ2X_we_unif E P ht), ?_⟩
  conv_lhs => rw [hH]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, combQ2X_we_sN]

/-- `s_M(f) = s_N(f) + tᴺ z` for `N ≤ M`. -/
theorem combQ2X_we_sN_le (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (f : PowerSeries ↥(combQ2X_we_K E P)) {N M : ℕ}
    (h : N ≤ M) :
    ∃ z : ↥(combRD_OE E), combQ2X_we_sN E P ht M f =
      combQ2X_we_sN E P ht N f + combQ2X_we_unif E P ht ^ N * z := by
  obtain ⟨H, hH⟩ := combQ2X_we_trunc_le f h
  refine ⟨H.eval₂ (combQ2X_we_iota E P) (combQ2X_we_unif E P ht), ?_⟩
  rw [combQ2X_we_sN, hH, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    combQ2X_we_sN]

/-- `s_N(f) s_N(g) = s_N(f g) + tᴺ z`. -/
theorem combQ2X_we_sN_mul (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (N : ℕ) (f g : PowerSeries ↥(combQ2X_we_K E P)) :
    ∃ z : ↥(combRD_OE E), combQ2X_we_sN E P ht N f * combQ2X_we_sN E P ht N g =
      combQ2X_we_sN E P ht N (f * g) + combQ2X_we_unif E P ht ^ N * z := by
  obtain ⟨z, hz⟩ := combQ2X_we_eval_sN E P ht N (trunc N f * trunc N g)
  refine ⟨z, ?_⟩
  rw [Polynomial.eval₂_mul, Polynomial.coe_mul, combQ2X_we_sN, trunc_trunc_mul_trunc] at hz
  exact hz

/-- `1 = s_N(1) + tᴺ z`. -/
theorem combQ2X_we_sN_one (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (N : ℕ) :
    ∃ z : ↥(combRD_OE E), 1 = combQ2X_we_sN E P ht N 1 + combQ2X_we_unif E P ht ^ N * z := by
  obtain ⟨z, hz⟩ := combQ2X_we_eval_sN E P ht N 1
  rw [Polynomial.eval₂_one, Polynomial.coe_one] at hz
  exact ⟨z, hz⟩

/-! ## The homomorphism `φ : K₀⟦T⟧ → O_E` -/

/-- The truncations `f ↦ s_{e n}(f) mod Jⁿ`, ring homomorphisms `K₀⟦T⟧ → O_E/Jⁿ`. -/
def combQ2X_we_fn (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (n : ℕ) :
    PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E) ⧸ combQ2X_we_J E ^ n where
  toFun f := Ideal.Quotient.mk _ (combQ2X_we_sN E P ht (combRD_locE E P * n) f)
  map_one' := by
    obtain ⟨z, hz⟩ := combQ2X_we_sN_one E P ht (combRD_locE E P * n)
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    have h : combQ2X_we_sN E P ht (combRD_locE E P * n) 1 - 1 =
        -(combQ2X_we_unif E P ht ^ (combRD_locE E P * n) * z) := by
      linear_combination -hz
    rw [h]
    exact neg_mem (combQ2X_we_unif_mem_J_pow E P ht n z)
  map_mul' f g := by
    obtain ⟨z, hz⟩ := combQ2X_we_sN_mul E P ht (combRD_locE E P * n) f g
    rw [← map_mul, Ideal.Quotient.eq]
    have h : combQ2X_we_sN E P ht (combRD_locE E P * n) (f * g) -
        combQ2X_we_sN E P ht (combRD_locE E P * n) f *
          combQ2X_we_sN E P ht (combRD_locE E P * n) g =
        -(combQ2X_we_unif E P ht ^ (combRD_locE E P * n) * z) := by
      linear_combination -hz
    rw [h]
    exact neg_mem (combQ2X_we_unif_mem_J_pow E P ht n z)
  map_zero' := by
    simp only [combQ2X_we_sN, map_zero, Polynomial.eval₂_zero]
  map_add' f g := by
    rw [← RingHom.map_add, combQ2X_we_sN, combQ2X_we_sN, combQ2X_we_sN, map_add,
      Polynomial.eval₂_add]

/-- The truncations are compatible. -/
theorem combQ2X_we_fn_compat (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (combQ2X_we_J E) hle).comp (combQ2X_we_fn E P ht n) =
      combQ2X_we_fn E P ht m := by
  refine RingHom.ext fun f ↦ ?_
  obtain ⟨z, hz⟩ := combQ2X_we_sN_le E P ht f (Nat.mul_le_mul_left (combRD_locE E P) hle)
  rw [RingHom.comp_apply]
  change Ideal.Quotient.factor _ (Ideal.Quotient.mk _ _) = Ideal.Quotient.mk _ _
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq, hz, add_sub_cancel_left]
  exact combQ2X_we_unif_mem_J_pow E P ht m z

/-- **The expansion homomorphism** `φ : K₀⟦T⟧ → O_E`, `Σ f_i Tⁱ ↦ Σ f_i tⁱ` (the `w`-adic
limit of the truncated sums). -/
def combQ2X_we_phi (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) :
    PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E) :=
  haveI := combQ2X_we_J_complete E
  IsAdicComplete.liftRingHom (combQ2X_we_J E) (combQ2X_we_fn E P ht)
    (fun hle ↦ combQ2X_we_fn_compat E P ht hle)

/-- `φ f ≡ s_{e n}(f) (mod Jⁿ)`. -/
theorem combQ2X_we_phi_sub_mem (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (n : ℕ) (f : PowerSeries ↥(combQ2X_we_K E P)) :
    combQ2X_we_phi E P ht f - combQ2X_we_sN E P ht (combRD_locE E P * n) f ∈
      combQ2X_we_J E ^ n := by
  have := combQ2X_we_J_complete E
  rw [← Ideal.Quotient.eq]
  exact IsAdicComplete.mk_liftRingHom (combQ2X_we_J E) (combQ2X_we_fn E P ht)
    (fun hle ↦ combQ2X_we_fn_compat E P ht hle) n f

/-- The ramification index is positive: `e ≥ 1`. -/
theorem combQ2X_we_e_pos (P : HeightOneSpectrum ↥(combRD_OE E)) : 1 ≤ combRD_locE E P := by
  by_contra h
  have h0 : combRD_locE E P = 0 := by omega
  have := combRD_loc_val_w E P
  rw [h0, Nat.cast_zero, neg_zero, WithZero.exp_zero] at this
  have hP : algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X ∈ P.asIdeal := by
    have hX : PowerSeries.X ∈ P.asIdeal.under 𝕆 := by
      rw [combRD_locPlace_under, combRD_locPlace_maximalIdeal]
      exact Ideal.mem_span_singleton_self _
    exact hX
  have h1 := (P.intValuation_lt_one_iff_mem _).2 hP
  rw [combRD_locDiff_intVal_X, h0, pow_zero] at h1
  exact lt_irrefl _ h1

/-- `φ f ≡ s_N(f) (mod tᴺ)` in valuation form. -/
theorem combQ2X_we_phi_approx (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (N : ℕ) (f : PowerSeries ↥(combQ2X_we_K E P)) :
    P.intValuation (combQ2X_we_phi E P ht f - combQ2X_we_sN E P ht N f) ≤
      WithZero.exp (-1) ^ N := by
  have he := combQ2X_we_e_pos E P
  obtain ⟨z, hz⟩ := combQ2X_we_sN_le E P ht f (N := N) (M := combRD_locE E P * N)
    (Nat.le_mul_of_pos_left N he)
  have h1 := (combQ2X_we_mem_J_pow E P N _).1 (combQ2X_we_phi_sub_mem E P ht N f)
  have h2 : combQ2X_we_phi E P ht f - combQ2X_we_sN E P ht N f =
      (combQ2X_we_phi E P ht f - combQ2X_we_sN E P ht (combRD_locE E P * N) f) +
        combQ2X_we_unif E P ht ^ N * z := by
    rw [hz]
    ring
  rw [h2]
  refine (Valuation.map_add_le _ ?_ (combQ2X_we_val_unif_mul E P ht N z))
  exact h1.trans (pow_le_pow_right_of_le_one' (WithZero.exp_le_one_iff.2 (by norm_num))
    (Nat.le_mul_of_pos_left N he))

/-- `φ` is the identity on the coefficient field: `φ(c) = c`. -/
theorem combQ2X_we_phi_C (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (c : ↥(combQ2X_we_K E P)) :
    combQ2X_we_phi E P ht (C c) = combQ2X_we_iota E P c := by
  apply combQ2X_we_eq_of_val E P
  intro N
  have h := combQ2X_we_phi_approx E P ht (N + 1) (C c)
  rw [combQ2X_we_sN, trunc_C, Polynomial.eval₂_C] at h
  exact h.trans (pow_le_pow_right_of_le_one' (WithZero.exp_le_one_iff.2 (by norm_num))
    (Nat.le_succ N))

/-- `φ(T) = t`. -/
theorem combQ2X_we_phi_X (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) :
    combQ2X_we_phi E P ht X = combQ2X_we_unif E P ht := by
  apply combQ2X_we_eq_of_val E P
  intro N
  have h := combQ2X_we_phi_approx E P ht (N + 2) X
  rw [combQ2X_we_sN, trunc_X, Polynomial.eval₂_X] at h
  exact h.trans (pow_le_pow_right_of_le_one' (WithZero.exp_le_one_iff.2 (by norm_num))
    (by omega))

/-! ## Expansion homomorphisms -/

/-- `Φ : K₀⟦T⟧ → O_E` is an *expansion homomorphism at `t`*: `Φ(c) = c` on `K₀` and
`Φ(T) = t`. -/
def combQ2X_we_IsExpansion (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    (Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)) : Prop :=
  (∀ c : ↥(combQ2X_we_K E P), Φ (C c) = combQ2X_we_iota E P c) ∧ Φ X = combQ2X_we_unif E P ht

/-- `φ` is an expansion homomorphism. -/
theorem combQ2X_we_phi_isExpansion (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) :
    combQ2X_we_IsExpansion E P ht (combQ2X_we_phi E P ht) :=
  ⟨combQ2X_we_phi_C E P ht, combQ2X_we_phi_X E P ht⟩

/-- An expansion homomorphism evaluates polynomials: `Φ(G) = G(t)`. -/
theorem combQ2X_we_expansion_coe (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) (G : Polynomial ↥(combQ2X_we_K E P)) :
    Φ (G : PowerSeries ↥(combQ2X_we_K E P)) =
      G.eval₂ (combQ2X_we_iota E P) (combQ2X_we_unif E P ht) := by
  have hC : Φ.comp (C (R := ↥(combQ2X_we_K E P))) = combQ2X_we_iota E P :=
    RingHom.ext hΦ.1
  rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂, hC, hΦ.2]

/-- **Expansion** (`Φ f = Σ f_i tⁱ`): `Φ f = s_N(f) + tᴺ z` with `z ∈ O_E`, for every `N`. -/
theorem combQ2X_we_expansion_approx (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) (N : ℕ) (f : PowerSeries ↥(combQ2X_we_K E P)) :
    ∃ z : ↥(combRD_OE E),
      Φ f = combQ2X_we_sN E P ht N f + combQ2X_we_unif E P ht ^ N * z := by
  obtain ⟨h, hh⟩ := combQ2X_we_series_split f N
  refine ⟨Φ h, ?_⟩
  conv_lhs => rw [hh]
  rw [map_add, map_mul, map_pow, hΦ.2, combQ2X_we_expansion_coe E P ht hΦ, combQ2X_we_sN]

/-- **Uniqueness of the expansion homomorphism.** -/
theorem combQ2X_we_expansion_unique (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ Φ' : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) (hΦ' : combQ2X_we_IsExpansion E P ht Φ') :
    Φ = Φ' := by
  refine RingHom.ext fun f ↦ combQ2X_we_eq_of_val E P fun N ↦ ?_
  obtain ⟨z, hz⟩ := combQ2X_we_expansion_approx E P ht hΦ N f
  obtain ⟨z', hz'⟩ := combQ2X_we_expansion_approx E P ht hΦ' N f
  rw [hz, hz', add_sub_add_left_eq_sub, ← mul_sub]
  exact combQ2X_we_val_unif_mul E P ht N _

/-- **`v(Φ f) = exp(-ord f)`** for `f ≠ 0` (the valuation of `E` restricted to `K₀⟦t⟧` is the
`t`-adic order). -/
theorem combQ2X_we_expansion_val (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) {f : PowerSeries ↥(combQ2X_we_K E P)}
    (hf : f ≠ 0) : P.intValuation (Φ f) = WithZero.exp (-1) ^ f.order.toNat := by
  have hu0 : constantCoeff f.divXPowOrder ≠ 0 := by
    rw [constantCoeff_divXPowOrder]
    exact coeff_order hf
  obtain ⟨z, hz⟩ := combQ2X_we_expansion_approx E P ht hΦ 1 f.divXPowOrder
  have hs : combQ2X_we_sN E P ht 1 f.divXPowOrder =
      combQ2X_we_iota E P (constantCoeff f.divXPowOrder) := by
    rw [combQ2X_we_sN, show (1 : ℕ) = 0 + 1 from rfl, trunc_succ, trunc_zero', zero_add,
      Polynomial.eval₂_monomial, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
  have hu : P.intValuation (Φ f.divXPowOrder) = 1 := by
    have h1 : P.intValuation (combQ2X_we_unif E P ht ^ 1 * z) <
        P.intValuation (combQ2X_we_iota E P (constantCoeff f.divXPowOrder)) := by
      rw [combQ2X_we_iota_val E P hu0]
      refine lt_of_le_of_lt (combQ2X_we_val_unif_mul E P ht 1 z) ?_
      rw [pow_one]
      exact WithZero.exp_lt_one_iff.2 (by norm_num)
    rw [hz, hs, Valuation.map_add_eq_of_lt_left _ h1, combQ2X_we_iota_val E P hu0]
  conv_lhs => rw [← X_pow_order_mul_divXPowOrder (f := f)]
  rw [map_mul, map_mul, map_pow, map_pow, hΦ.2, combQ2X_we_unif_val, hu, mul_one]

/-- An expansion homomorphism is injective. -/
theorem combQ2X_we_expansion_injective (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) : Function.Injective Φ := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have := combQ2X_we_expansion_val E P ht hΦ hne
  rw [hf, map_zero] at this
  exact (pow_ne_zero _ WithZero.exp_ne_zero) this.symm

/-- Teichmüller digit: every `y ∈ O_E` is `c + t z` with `c ∈ K₀`, `z ∈ O_E`. -/
theorem combQ2X_we_digit (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (y : ↥(combRD_OE E)) :
    ∃ (c : ↥(combQ2X_we_K E P)) (z : ↥(combRD_OE E)),
      y = combQ2X_we_iota E P c + combQ2X_we_unif E P ht * z := by
  obtain ⟨c, hc⟩ := combQ2X_we_teich E P y
  have h0 : combQ2X_we_unif E P ht ≠ 0 := by
    intro h
    have := combQ2X_we_unif_val E P ht
    rw [h, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  obtain ⟨z, hz⟩ := combRD_locDiff_dvd_of_val E P h0
    ((combRD_locDiff_le_of_mem E P hc).trans (combQ2X_we_unif_val E P ht).ge)
  exact ⟨c, z, by rw [← hz]; ring⟩

/-- **An expansion homomorphism is surjective** (Teichmüller digits: `y = Σ c_n tⁿ`). -/
theorem combQ2X_we_expansion_surjective (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) : Function.Surjective Φ := by
  intro y
  choose dig sh hdig using combQ2X_we_digit E P ht
  set r : ℕ → ↥(combRD_OE E) := fun n ↦ sh^[n] y with hr
  set f : PowerSeries ↥(combQ2X_we_K E P) := PowerSeries.mk fun n ↦ dig (r n) with hf
  have key : ∀ N, y = combQ2X_we_sN E P ht N f + combQ2X_we_unif E P ht ^ N * r N := by
    intro N
    induction N with
    | zero => simp [combQ2X_we_sN, hr]
    | succ N ih =>
      have hrN : r (N + 1) = sh (r N) := Function.iterate_succ_apply' sh N y
      have hs : combQ2X_we_sN E P ht (N + 1) f = combQ2X_we_sN E P ht N f +
          combQ2X_we_iota E P (dig (r N)) * combQ2X_we_unif E P ht ^ N := by
        rw [combQ2X_we_sN, trunc_succ, Polynomial.eval₂_add, Polynomial.eval₂_monomial,
          coeff_mk, combQ2X_we_sN]
      rw [hs, hrN]
      have := hdig (r N)
      linear_combination ih + combQ2X_we_unif E P ht ^ N * this
  refine ⟨f, combQ2X_we_eq_of_val E P fun N ↦ ?_⟩
  obtain ⟨z, hz⟩ := combQ2X_we_expansion_approx E P ht hΦ N f
  have h : Φ f - y = combQ2X_we_unif E P ht ^ N * (z - r N) := by
    rw [hz]
    linear_combination -key N
  rw [h]
  exact combQ2X_we_val_unif_mul E P ht N _

/-- An expansion homomorphism is bijective. -/
theorem combQ2X_we_expansion_bijective (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) : Function.Bijective Φ :=
  ⟨combQ2X_we_expansion_injective E P ht hΦ, combQ2X_we_expansion_surjective E P ht hΦ⟩

/-- **`O_E ≅ K₀⟦t⟧`**: the ring isomorphism `K₀⟦T⟧ ≃+* O_E`, `T ↦ t`, identity on `K₀`. -/
def combQ2X_we_phiEquiv (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) :
    PowerSeries ↥(combQ2X_we_K E P) ≃+* ↥(combRD_OE E) :=
  RingEquiv.ofBijective (combQ2X_we_phi E P ht)
    (combQ2X_we_expansion_bijective E P ht (combQ2X_we_phi_isExpansion E P ht))

/-- The isomorphism `combQ2X_we_phiEquiv` is `φ`. -/
theorem combQ2X_we_phiEquiv_apply (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (f : PowerSeries ↥(combQ2X_we_K E P)) :
    combQ2X_we_phiEquiv E P ht f = combQ2X_we_phi E P ht f := rfl

end

end Ising3D
