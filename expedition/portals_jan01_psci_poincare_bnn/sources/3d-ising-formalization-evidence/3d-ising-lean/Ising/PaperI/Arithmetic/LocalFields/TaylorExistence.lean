import Ising.PaperI.Arithmetic.LocalFields.Taylor

/-!
# Taylor homomorphisms at a coordinate: existence, uniqueness, substitution (audit LOp1, LOp3)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3178-3181 and
l.3207-3213. `E` is a finite separable extension of `𝕃 = 𝔽₂((w))`, `w = 1/x`. A Taylor
homomorphism at `c ∈ E` is `combQX_IsTaylorAt E c ρ` (`ρ h = h(c + T)`, `CombQXLocTaylor.lean`).

Everything in this file is proved:

* `combQX_pbasis_at`: for `c ∉ E²`, every `g ∈ E` is `a² + b² c`;
* `combQX_taylorAt_exists`: for `c ∉ E²` (for instance a uniformiser `t`, or `w`, or `x`) a
  Taylor homomorphism at `c` exists, so the expansions `w(t(1 + T))`, `h(t(1 + T))` of the
  manuscript are defined;
* `combQX_taylorAt_unique`: it is unique, so these expansions are well defined;
* `combQX_lift_unique`: two ring homomorphisms `E → E⟦S⟧` lifting the identity and agreeing at
  `w` are equal;
* `combQX_loc_subst_identity` (LOp3, l.3211-3213): with `C` the compositional inverse of
  `B(T) = w(t(1 + T))/w(t) - 1`, `h(w(1 + S)) = h(t(1 + C(S)))`, that is
  `Σ_j w^j D_w^{[j]} h S^j = Σ_i t^i D_t^{[i]} h C(S)^i`; dividing by `h` gives the displayed
  identity `Σ_j w^j (D_w^{[j]} h / h) S^j = Σ_i h_i C(S)^i`.

## Proofs

*`p`-basis.* Take a uniformiser `t` and `c = a₀² + b₀² t` (`combRD_loc_pbasis`); `b₀ ≠ 0` since
`c ∉ E²`, so `t = (a₀/b₀)² + (1/b₀)² c` and `a² + b² t = (a + b a₀/b₀)² + (b/b₀)² c` in
characteristic two.

*Uniqueness.* Strong induction on `j`: `[T^j] ρ g = [T^j] ρ' g` for all `g`. For `j = 0` both
are `g`. For `g = a² + b² c`: `ρ g = (ρ a)² + (ρ b)² (c + T)`, and by `combRD_coeff_sq`
`[T^j]` of the right-hand side involves only `[T^i] ρ a`, `[T^i] ρ b` with `i ≤ j/2 < j`.

*Existence.* Let `τ` be the Taylor homomorphism for `x` (`combRD_taylor_exists`) and
`d = [Z¹] τ c`. `d ≠ 0`: otherwise write `x = a² + b² c`; then `1 = [Z¹] τ x = b² d = 0`.
Put `F = τ c - C c` (`F(0) = 0`, `[Z¹] F = d`), `Zs` its compositional inverse
(`combQX_inverse_exists`) and `ρ = substAlgHom ∘ τ` (substitution of `Zs`). Then `ρ h ≡ h` and
`ρ c = c + F(Zs) = c + T`.

*Substitution identity.* Both sides are ring homomorphisms `E → E⟦S⟧` in `h`
(`rescale w ∘ σ` and `substAlgHom ∘ rescale t ∘ ρ`), both lift the identity modulo `S`, and
they agree at `w`: `rescale w (C w + X) = C w + C w * X`, while
`(rescale t (ρ w)).subst C = (C w * (1 + B)).subst C = C w * (1 + X)` because
`B.subst C = X`. Conclude with `combQX_lift_unique` (on `𝕃`: `combRD_locTaylor_ext_base`; on
`E`: minimal polynomials and `combRD_locTaylor_root_unique`, as in `combRD_taylor_unique`).
The identity does not use that `t` is a uniformiser.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- **The `p`-basis at a non-square**: if `c ∈ E` is not a square, every `g ∈ E` is
`a² + b² c` (`E = E² ⊕ E² c`). -/
theorem combQX_pbasis_at (c : E) (hc : ∀ a : E, a ^ 2 ≠ c) (g : E) :
    ∃ a b : E, g = a ^ 2 + b ^ 2 * c := by
  have h2 : (2 : E) = 0 := combRD_locPlace_two_eq_zero E
  obtain ⟨P, -⟩ := combRD_loc_unique_place E
  obtain ⟨t, ht⟩ := combRD_loc_exists_uniformizer E P
  obtain ⟨a₀, b₀, hc0⟩ := combRD_loc_pbasis E P ht c
  have hb₀ : b₀ ≠ 0 := by
    rintro rfl
    exact hc a₀ (by rw [hc0]; ring)
  obtain ⟨a, b, rfl⟩ := combRD_loc_pbasis E P ht g
  have hbb : b₀⁻¹ * b₀ = 1 := inv_mul_cancel₀ hb₀
  refine ⟨a + b * a₀ * b₀⁻¹, b * b₀⁻¹, ?_⟩
  rw [hc0]
  linear_combination (-(a * b * a₀ * b₀⁻¹ + b ^ 2 * a₀ ^ 2 * b₀⁻¹ ^ 2)) * h2 +
    (-(b ^ 2 * t * (b₀⁻¹ * b₀ + 1))) * hbb

set_option linter.unusedSectionVars false in
/-- Two ring homomorphisms `E → E⟦S⟧` that lift the identity modulo `S` and agree at
`w = 1/x` are equal (the argument of `combRD_taylor_unique`). -/
theorem combQX_lift_unique (φ φ' : E →+* PowerSeries E)
    (h0 : ∀ h : E, constantCoeff (φ h) = h) (h0' : ∀ h : E, constantCoeff (φ' h) = h)
    (hw : φ (algebraMap 𝕃 E combRD_ww) = φ' (algebraMap 𝕃 E combRD_ww)) : φ = φ' := by
  have hxw : algebraMap 𝕃 E combRD_xw * algebraMap 𝕃 E combRD_ww = 1 := by
    rw [← map_mul, combRD_locTaylor_xw_mul_ww, map_one]
  have hx : φ (algebraMap 𝕃 E combRD_xw) = φ' (algebraMap 𝕃 E combRD_xw) := by
    have h1 : φ (algebraMap 𝕃 E combRD_xw) * φ (algebraMap 𝕃 E combRD_ww) = 1 := by
      rw [← map_mul, hxw, map_one]
    have h2 : φ' (algebraMap 𝕃 E combRD_xw) * φ' (algebraMap 𝕃 E combRD_ww) = 1 := by
      rw [← map_mul, hxw, map_one]
    calc φ (algebraMap 𝕃 E combRD_xw)
        = φ (algebraMap 𝕃 E combRD_xw) *
            (φ' (algebraMap 𝕃 E combRD_xw) * φ' (algebraMap 𝕃 E combRD_ww)) := by
          rw [h2, mul_one]
      _ = (φ (algebraMap 𝕃 E combRD_xw) * φ (algebraMap 𝕃 E combRD_ww)) *
            φ' (algebraMap 𝕃 E combRD_xw) := by
          rw [hw]
          ring
      _ = φ' (algebraMap 𝕃 E combRD_xw) := by rw [h1, one_mul]
  have hbase : φ.comp (algebraMap 𝕃 E) = φ'.comp (algebraMap 𝕃 E) :=
    combRD_locTaylor_ext_base _ _ (fun f ↦ h0 _) (fun f ↦ h0' _) (by
      rw [RingHom.comp_apply, RingHom.comp_apply, hx])
  have hc : (constantCoeff (R := E)).comp (φ.comp (algebraMap 𝕃 E)) = algebraMap 𝕃 E := by
    ext f
    exact h0 _
  have hroot : ∀ (σ : E →+* PowerSeries E) (h : E),
      ((minpoly 𝕃 h).map (σ.comp (algebraMap 𝕃 E))).eval (σ h) = 0 := by
    intro σ h
    rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval,
      map_zero]
  ext1 h
  refine combRD_locTaylor_root_unique _ (hroot φ h) ?_ (by rw [h0, h0']) ?_
  · rw [hbase]
    exact hroot φ' h
  · rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.hom_eval₂, hc, h0,
      ← Polynomial.aeval_def]
    exact (Algebra.IsSeparable.isSeparable 𝕃 h).aeval_derivative_ne_zero (minpoly.aeval 𝕃 h)

/-- **Uniqueness of the Taylor homomorphism at a coordinate**: for `c ∈ E` that is not a
square, two Taylor homomorphisms at `c` coincide. -/
theorem combQX_taylorAt_unique (c : E) (hc : ∀ a : E, a ^ 2 ≠ c) (ρ ρ' : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E c ρ) (hρ' : combQX_IsTaylorAt E c ρ') : ρ = ρ' := by
  have : CharP E 2 := combRD_locDiff_charP E
  have key : ∀ j : ℕ, ∀ g : E, coeff j (ρ g) = coeff j (ρ' g) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j IH =>
    intro g
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hρ.1, hρ'.1]
    have hsq : ∀ m, m ≤ j → ∀ f : E, coeff m (ρ f ^ 2) = coeff m (ρ' f ^ 2) := by
      intro m hm f
      rw [combRD_coeff_sq, combRD_coeff_sq]
      split_ifs with he
      · obtain ⟨k, rfl⟩ := he
        rw [← two_mul, Nat.mul_div_cancel_left k two_pos, IH k (by omega) f]
      · rfl
    obtain ⟨a, b, rfl⟩ := combQX_pbasis_at E c hc g
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have e : ∀ τ : E →+* PowerSeries E, combQX_IsTaylorAt E c τ →
        coeff (i + 1) (τ (a ^ 2 + b ^ 2 * c)) =
          coeff (i + 1) (τ a ^ 2) + (coeff (i + 1) (τ b ^ 2) * c + coeff i (τ b ^ 2)) := by
      intro τ hτ
      simp only [map_add, map_mul, map_pow, hτ.2, mul_add, coeff_mul_C, coeff_succ_mul_X]
    rw [e ρ hρ, e ρ' hρ', hsq (i + 1) le_rfl a, hsq (i + 1) le_rfl b, hsq i (by omega) b]
  exact RingHom.ext fun g ↦ PowerSeries.ext fun j ↦ key j g

/-- **Existence of the Taylor homomorphism at a coordinate** (l.3180: the expansion
`w(t(1 + T))` is defined): for `c ∈ E` that is not a square (a uniformiser, `w`, `x`, …) there
is a ring homomorphism `ρ : E → E⟦T⟧` with `ρ h ≡ h (mod T)` and `ρ c = c + T`. -/
theorem combQX_taylorAt_exists (c : E) (hc : ∀ a : E, a ^ 2 ≠ c) :
    ∃ ρ : E →+* PowerSeries E, combQX_IsTaylorAt E c ρ := by
  have : CharP E 2 := combRD_locDiff_charP E
  obtain ⟨τ, hτ⟩ := combRD_taylor_exists E
  -- the derivative `d = [Z¹] τ c` does not vanish
  have hd : coeff 1 (τ c) ≠ 0 := by
    intro hd0
    obtain ⟨a, b, hab⟩ := combQX_pbasis_at E c hc (algebraMap 𝕃 E combRD_xw)
    have h1 : coeff 1 (τ (algebraMap 𝕃 E combRD_xw)) = 1 := by
      rw [hτ.2, map_add, coeff_C, coeff_one_X]
      simp
    have h2 : coeff 1 (τ (a ^ 2 + b ^ 2 * c)) = 0 := by
      rw [map_add, map_mul, map_pow, map_pow, map_add, coeff_one_mul, hd0, combRD_coeff_sq,
        combRD_coeff_sq]
      simp
    rw [hab, h2] at h1
    exact zero_ne_one h1
  set F : PowerSeries E := τ c - C c with hF
  have hF0 : constantCoeff F = 0 := by rw [hF, map_sub, hτ.1, constantCoeff_C, sub_self]
  have hF1 : coeff 1 F ≠ 0 := by
    rw [hF, map_sub, coeff_C]
    simpa using hd
  obtain ⟨Zs, hZ0, hFZ⟩ := combQX_inverse_exists F hF0 hF1
  have hsub : HasSubst Zs := HasSubst.of_constantCoeff_zero' hZ0
  let Ψ : PowerSeries E →ₐ[E] PowerSeries E := substAlgHom hsub
  have hΨ : ∀ f : PowerSeries E, Ψ f = f.subst Zs := fun f ↦ by
    show substAlgHom hsub f = f.subst Zs
    rw [coe_substAlgHom]
  have hΨC : ∀ a : E, Ψ (C a) = C a := fun a ↦ by
    have := Ψ.commutes a
    rwa [PowerSeries.algebraMap_eq] at this
  refine ⟨(Ψ : PowerSeries E →+* PowerSeries E).comp τ, fun h ↦ ?_, ?_⟩
  · have h1 := constantCoeff_subst_of_constantCoeff_zero hZ0 (τ h)
    rw [hτ.1] at h1
    show constantCoeff (Ψ (τ h)) = h
    rw [hΨ]
    exact h1
  · show Ψ (τ c) = C c + X
    have e : τ c = C c + F := by rw [hF]; ring
    rw [e, map_add, hΨC, hΨ F]
    congr 1

/-- **The substitution identity** (LOp3, l.3211-3213). Let `ρ` be a Taylor homomorphism at
`t`, `σ` a Taylor homomorphism at `w = 1/x`, `B(T) = w(t(1 + T))/w(t) - 1` and `C` a series
with `C(0) = 0` and `B(C(S)) = S`. Then for every `h ∈ E`,
`Σ_j w^j D_w^{[j]} h S^j = Σ_i t^i D_t^{[i]} h C(S)^i`, i.e. `h(w(1 + S)) = h(t(1 + C(S)))`. -/
theorem combQX_loc_subst_identity {t : E} (ρ : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E t ρ) (σ : E →+* PowerSeries E)
    (hσ : combQX_IsTaylorAt E (algebraMap 𝕃 E combRD_ww) σ) (Cs : PowerSeries E)
    (hC0 : constantCoeff Cs = 0)
    (hBC : (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww)).subst Cs = X) (h : E) :
    combQX_normTaylor σ (algebraMap 𝕃 E combRD_ww) h = (combQX_normTaylor ρ t h).subst Cs := by
  have hw0 : algebraMap 𝕃 E combRD_ww ≠ 0 := fun h0 ↦
    combRD_loc_w_not_sq E 0 (by rw [h0, zero_pow two_ne_zero])
  have hsub : HasSubst Cs := HasSubst.of_constantCoeff_zero' hC0
  let Ψ : PowerSeries E →ₐ[E] PowerSeries E := substAlgHom hsub
  have hΨ : ∀ f : PowerSeries E, Ψ f = f.subst Cs := fun f ↦ by
    show substAlgHom hsub f = f.subst Cs
    rw [coe_substAlgHom]
  have hΨC : ∀ a : E, Ψ (C a) = C a := fun a ↦ by
    have := Ψ.commutes a
    rwa [PowerSeries.algebraMap_eq] at this
  have hc0 : ∀ (a : E) (f : PowerSeries E), constantCoeff (rescale a f) = constantCoeff f :=
    fun a f ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply]
  have key : (rescale (algebraMap 𝕃 E combRD_ww)).comp σ =
      (Ψ : PowerSeries E →+* PowerSeries E).comp ((rescale t).comp ρ) := by
    refine combQX_lift_unique E _ _ (fun g ↦ ?_) (fun g ↦ ?_) ?_
    · rw [RingHom.comp_apply, hc0, hσ.1]
    · have h1 := constantCoeff_subst_of_constantCoeff_zero hC0 (rescale t (ρ g))
      rw [hc0, hρ.1] at h1
      show constantCoeff (Ψ (rescale t (ρ g))) = g
      rw [hΨ]
      exact h1
    · show rescale (algebraMap 𝕃 E combRD_ww) (σ (algebraMap 𝕃 E combRD_ww)) =
        Ψ (rescale t (ρ (algebraMap 𝕃 E combRD_ww)))
      have hB : rescale t (ρ (algebraMap 𝕃 E combRD_ww)) =
          C (algebraMap 𝕃 E combRD_ww) *
            (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww) + 1) := by
        rw [combQX_locB, combQX_normTaylor, sub_add_cancel, ← mul_assoc, ← map_mul,
          mul_inv_cancel₀ hw0, map_one, one_mul]
      have hΨB : Ψ (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww)) = X := by
        rw [hΨ]
        exact hBC
      rw [hB, map_mul, map_add, map_one, hΨC, hΨB, hσ.2, map_add, rescale_X]
      have hCC : rescale (algebraMap 𝕃 E combRD_ww) (C (algebraMap 𝕃 E combRD_ww)) =
          C (algebraMap 𝕃 E combRD_ww) := by
        ext n
        rw [coeff_rescale, coeff_C]
        split_ifs with hn
        · rw [hn, pow_zero, one_mul]
        · rw [mul_zero]
      rw [hCC]
      ring
  have h1 := congrArg (fun φ : E →+* PowerSeries E ↦ φ h) key
  show rescale (algebraMap 𝕃 E combRD_ww) (σ h) = (rescale t (ρ h)).subst Cs
  rw [← hΨ]
  exact h1

end

end Ising3D
