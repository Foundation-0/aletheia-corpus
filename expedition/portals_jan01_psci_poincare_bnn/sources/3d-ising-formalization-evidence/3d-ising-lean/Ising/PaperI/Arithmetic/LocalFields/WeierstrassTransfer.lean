import Ising.PaperI.Arithmetic.LocalFields.WeierstrassDerivatives
import Ising.Shared.Isotropic.Partition.EisensteinPolynomial

/-!
# The Weierstrass division in the field `E` of `lem:local` (audit LOp1, l.3182-3190)

`manuscript/ising_obstructions_combined.tex`, proof of Lemma `lem:local`, l.3182-3190. Let
`E` be a finite separable extension of `𝕃 = 𝔽₂((w))` (`O_E = combRD_OE E`, place `P`,
ramification index `e`, different exponent `δ`), `t` a uniformiser, `K₀ ⊆ O_E` the coefficient
field (`CombQ2XWeierCoeff.lean`) and `Φ : K₀⟦T⟧ ≃ O_E` an expansion homomorphism
(`Φ(c) = c`, `Φ(T) = t`, `CombQ2XWeierIso.lean`). Let `W ∈ K₀⟦T⟧` be the expansion of `w`:
`Φ(W) = w`, i.e. `w = W(t)`.

* `combQ2X_we_W_order`: `W` has order `e` (`W(T) = T^e ε(T)`, `ε(0) ≠ 0`).
* `combQ2X_we_psi`: the embedding `ψ : K₀⟦w⟧ → O_E`, `g ↦ Φ(g(W)) = g(w)`, of the valuation
  ring of the unramified subextension `K₀((w))` ("the unramified subextension sharing the same
  residue field", l.3182): `ψ(w) = w`, `ψ(c) = c` on `K₀`, `ψ` restricts to the structure map
  on `𝔽₂⟦w⟧` (`combQ2X_we_psi_base`) and is injective. A polynomial `Q ∈ K₀⟦w⟧[T]` is
  evaluated at `t` along `ψ`: `Q(t) = Σ_i ψ(q_i) tⁱ` (`Polynomial.eval₂ ψ t`).
* `combQ2X_we_exists_Q_E`: a monic `Q` of degree `e` with `Q(t) = 0` exists.
* `combQ2X_we_division_E`: for any such `Q`, `Q` is minimal over `ψ(K₀⟦w⟧)` (no nonzero
  polynomial of degree `< e` vanishes at `t`), hence unique; Eisenstein;
  `W(T) - w = A(T) Q(T)` in `K₀⟦w⟧⟦T⟧` with `A ≡ ε (mod w)` a unit; `A(t)` is a unit of
  `O_E`; `W'(t) = A(t) Q_T(t)` in `O_E`; and `δ = v(Q_T(t)) = v(W'(t)) = v(dw/dt)`.

## Proof
The model theorem `combQX_weierstrass_division` (`k = K₀`) is transported along `Φ`:
`Φ(combQX_weierEval W Q) = Q(t)` (`combQ2X_we_eval_transfer`) and `Φ` is injective, so
`Q(t) = 0` in `E` iff it holds in the model. Existence and minimality are
`combQ2X_we_exists_Q` and `combQ2X_we_minimal` (`CombQ2XWeierModel.lean`). For `δ`:
`W'(t) = dw/dt` (`combQ2X_we_dw_dt`) has valuation `exp(-δ)` by the library's
`combQX_loc_dw_dt_val`, and `A(t)` is a unit, so `v(Q_T(t)) = v(W'(t)) = exp(-δ)`. (The
manuscript derives `δ = v(Q_T(t))` from the different formula of Stichtenoth; here the same
equality is obtained through the library's `δ = v(dw/dt)`, whose proof in `CombQXLocDiff.lean`
uses the different formula for a monogenic generator of `O_E`.)
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries IsDedekindDomain

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

omit [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E] in
/-- `w ∈ O_E` as an element of `E` is `combRD_ww`. -/
theorem combQ2X_we_w_coe :
    ((algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X : ↥(combRD_OE E)) : E) =
      algebraMap 𝕃 E combRD_ww :=
  combRD_locDiff_algebraMap_X E

/-- A unit of `O_E` has valuation one. -/
theorem combQ2X_we_val_unit (P : HeightOneSpectrum ↥(combRD_OE E)) {u : ↥(combRD_OE E)}
    (hu : IsUnit u) : P.valuation E (u : E) = 1 := by
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  have h := congrArg (fun x : ↥(combRD_OE E) ↦ P.valuation E (x : E)) hu'
  simp only [Subalgebra.coe_mul, map_mul, Subalgebra.coe_one, map_one] at h
  refine le_antisymm (P.valuation_le_one (K := E) u) ?_
  calc (1 : WithZero (Multiplicative ℤ)) = P.valuation E u * P.valuation E u' := h.symm
    _ ≤ P.valuation E u * 1 := mul_le_mul' le_rfl (P.valuation_le_one (K := E) u')
    _ = P.valuation E u := mul_one _

/-- **`W` has order `e`** (l.3178, `w = t^e ε(t)`): if `Φ(W) = w` for an expansion
homomorphism `Φ`, then `ord W = e`. -/
theorem combQ2X_we_W_order (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) {W : PowerSeries ↥(combQ2X_we_K E P)}
    (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww) : W.order = combRD_locE E P := by
  have hWO : Φ W = algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X :=
    Subtype.ext (by rw [hW, combQ2X_we_w_coe])
  have hv := combRD_locDiff_intVal_X E P
  have hW0 : W ≠ 0 := by
    intro h
    rw [← hWO, h, map_zero, map_zero] at hv
    exact (pow_ne_zero _ WithZero.exp_ne_zero) hv.symm
  have h1 := combQ2X_we_expansion_val E P ht hΦ hW0
  rw [hWO, hv, ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, WithZero.exp_inj] at h1
  simp only [smul_neg, nsmul_eq_mul, mul_one, neg_inj, Nat.cast_inj] at h1
  rw [h1, ENat.natCast_toNat (order_finite_iff_ne_zero.2 hW0).ne]

/-- The embedding `ψ : K₀⟦w⟧ → O_E`, `g ↦ Φ(g(W))`, of the valuation ring of the unramified
subextension `K₀((w))` of `E` (for `W(0) = 0`; `g(W)` is `PowerSeries.subst`). -/
def combQ2X_we_psi (P : HeightOneSpectrum ↥(combRD_OE E))
    (Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E))
    (W : PowerSeries ↥(combQ2X_we_K E P)) (hW0 : constantCoeff W = 0) :
    PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E) :=
  Φ.comp (combQX_lw_sub W hW0)

/-- `ψ(w) = w`. -/
theorem combQ2X_we_psi_X (P : HeightOneSpectrum ↥(combRD_OE E))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    {W : PowerSeries ↥(combQ2X_we_K E P)} (hW0 : constantCoeff W = 0)
    (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww) :
    combQ2X_we_psi E P Φ W hW0 X = algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X := by
  apply Subtype.ext
  rw [combQ2X_we_psi, RingHom.comp_apply, combQX_lw_sub_X, hW, combQ2X_we_w_coe]

/-- `ψ(c) = c` on the coefficient field. -/
theorem combQ2X_we_psi_C (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) {W : PowerSeries ↥(combQ2X_we_K E P)}
    (hW0 : constantCoeff W = 0) (c : ↥(combQ2X_we_K E P)) :
    combQ2X_we_psi E P Φ W hW0 (C c) = combQ2X_we_iota E P c := by
  rw [combQ2X_we_psi, RingHom.comp_apply, combQX_lw_sub_C, hΦ.1]

/-- The prime field `𝔽₂ → K₀` (the only ring homomorphism, `RingHom.ext_zmod`). -/
def combQ2X_we_prime (P : HeightOneSpectrum ↥(combRD_OE E)) : ZMod 2 →+* ↥(combQ2X_we_K E P) :=
  haveI : CharP E 2 := combRD_locDiff_charP E
  haveI : CharP ↥(combQ2X_we_K E P) 2 :=
    (combQ2X_we_K E P).subtype.charP Subtype.val_injective 2
  ZMod.castHom (dvd_refl 2) _

/-- **`ψ` extends the structure map** `𝔽₂⟦w⟧ → O_E`: `K₀⟦w⟧` contains `𝔽₂⟦w⟧` compatibly
(`ψ(g) = g(w)` for `g ∈ 𝔽₂⟦w⟧`, coefficients mapped by the ring homomorphism `σ : 𝔽₂ → K₀`,
e.g. `combQ2X_we_prime`). -/
theorem combQ2X_we_psi_base (P : HeightOneSpectrum ↥(combRD_OE E))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    {W : PowerSeries ↥(combQ2X_we_K E P)} (hW0 : constantCoeff W = 0)
    (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww) (σ : ZMod 2 →+* ↥(combQ2X_we_K E P)) (g : 𝕆) :
    combQ2X_we_psi E P Φ W hW0 (PowerSeries.map σ g) = algebraMap 𝕆 ↥(combRD_OE E) g := by
  set α : 𝕆 →+* ↥(combRD_OE E) := (combQ2X_we_psi E P Φ W hW0).comp
    (PowerSeries.map σ) with hα
  set β : 𝕆 →+* ↥(combRD_OE E) := algebraMap 𝕆 ↥(combRD_OE E) with hβ
  have hαX : α X = β X := by
    rw [hα, RingHom.comp_apply, map_X, combQ2X_we_psi_X E P hW0 hW]
  have hpoly : ∀ p : Polynomial (ZMod 2), α (p : 𝕆) = β (p : 𝕆) := by
    intro p
    rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂, Polynomial.hom_eval₂, hαX,
      RingHom.ext_zmod (α.comp (C (R := ZMod 2))) (β.comp (C (R := ZMod 2)))]
  change α g = β g
  have he := combQ2X_we_e_pos E P
  apply combQ2X_we_eq_of_val E P
  intro N
  obtain ⟨h, hh⟩ := combQ2X_we_series_split g N
  rw [hh, map_add, map_add, hpoly, map_mul, map_mul, map_pow, map_pow, hαX,
    add_sub_add_left_eq_sub, ← mul_sub, map_mul, map_pow, hβ, combRD_locDiff_intVal_X]
  calc (WithZero.exp (-1) ^ combRD_locE E P) ^ N * P.intValuation (α h - β h)
      ≤ (WithZero.exp (-1) ^ combRD_locE E P) ^ N * 1 :=
        mul_le_mul' le_rfl (P.intValuation_le_one _)
    _ ≤ WithZero.exp (-1) ^ N := by
        rw [mul_one]
        refine pow_le_pow_left' ?_ N
        calc WithZero.exp (-1) ^ combRD_locE E P ≤ WithZero.exp (-1) ^ 1 :=
              pow_le_pow_right_of_le_one' (WithZero.exp_le_one_iff.2 (by norm_num)) he
          _ = WithZero.exp (-1) := pow_one _

/-- `ψ` is injective. -/
theorem combQ2X_we_psi_injective (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) {W : PowerSeries ↥(combQ2X_we_K E P)}
    (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww) (hW0 : constantCoeff W = 0) :
    Function.Injective (combQ2X_we_psi E P Φ W hW0) := by
  have hord := combQ2X_we_W_order E P ht hΦ hW
  have he := combQ2X_we_e_pos E P
  rw [injective_iff_map_eq_zero]
  intro g hg
  rw [combQ2X_we_psi, RingHom.comp_apply,
    ← map_zero Φ] at hg
  have h0 := combQ2X_we_expansion_injective E P ht hΦ hg
  by_contra hne
  have := combQX_lw_order_sub he hord g hne
  rw [h0, order_zero] at this
  exact ENat.top_ne_natCast _ this

/-- **Transfer of evaluation**: `Φ(combQX_weierEval W Q) = Q(t) = Σ_i ψ(q_i) tⁱ`. -/
theorem combQ2X_we_eval_transfer (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) {W : PowerSeries ↥(combQ2X_we_K E P)}
    (hW0 : constantCoeff W = 0) (Q : Polynomial (PowerSeries ↥(combQ2X_we_K E P))) :
    Φ (combQX_weierEval W Q) =
      Q.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) := by
  rw [combQX_lw_weierEval_eq W hW0, Polynomial.hom_eval₂, hΦ.2, combQ2X_we_psi]

/-- **Existence of `Q` in `E`** (l.3182-3183): there is a monic `Q ∈ K₀⟦w⟧[T]` of degree `e`
with `Q(t) = 0`. -/
theorem combQ2X_we_exists_Q_E (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) {W : PowerSeries ↥(combQ2X_we_K E P)}
    (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww) (hW0 : constantCoeff W = 0) :
    ∃ Q : Polynomial (PowerSeries ↥(combQ2X_we_K E P)), Q.Monic ∧
      Q.natDegree = combRD_locE E P ∧
      Q.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) = 0 := by
  obtain ⟨Q, hQm, hQd, hQt⟩ := combQ2X_we_exists_Q W (combRD_locE E P) (combQ2X_we_e_pos E P)
    (combQ2X_we_W_order E P ht hΦ hW)
  refine ⟨Q, hQm, hQd, ?_⟩
  rw [← combQ2X_we_eval_transfer E P ht hΦ hW0, hQt, map_zero]

/-- `Q(t) = 0` in `E` iff it holds in the model (`Φ` is injective). -/
theorem combQ2X_we_eval_zero_iff (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) {W : PowerSeries ↥(combQ2X_we_K E P)}
    (hW0 : constantCoeff W = 0) (Q : Polynomial (PowerSeries ↥(combQ2X_we_K E P))) :
    Q.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) = 0 ↔
      combQX_weierEval W Q = 0 := by
  rw [← combQ2X_we_eval_transfer E P ht hΦ hW0, ← map_zero Φ]
  exact (combQ2X_we_expansion_injective E P ht hΦ).eq_iff

/-- **The Weierstrass division in `E`** (LOp1, l.3182-3190). For an expansion homomorphism
`Φ : K₀⟦T⟧ → O_E` at `t`, the expansion `W` of `w` (`Φ W = w`) and a monic `Q ∈ K₀⟦w⟧[T]` of
degree `e` with `Q(t) = 0` (coefficients read in `E` through `ψ`):
* `Q` is minimal: no nonzero `R ∈ K₀⟦w⟧[T]` of degree `< e` has `R(t) = 0`;
* `Q` is Eisenstein: `Q ≡ T^e (mod w)` and `Q(0)` has `w`-order one;
* `W(T) - w = A(T) Q(T)` in `K₀⟦w⟧⟦T⟧`, `A ≡ ε (mod w)` (`[w⁰]([Tⁿ] A) = [T^{n+e}] W`),
  `A` a unit, and `A(t) = Φ(combQX_weierEvalSeries W A)` a unit of `O_E`;
* `W'(t) = A(t) Q_T(t)` in `O_E`;
* `δ = v(Q_T(t)) = v(W'(t))`, i.e. both valuations are `exp(-δ)`. -/
theorem combQ2X_we_division_E (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    {Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E)}
    (hΦ : combQ2X_we_IsExpansion E P ht Φ) {W : PowerSeries ↥(combQ2X_we_K E P)}
    (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww) (hW0 : constantCoeff W = 0)
    (Q : Polynomial (PowerSeries ↥(combQ2X_we_K E P))) (hQm : Q.Monic)
    (hQd : Q.natDegree = combRD_locE E P)
    (hQt : Q.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) = 0) :
    (∀ R : Polynomial (PowerSeries ↥(combQ2X_we_K E P)), R.degree < combRD_locE E P →
      R.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) = 0 → R = 0) ∧
    (∀ i < combRD_locE E P, constantCoeff (Q.coeff i) = 0) ∧ coeff 1 (Q.coeff 0) ≠ 0 ∧
    ∃ A : PowerSeries (PowerSeries ↥(combQ2X_we_K E P)),
      PowerSeries.map (C (R := ↥(combQ2X_we_K E P))) W -
          C (X : PowerSeries ↥(combQ2X_we_K E P)) = A * (Q : PowerSeries _) ∧
      (∀ n, constantCoeff (coeff n A) = coeff (n + combRD_locE E P) W) ∧ IsUnit A ∧
      IsUnit (Φ (combQX_weierEvalSeries W A)) ∧
      Φ (PowerSeries.derivative W) = Φ (combQX_weierEvalSeries W A) *
        Q.derivative.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) ∧
      P.valuation E ((Q.derivative.eval₂ (combQ2X_we_psi E P Φ W hW0)
        (combQ2X_we_unif E P ht) : ↥(combRD_OE E)) : E) =
          WithZero.exp (-(combRD_locDelta E P : ℤ)) ∧
      P.valuation E (Φ (PowerSeries.derivative W) : E) =
        WithZero.exp (-(combRD_locDelta E P : ℤ)) := by
  have he := combQ2X_we_e_pos E P
  have hord := combQ2X_we_W_order E P ht hΦ hW
  have hQt' := (combQ2X_we_eval_zero_iff E P ht hΦ hW0 Q).1 hQt
  obtain ⟨hE1, hE2, A, hdiv, hAε, hder⟩ :=
    combQX_weierstrass_division W (combRD_locE E P) he hord Q hQm hQd hQt'
  obtain ⟨hA, hAt⟩ := combQ2X_we_isUnit_A he hord A hAε
  have hder' := congrArg Φ hder
  rw [map_mul, combQ2X_we_eval_transfer E P ht hΦ hW0] at hder'
  obtain ⟨ρ, hρ⟩ := combQX_loc_taylor_exists_unif E P ht
  have hdw := combQ2X_we_dw_dt E P ht hρ hΦ hW
  have hvW : P.valuation E (Φ (PowerSeries.derivative W) : E) =
      WithZero.exp (-(combRD_locDelta E P : ℤ)) := by
    rw [← hdw]
    exact combQX_loc_dw_dt_val E P ht ρ hρ
  have hAu := hAt.map Φ
  refine ⟨fun R hR h0 ↦ combQ2X_we_minimal he hord R hR
    ((combQ2X_we_eval_zero_iff E P ht hΦ hW0 R).1 h0), hE1, hE2, A, hdiv, hAε, hA, hAu,
    hder', ?_, hvW⟩
  rw [← hvW, hder', Subalgebra.coe_mul, map_mul, combQ2X_we_val_unit E P hAu, one_mul]

end

end Ising3D
