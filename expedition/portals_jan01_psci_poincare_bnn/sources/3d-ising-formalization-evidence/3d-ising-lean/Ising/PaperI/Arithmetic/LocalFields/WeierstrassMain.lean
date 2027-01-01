import Ising.Shared.Isotropic.Partition.EisensteinPolynomial
import Ising.PaperI.Arithmetic.LocalFields.WeierstrassCoefficients
import Ising.PaperI.Arithmetic.LocalFields.UniformizerSeries
import Ising.PaperI.Arithmetic.LocalFields.WeierstrassDerivatives
import Ising.PaperI.Arithmetic.LocalFields.WeierstrassTransfer
import Ising.PaperI.Arithmetic.LocalFields.WeierstrassMinpoly

/-!
# Audit LOp1, Weierstrass-division clause, in the field `E` (tex l.3178-3190)

Leaf file for item X1 of the 2026-12-01 audit (`AUDIT4_verification_2026_12_01.txt`, entry
LOp1, class W): the Weierstrass division of the proof of Lemma `lem:local`
(`manuscript/ising_obstructions_combined.tex`, Appendix D, l.3182-3190) was proved only in an
abstract model `k⟦w⟧ ⊆ k⟦t⟧` with the polynomial `Q` as a hypothesis
(`combQX_weierstrass_division`). The verifier listed three gaps:

1. the existence of `Q` (`combQ2X_we_exists_Q`, Weierstrass preparation; minimality and
   uniqueness `combQ2X_we_minimal`, `combQ2X_we_Q_unique`; the model statement with `Q`
   produced is `combQ2X_we_model_division`);
2. the transfer to the field `E` of `lem:local` (finite separable over `𝔽₂((w))`, valuation
   ring `combRD_OE E`): the coefficient field `K₀ ≅ O_E/P` (`CombQ2XWeierCoeff.lean`), the
   isomorphism `O_E ≅ K₀⟦t⟧` (`CombQ2XWeierIso.lean`), the unramified subring
   `ψ(K₀⟦w⟧) ⊆ O_E` and the division in `E` (`CombQ2XWeierTransfer.lean`); the unramified
   subextension `L₀ = K₀((w))` and `minpoly L₀ t = Q` (`CombQ2XWeierMinpoly.lean`);
3. `δ = v(Q_T(t)) = v(W'(t))` (with `W'(t) = dw/dt`, `CombQ2XWeierDeriv.lean`).

The final statement is `combQ2X_we_LOp1_weierstrass`.

Formulation choices (see the docstring of the final theorem): the manuscript's "unramified
extension of the coefficient field" is not needed (the Teichmüller set `K₀ ⊆ E` is already a
coefficient field); the manuscript's `k'⟦w⟧ ⊆ k'⟦t⟧` is `ψ(K₀⟦w⟧) ⊆ O_E` with
`ψ(g) = Φ(g(W))` and the unramified subextension is `L₀ = Frac(ψ(K₀⟦w⟧))`; `A(t)` is
`Φ(combQX_weierEvalSeries W A)`; `δ = v(Q_T(t))` is derived from the
library's `δ = v(dw/dt)` (`combQX_loc_dw_dt_val`) through `W'(t) = A(t) Q_T(t)` with `A(t)` a
unit, not from Stichtenoth's different formula for `Q` itself.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries IsDedekindDomain

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- **Audit LOp1, Weierstrass-division clause (class W), tex l.3178-3190 (Appendix D, proof
of `lem:local`), stated and proved in the field `E` of `lem:local`.** Let `E` be a finite
separable extension of `𝔽₂((w))`, `w = 1/x`, with valuation ring `O_E = combRD_OE E`, place `P`
(valuation `v`, ramification index `e`, different exponent `δ`) and a uniformiser `t`. Let
`K₀ = {c ∈ E : c^q = c}` (`q = #(O_E/P)`) and `ι : K₀ → O_E` the inclusion.

1. *Coefficient field* ("the unramified subextension sharing the same residue field", l.3182):
   `K₀ → O_E/P` is bijective.
2. *`O_E = K₀⟦t⟧`*: there is a ring isomorphism `Φ : K₀⟦T⟧ ≃ O_E` with `Φ(c) = c`, `Φ(T) = t`;
   every ring homomorphism `Φ` with these two properties is bijective.
3. For such `Φ`, `w` has an expansion `w = Φ(W) = W(t)`, and for every such `W`: `ord W = e`
   (`W(T) = T^e ε(T)`, l.3183), `W(0) = 0`, and with `ψ : K₀⟦w⟧ → O_E`, `ψ(g) = Φ(g(W))` (the
   valuation ring of the unramified subextension `L₀ = K₀((w)) = Frac(ψ(K₀⟦w⟧))`, an
   intermediate field of `E/𝔽₂((w))`): `ψ(w) = w`, `ψ` extends the structure map of `𝔽₂⟦w⟧`
   (for the ring homomorphism `σ : 𝔽₂ → K₀`), `ψ` is injective;
4. *Existence of `Q`*: some monic `Q ∈ K₀⟦w⟧[T]` of degree `e` has `Q(t) = Σ ψ(q_i) tⁱ = 0`;
5. for every such `Q`: `Q` is the unique one; `minpoly L₀ t = Q` (l.3182, "over this
   subextension the minimal polynomial `Q(T)` of `t`"); minimality over `K₀⟦w⟧` (no nonzero
   `R` of degree `< e` with `R(t) = 0`, l.3186 "`R = 0` by minimality"); Eisenstein
   (l.3182, `Q ≡ T^e (mod w)`, `Q(0)` of `w`-order one); the division `W(T) - w = A(T) Q(T)` in
   `K₀⟦w⟧⟦T⟧` with `A ≡ ε (mod w)` (l.3184-3188), `A` a unit, `A(t)` a unit of `O_E`;
   `W'(t) = A(t) Q_T(t)` in `O_E` (l.3188); `v(Q_T(t)) = exp(-δ)` and `v(W'(t)) = exp(-δ)`,
   i.e. `δ = v(Q_T(t)) = v(W'(t))` (l.3189); and `W'(t) = dw/dt = D_t^{[1]} w` for every Taylor
   homomorphism `ρ` at `t` (l.3189, last equality).

Precise version of the tex: (a) no unramified extension of the coefficient field is needed,
the Teichmüller set `K₀ ⊆ E` already is one; (b) "`W(T) = T^e ε(T)` over the residue field"
and "the complete power-series ring" are read through `O_E ≅ K₀⟦t⟧` and `K₀⟦w⟧⟦T⟧`; (c) `A(t)`
is `Φ(combQX_weierEvalSeries W A)`; (d) the tex's "`δ = v(Q_T(t))` by the different formula"
needs the different of `O_E` over `ψ(K₀⟦w⟧)` to equal the one over `𝔽₂⟦w⟧` (unramified
transitivity, not spelled out in the tex); here `δ = v(Q_T(t))` is obtained instead from the
library's `δ = v(dw/dt)` (`combQX_loc_dw_dt_val`) and `W'(t) = A(t) Q_T(t)`, `A(t)` a unit. -/
theorem combQ2X_we_LOp1_weierstrass (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) :
    Function.Bijective ((Ideal.Quotient.mk P.asIdeal).comp (combQ2X_we_iota E P)) ∧
    (∃ Φ : PowerSeries ↥(combQ2X_we_K E P) ≃+* ↥(combRD_OE E),
      combQ2X_we_IsExpansion E P ht Φ.toRingHom) ∧
    ∀ Φ : PowerSeries ↥(combQ2X_we_K E P) →+* ↥(combRD_OE E),
      combQ2X_we_IsExpansion E P ht Φ →
      Function.Bijective Φ ∧
      (∃ W : PowerSeries ↥(combQ2X_we_K E P), (Φ W : E) = algebraMap 𝕃 E combRD_ww) ∧
      ∀ (W : PowerSeries ↥(combQ2X_we_K E P)) (hW : (Φ W : E) = algebraMap 𝕃 E combRD_ww),
        W.order = combRD_locE E P ∧
        ∃ hW0 : constantCoeff W = 0,
          combQ2X_we_psi E P Φ W hW0 X = algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X ∧
          (∀ (σ : ZMod 2 →+* ↥(combQ2X_we_K E P)) (g : 𝕆),
            combQ2X_we_psi E P Φ W hW0 (PowerSeries.map σ g) =
              algebraMap 𝕆 ↥(combRD_OE E) g) ∧
          Function.Injective (combQ2X_we_psi E P Φ W hW0) ∧
          (∃ Q : Polynomial (PowerSeries ↥(combQ2X_we_K E P)), Q.Monic ∧
            Q.natDegree = combRD_locE E P ∧
            Q.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) = 0) ∧
          ∀ Q : Polynomial (PowerSeries ↥(combQ2X_we_K E P)), Q.Monic →
            Q.natDegree = combRD_locE E P →
            Q.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) = 0 →
            (∀ Q' : Polynomial (PowerSeries ↥(combQ2X_we_K E P)), Q'.Monic →
              Q'.natDegree = combRD_locE E P →
              Q'.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) = 0 → Q' = Q) ∧
            minpoly (combQ2X_we_L0 E P Φ W hW hW0) t =
              Q.map (combQ2X_we_psiL E P Φ W hW hW0) ∧
            (∀ R : Polynomial (PowerSeries ↥(combQ2X_we_K E P)), R.degree < combRD_locE E P →
              R.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) = 0 → R = 0) ∧
            (∀ i < combRD_locE E P, constantCoeff (Q.coeff i) = 0) ∧
            coeff 1 (Q.coeff 0) ≠ 0 ∧
            ∃ A : PowerSeries (PowerSeries ↥(combQ2X_we_K E P)),
              PowerSeries.map (C (R := ↥(combQ2X_we_K E P))) W -
                  C (X : PowerSeries ↥(combQ2X_we_K E P)) = A * (Q : PowerSeries _) ∧
              (∀ n, constantCoeff (coeff n A) = coeff (n + combRD_locE E P) W) ∧
              IsUnit A ∧ IsUnit (Φ (combQX_weierEvalSeries W A)) ∧
              Φ (PowerSeries.derivative W) = Φ (combQX_weierEvalSeries W A) *
                Q.derivative.eval₂ (combQ2X_we_psi E P Φ W hW0) (combQ2X_we_unif E P ht) ∧
              P.valuation E ((Q.derivative.eval₂ (combQ2X_we_psi E P Φ W hW0)
                (combQ2X_we_unif E P ht) : ↥(combRD_OE E)) : E) =
                  WithZero.exp (-(combRD_locDelta E P : ℤ)) ∧
              P.valuation E (Φ (PowerSeries.derivative W) : E) =
                WithZero.exp (-(combRD_locDelta E P : ℤ)) ∧
              ∀ ρ : E →+* PowerSeries E, combQX_IsTaylorAt E t ρ →
                coeff 1 (ρ (algebraMap 𝕃 E combRD_ww)) = (Φ (PowerSeries.derivative W) : E) := by
  refine ⟨combQ2X_we_residue_bijective E P,
    ⟨combQ2X_we_phiEquiv E P ht, combQ2X_we_phi_isExpansion E P ht⟩, fun Φ hΦ ↦ ?_⟩
  have hbij := combQ2X_we_expansion_bijective E P ht hΦ
  refine ⟨hbij, ?_, fun W hW ↦ ?_⟩
  · obtain ⟨W, hW⟩ := hbij.2 (algebraMap 𝕆 ↥(combRD_OE E) PowerSeries.X)
    exact ⟨W, by rw [hW, combQ2X_we_w_coe]⟩
  have hord := combQ2X_we_W_order E P ht hΦ hW
  have he := combQ2X_we_e_pos E P
  have hW0 := combQX_lw_constantCoeff he hord
  refine ⟨hord, hW0, combQ2X_we_psi_X E P hW0 hW,
    fun σ g ↦ combQ2X_we_psi_base E P hW0 hW σ g,
    combQ2X_we_psi_injective E P ht hΦ hW hW0, combQ2X_we_exists_Q_E E P ht hΦ hW hW0,
    fun Q hQm hQd hQt ↦ ?_⟩
  obtain ⟨hmin, hE1, hE2, A, hdiv, hAε, hA, hAu, hder, hvQ, hvW⟩ :=
    combQ2X_we_division_E E P ht hΦ hW hW0 Q hQm hQd hQt
  refine ⟨fun Q' hQm' hQd' hQt' ↦ ?_, combQ2X_we_minpoly E P ht hΦ hW hW0 Q hQm hQd hQt, hmin,
    hE1, hE2, A, hdiv, hAε, hA, hAu, hder, hvQ, hvW, fun ρ hρ ↦ combQ2X_we_dw_dt E P ht hρ hΦ hW⟩
  exact combQ2X_we_Q_unique he hord hQm' hQd'
    ((combQ2X_we_eval_zero_iff E P ht hΦ hW0 Q').1 hQt') hQm hQd
    ((combQ2X_we_eval_zero_iff E P ht hΦ hW0 Q).1 hQt)

end

end Ising3D
