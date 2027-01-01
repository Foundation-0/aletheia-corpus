import Ising.PaperI.Isotropic.ThetaFields.Tower

/-!
# Igusa's curve and Igusa's theorem for the constructed chain (audit IG1, proved part)

`manuscript/ising_obstructions_combined.tex`, Appendix D.3, l.3146-3149:

> Igusa's characteristic-two Kummer-coordinate extensions have separable degrees `2^{m-2}` for
> `m ≥ 2` and cyclic Galois groups of those orders [Igusa, pp. 103-105]. In the parameter
> `x = j⁻¹`, multiplying both affine coordinates by `x` transforms his curve
> `Y² + XY = j⁻¹X³ + j` into `E : Y² + XY = X³ + x`, `j(E) = x⁻¹`.

* `combQX_igusa_rescale`: the rescaling, for any field and `x ≠ 0`: `(X, Y)` lies on
  `Y² + XY = xX³ + x⁻¹` iff `(xX, xY)` lies on `E_x : Y² + XY = X³ + x`;
  `combQX_igusa_rescale_j` is the same statement in the parameter `j = x⁻¹` together with
  `j(E_{j⁻¹}) = j` (characteristic two).
* `combQX_igusa_kummer_field_props`: a subfield `F₂(x)(T)` of an algebraic closure of
  `F₂((x))` that equals the image of the theta field `K_{2^k}` has degree `2^k` over `F₂(x)`,
  is Galois, and its Galois group is cyclic of order `2^k`.
* `combQX_igusa_constructed`: Igusa's theorem for the chain constructed in the manuscript
  (`combR_igusa_identification_x`): the Kummer coordinates `T_m = X(P_m)^{2^m}` of that chain
  generate extensions of `F₂(x)` of degree `2^{m-2}`, Galois with cyclic group.

The statement for arbitrary compatible chains (Igusa's theorem as cited) is in
`CombQXIgusaGen.lean`. Everything in this file is proved.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "Ω̄" => AlgebraicClosure (LaurentSeries (ZMod 2))

/-- **The rescaling of Igusa's curve** (IG1, l.3146-3148). For `x ≠ 0` in a field, a point
`(X, Y)` satisfies Igusa's equation `Y² + XY = j⁻¹X³ + j` with `j = x⁻¹` (that is,
`Y² + XY = xX³ + x⁻¹`) if and only if `(xX, xY)` lies on `E_x : Y² + XY = X³ + x`. -/
theorem combQX_igusa_rescale {F : Type*} [Field F] {x : F} (hx : x ≠ 0) (X Y : F) :
    Y ^ 2 + X * Y = x * X ^ 3 + x⁻¹ ↔
      (combI_igusaCurve x).toAffine.Equation (x * X) (x * Y) := by
  rw [combI_igusa_equation]
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  constructor
  · intro h
    linear_combination x ^ 2 * h + x * hxx
  · intro h
    have h2 : x ^ 2 * (Y ^ 2 + X * Y - (x * X ^ 3 + x⁻¹)) = 0 := by
      linear_combination h - x * hxx
    have h3 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hx)
    exact sub_eq_zero.mp h3

/-- **The rescaling in the parameter `j`** (IG1, l.3146-3149): for `j ≠ 0` in a field of
characteristic two, multiplying both affine coordinates by `x = j⁻¹` carries Igusa's curve
`Y² + XY = j⁻¹X³ + j` onto `E : Y² + XY = X³ + x`, and `j(E) = j = x⁻¹`. -/
theorem combQX_igusa_rescale_j {F : Type*} [Field F] [CharP F 2] {j : F} (hj : j ≠ 0)
    [(combI_igusaCurve j⁻¹).IsElliptic] (X Y : F) :
    (Y ^ 2 + X * Y = j⁻¹ * X ^ 3 + j ↔
      (j⁻¹ * Y) ^ 2 + (j⁻¹ * X) * (j⁻¹ * Y) = (j⁻¹ * X) ^ 3 + j⁻¹) ∧
      (combI_igusaCurve j⁻¹).j = j := by
  refine ⟨?_, by rw [combI_igusa_j, inv_inv]⟩
  have h := combQX_igusa_rescale (inv_ne_zero hj) X Y
  rw [inv_inv, combI_igusa_equation] at h
  exact h

/-- **Degree and Galois group of a Kummer-coordinate field.** If `F₂(x)(T)`, inside an
algebraic closure of `F₂((x))`, is the image of the theta field `K_{2^k}`, then it has degree
`2^k` over `F₂(x)`, it is Galois, and its Galois group is cyclic of order `2^k`. -/
theorem combQX_igusa_kummer_field_props (k : ℕ) (T : Ω̄)
    (hT : IntermediateField.adjoin 𝔽 {T} =
      (thetaTowerField combI2_q0 k).map (IsScalarTower.toAlgHom 𝔽 Ω Ω̄)) :
    Module.finrank 𝔽 ↥(IntermediateField.adjoin 𝔽 {T}) = 2 ^ k ∧
      IsGalois 𝔽 ↥(IntermediateField.adjoin 𝔽 {T}) ∧
      IsCyclic (↥(IntermediateField.adjoin 𝔽 {T}) ≃ₐ[𝔽] ↥(IntermediateField.adjoin 𝔽 {T})) ∧
      Nat.card (↥(IntermediateField.adjoin 𝔽 {T}) ≃ₐ[𝔽] ↥(IntermediateField.adjoin 𝔽 {T})) =
        2 ^ k := by
  rw [hT]
  obtain ⟨hgal, hcyc, hcard⟩ := combR_Kx_galois k
  let e : ↥(thetaTowerField combI2_q0 k) ≃ₐ[𝔽]
      ↥((thetaTowerField combI2_q0 k).map (IsScalarTower.toAlgHom 𝔽 Ω Ω̄)) :=
    IntermediateField.equivMap _ _
  refine ⟨?_, IsGalois.of_algEquiv e, ?_, ?_⟩
  · rw [← e.toLinearEquiv.finrank_eq, combR_Kx_finrank]
  · exact isCyclic_of_surjective (AlgEquiv.autCongr e) (AlgEquiv.autCongr e).surjective
  · rw [← Nat.card_congr (AlgEquiv.autCongr e).toEquiv, hcard]

open Classical in
/-- **Igusa's theorem for the constructed chain** (IG1, l.3146, with l.3166-3169). On
`E_x : Y² + XY = X³ + x` over an algebraic closure of `F₂((x))` there is a compatible chain of
points `P_m` of exact order `2^m` (`P k = P_{k+2}`) whose Kummer coordinates
`T_m = X(P_m)^{2^m}` generate extensions `F₂(x)(T_m)/F₂(x)` of degree `2^{m-2}` that are Galois
with cyclic Galois group of order `2^{m-2}`. -/
theorem combQX_igusa_constructed :
    ∃ P : ℕ → (combI_igusaCurve (algebraMap Ω Ω̄ combI2_x)).toAffine.Point,
      (∀ k, 2 • P (k + 1) = P k) ∧ (∀ k, addOrderOf (P k) = 2 ^ (k + 2)) ∧
      ∀ k, ∃ (u v : Ω̄) (h : (combI_igusaCurve (algebraMap Ω Ω̄ combI2_x)).toAffine.Nonsingular
          u v), P k = .some u v h ∧
        Module.finrank 𝔽 ↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)}) = 2 ^ k ∧
        IsGalois 𝔽 ↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)}) ∧
        IsCyclic (↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)}) ≃ₐ[𝔽]
          ↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)})) ∧
        Nat.card (↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)}) ≃ₐ[𝔽]
          ↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)})) = 2 ^ k := by
  obtain ⟨P, h1, h2, h3, h4⟩ := combR_igusa_identification_x
  refine ⟨P, h1, h2, fun k ↦ ?_⟩
  obtain ⟨u, v, h, hP, hu⟩ := h3 k
  refine ⟨u, v, h, hP, ?_⟩
  rw [hu]
  exact combQX_igusa_kummer_field_props k _ (h4 k)

end

end Ising3D
