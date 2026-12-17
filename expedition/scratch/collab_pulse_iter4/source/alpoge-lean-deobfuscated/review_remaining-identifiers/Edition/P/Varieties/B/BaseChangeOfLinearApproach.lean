/- Reading edition
Shows that padded refinement data and bounded linear approaches are preserved and
reflected by field embeddings, since injective maps preserve nonvanishing and the defining
linear identities.
-/

import P.Varieties.E.EffectiveBoundsRoadmap
import P.Varieties.C.CertificateTransferAlongEmbeddings
set_option autoImplicit false

namespace ProjectiveVarieties2.C
open SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer ProjectiveVarieties2.E ProjectiveVarieties2.E.MapLemmas
namespace MapLemmas
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] (φ : K →+* L) {p q m c k : ℕ}

theorem paddedRefines_comp_iff (y : ι → K) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K) :
    IsDiagonalRestrictionData k (φ ∘ y) (φ ∘ τ) (fun I => φ (π I)) (fun l => φ (z l)) (fun h u => φ (Ξ h u)) (fun h a b => φ (t h a b)) ↔ IsDiagonalRestrictionData k y τ π z Ξ t := by
  have a : ∀ h u, combinedRowEntries (φ ∘ τ) (fun I => φ (π I)) (fun u => φ (Ξ h u)) (fun a b => φ (t h a b)) u = φ (combinedRowEntries τ π (Ξ h) (t h) u) := fun h =>
    Sum.forall.2 ⟨invOrOne_map_product φ τ π (t h), fun u => invOrOne_map φ (Ξ h u)⟩
  have b : ∀ s x : K, guardByZero ![φ s] (φ x) = φ (guardByZero ![s] x) := fun s x => (congrArg (guardByZero · (φ x)) (show ![φ s] = fun a => φ (![s] a) from _root_.funext (Fin.forall_fin_one.2 rfl))).trans (guardByZero_map φ ![s] x)
  exact and_congr (cast_val_of_dvd φ (fun _ => (map_zero φ).symm) a fun _ _ => (map_zero φ).symm) (cast_val_of_dvd φ (fun _ => rfl)
    (fun h => Sum.forall.2 ⟨a h, Sum.forall.2 ⟨fun u => b _ _, fun u => (congrArg (guardByZero ![φ (Ξ h u)]) (map_inv₀ φ (z u.2)).symm).trans (b _ _)⟩⟩)
    fun h => Sum.forall.2 ⟨fun _ => (map_zero φ).symm, fun u => (map_inv₀ φ _).symm⟩)
theorem map_sum_ratio_eq_ite_iff (t : Fin p → K) (Ξ : Fin p × Fin q → K) (v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ j, φ (t j) * ∑ l, φ (Ξ (j, l)) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ j, t j * ∑ l, Ξ (j, l) * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, apply_ite φ, map_one, map_zero]
  simp only [map_sum, map_mul, map_div₀]

end MapLemmas
open MapLemmas

theorem approach_base_change_iff : CoreFoundations → ApproachBaseChangeIff := by
  intro _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨q, lq, c, lc, m, lm, z', v', xiPrime, t', π', h1, h4, h5, hEval56, h7, hEvalTable, hZeroSum2⟩ => ?_, ?_⟩
  · choose τ hτ using fun i => bounded_rational_value_in_range φ (hEval56 i).2
    obtain rfl : φ ∘ τ = τ' := _root_.funext hτ
    choose π hπ using fun I => bounded_rational_value_in_range φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => bounded_rational_value_in_range φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h a i => bounded_rational_value_in_range φ ((hEvalTable h).2 a i).1
    obtain rfl : (fun h a i => φ (t h a i)) = t' := _root_.funext fun h => _root_.funext fun a => _root_.funext (ht h a)
    choose Ξ hXiSpec using fun h u => bounded_rational_value_in_range φ ((hEvalTable h).1 u)
    obtain rfl : (fun h u => φ (Ξ h u)) = xiPrime := _root_.funext fun h => _root_.funext (hXiSpec h)
    choose v hWitness using fun l i => exists_preimage_of_hasBoundedImplicitDerivative φ (u := z l) (h7 l).2.2 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (hWitness l)
    exact ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, (grid_boundary_comp_iff φ).1 h1, fun u => h4 ((nz φ π).2 u), fun I => (has_bounded_rational_expression_map_iff φ).1 (h5 I), fun i => ⟨n0.1 (hEval56 i).1, (has_bounded_rational_expression_map_iff φ).1 (hEval56 i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (has_bounded_rational_expression_map_iff φ).1 (h7 l).2.1, (has_bounded_implicit_derivative_map_iff φ).1 (h7 l).2.2⟩, fun h => ⟨fun u => (has_bounded_rational_expression_map_iff φ).1 ((hEvalTable h).1 u), fun a i => ⟨(has_bounded_rational_expression_map_iff φ).1 ((hEvalTable h).2 a i).1,
        (map_sum_ratio_eq_ite_iff φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).1 ((hEvalTable h).2 a i).2⟩⟩, (paddedRefines_comp_iff φ y τ π z Ξ t).1 hZeroSum2⟩
  · rintro ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, h1, h4, h5, hEval56, h7, hEvalTable, hZeroSum2⟩
    exact ⟨q, lq, c, lc, m, lm, fun l => φ (z l), fun l i => φ (v l i), fun h u => φ (Ξ h u), fun h a i => φ (t h a i), fun I => φ (π I), (grid_boundary_comp_iff φ).2 h1,
      fun u => h4 ((nz φ π).1 u), fun I => (has_bounded_rational_expression_map_iff φ).2 (h5 I), fun i => ⟨n0.2 (hEval56 i).1, (has_bounded_rational_expression_map_iff φ).2 (hEval56 i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (has_bounded_rational_expression_map_iff φ).2 (h7 l).2.1, (has_bounded_implicit_derivative_map_iff φ).2 (h7 l).2.2⟩, fun h => ⟨fun u => (has_bounded_rational_expression_map_iff φ).2 ((hEvalTable h).1 u), fun a i => ⟨(has_bounded_rational_expression_map_iff φ).2 ((hEvalTable h).2 a i).1,
        (map_sum_ratio_eq_ite_iff φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).2 ((hEvalTable h).2 a i).2⟩⟩, (paddedRefines_comp_iff φ y τ π z Ξ t).2 hZeroSum2⟩

end ProjectiveVarieties2.C
