/- Reading edition
Verifies that the auxiliary inverse and selector operations commute with field embeddings,
so rational expression certificates transfer along ring homomorphisms.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Hypersurfaces.F.FieldEmbeddingTransferOfCertificates
set_option autoImplicit false

namespace ProjectiveVarieties2.E
open SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer
namespace MapLemmas
variable {K L : Type} [Field K] [Field L] (φ : K →+* L) {p q m : ℕ}

theorem nz {α : Type} (t : α → K) : (fun a => φ (t a)) = 0 ↔ t = 0 :=
  ⟨fun h => _root_.funext fun a => (map_eq_zero φ).1 (congrFun h a),
    fun h => _root_.funext fun a => (congrArg φ (congrFun h a)).trans (map_zero φ)⟩

theorem invOrOne_map (x : K) : invOrOne (φ x) = φ (invOrOne x) := by
  unfold invOrOne
  by_cases h : x = 0
  · rw [if_pos h, if_pos ((map_eq_zero φ).2 h), map_one]
  · rw [if_neg h, if_neg ((map_ne_zero φ).2 h), map_inv₀]

theorem guardByZero_map (t : Fin p → K) (x : K) : guardByZero (fun a => φ (t a)) (φ x) = φ (guardByZero t x) := by
  unfold guardByZero
  by_cases h : t = 0
  · rw [if_pos h, if_pos ((nz φ t).2 h), map_one]
  · rw [if_neg h, if_neg fun u => h ((nz φ t).1 u)]

theorem invOrOne_map_product (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (u : Option (Fin p) × (Fin m → Fin q)) :
    invOrOne (u.1.elim 1 (φ ∘ τ) * multilinearContract (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)) =
      φ (invOrOne (u.1.elim 1 τ * multilinearContract π (t ∘ u.2))) := by
  have a : u.1.elim 1 (φ ∘ τ) = φ (u.1.elim 1 τ) := by
    cases u.1 with
    | none => exact (map_one φ).symm
    | some i => rfl
  have b : multilinearContract (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2) = φ (multilinearContract π (t ∘ u.2)) := by
    simp only [multilinearContract, map_sum, map_mul, map_prod, Function.comp_apply]
  rw [a, b, ← map_mul, invOrOne_map]

theorem e2 (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (z : Fin q → K)
    (k : Option (Fin p) × (Fin m → Fin q) ⊕ Fin q ⊕ Fin q) :
    Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) =>
        invOrOne (u.1.elim 1 (φ ∘ τ) * multilinearContract (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => guardByZero (fun a => φ (t (l.elim id id) a)) (l.elim (fun l => φ (z l)) fun l => (φ (z l))⁻¹)) k =
    φ (Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => invOrOne (u.1.elim 1 τ * multilinearContract π (t ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => guardByZero (t (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) k) := by
  rcases k with u | l | l
  · exact invOrOne_map_product φ τ π t u
  · exact guardByZero_map φ (t l) (z l)
  · exact (congrArg (guardByZero fun a => φ (t l a)) (map_inv₀ φ (z l)).symm).trans (guardByZero_map φ (t l) (z l)⁻¹)

theorem map_weighted_sum_eq_ite_iff (t v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ l, φ (t l) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ l, t l * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, map_sum, apply_ite φ, map_one, map_zero]
  simp only [map_mul, map_div₀]

end MapLemmas
open MapLemmas

theorem certificate_transfer_of_embedding : DirectionsIncluded → ArithmeticToolkit → FrameDataEmbeddingInvariant := by
  intro _ _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨k, hkPos13, q, lq, c, lc, m, lm, f, hf, z', v', t', π', h1, h2, h3, h4, h5, hEval56, h7, hEvalTable, hZeroSum2, hDiagEq5⟩ => ?_, ?_⟩
  · choose ξ hξ using fun i => bounded_rational_value_in_range φ (hEval56 i).2
    obtain rfl : φ ∘ ξ = hf := _root_.funext hξ
    choose π hπ using fun I => bounded_rational_value_in_range φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => bounded_rational_value_in_range φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h l a => bounded_rational_value_in_range φ ((h7 l).2.2.2 h a)
    obtain rfl : (fun h l a => φ (t h l a)) = t' := _root_.funext fun h => _root_.funext fun l => _root_.funext (ht h l)
    choose v hWitness using fun l i => exists_preimage_of_hasBoundedImplicitDerivative φ (u := z l) (h7 l).2.2.1 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (hWitness l)
    obtain rfl : φ ∘ ξ ∘ f = τ' := h3.symm
    exact ⟨ξ ∘ f, rfl, k, hkPos13, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, (grid_boundary_comp_iff φ).1 h1, h2, rfl, fun u => h4 ((nz φ π).2 u),
      fun I => (has_bounded_rational_expression_map_iff φ).1 (h5 I), fun i => ⟨n0.1 (hEval56 i).1, (has_bounded_rational_expression_map_iff φ).1 (hEval56 i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (has_bounded_rational_expression_map_iff φ).1 (h7 l).2.1, (has_bounded_implicit_derivative_map_iff φ).1 (h7 l).2.2.1, fun h a => (has_bounded_rational_expression_map_iff φ).1 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (map_weighted_sum_eq_ite_iff φ (fun l => t h l a) (fun l => v l i) z _).1 (hEvalTable h a i),
      (cast_val_of_dvd φ (fun _ => (map_zero φ).symm) (fun j => invOrOne_map_product φ (ξ ∘ f) π (t j)) fun _ _ => (map_zero φ).symm).1 hZeroSum2,
      (cast_val_of_dvd φ (fun _ => rfl) (fun j => e2 φ (ξ ∘ f) π (t j) z) fun _ _ => (map_zero φ).symm).1 hDiagEq5⟩
  · rintro ⟨τ, rfl, k, hkPos13, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, h1, h2, h3, h4, h5, hEval56, h7, hEvalTable, hZeroSum2, hDiagEq5⟩
    exact ⟨k, hkPos13, q, lq, c, lc, m, lm, f, φ ∘ ξ, fun l => φ (z l), fun l i => φ (v l i), fun h l a => φ (t h l a),
      fun I => φ (π I), (grid_boundary_comp_iff φ).2 h1, h2, congrArg (φ ∘ ·) h3, fun u => h4 ((nz φ π).1 u), fun I => (has_bounded_rational_expression_map_iff φ).2 (h5 I),
      fun i => ⟨n0.2 (hEval56 i).1, (has_bounded_rational_expression_map_iff φ).2 (hEval56 i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (has_bounded_rational_expression_map_iff φ).2 (h7 l).2.1, (has_bounded_implicit_derivative_map_iff φ).2 (h7 l).2.2.1, fun h a => (has_bounded_rational_expression_map_iff φ).2 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (map_weighted_sum_eq_ite_iff φ (fun l => t h l a) (fun l => v l i) z _).2 (hEvalTable h a i),
      (cast_val_of_dvd φ (fun _ => (map_zero φ).symm) (fun j => invOrOne_map_product φ τ π (t j)) fun _ _ => (map_zero φ).symm).2 hZeroSum2,
      (cast_val_of_dvd φ (fun _ => rfl) (fun j => e2 φ τ π (t j) z) fun _ _ => (map_zero φ).symm).2 hDiagEq5⟩

end ProjectiveVarieties2.E
