/- Reading edition
Proves that a tensor condition is preserved and reflected by field embeddings and uses a
growth hypothesis to derive a transfer result.
-/

import P.UniformPoints.Q.QuantitativeReductionFramework
import P.Hypersurfaces.F.FieldEmbeddingTransferOfCertificates

set_option autoImplicit false
namespace UniformPoints2.FieldEmbeddingTransfer2
open Filter SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.FieldEmbeddingTransfer

theorem padded_tensor_map_iff {K L : Type} [Field K] [Field L] (φ : K →+* L) {E b m p c : ℕ} (τ : Fin p → K) (u : Fin c → Fin p → K) (f : K) :
    CertificateConditions E b m (φ ∘ τ) (fun j => φ ∘ u j) (φ f) ↔ CertificateConditions E b m τ u f := by
  have z : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  have hNonzeroIff : ∀ (u : Fin p → K) (v : Fin p → Fin p → K), base_scale_input (φ ∘ u) (fun a i => φ (v a i)) ≠ 0 ↔ base_scale_input u v ≠ 0 := fun u v => by rw [map_log_jacobian_det, z]
  have e : ∀ (u : Fin p → K) (v : Fin p → Fin p → K) k,
      scaledAndReciprocalFamily (base_scale_input (φ ∘ u) (fun a i => φ (v a i)) ^ m / φ f) (φ ∘ τ) (φ ∘ u) 1 k = φ (scaledAndReciprocalFamily (base_scale_input u v ^ m / f) τ u 1 k) := fun u v k => by
    rw [map_log_jacobian_det, ← map_pow, ← map_div₀, ← implicit_derivative_input_map, map_one]
  constructor
  · rintro ⟨a1, a2, a3, hDeg24, h1, h2, h3, v', h4, h5⟩
    choose v hWitness using fun j a i => exists_preimage_of_hasBoundedImplicitDerivative φ (u := u j i) ((h4 j).2 i) a
    obtain rfl : (fun j a i => φ (v j a i)) = v' := funext fun j => funext fun a => funext (hWitness j a)
    exact ⟨a1, a2, a3, hDeg24, (grid_boundary_comp_iff φ).1 h1, z.1 h2, fun a => z.1 (h3 a), v, fun j => ⟨(hNonzeroIff _ _).1 (h4 j).1, fun i => (has_bounded_implicit_derivative_map_iff φ).1 ((h4 j).2 i)⟩,
      (cast_val_of_dvd φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).1 h5⟩
  · rintro ⟨a1, a2, a3, hDeg24, h1, h2, h3, v, h4, h5⟩
    exact ⟨a1, a2, a3, hDeg24, (grid_boundary_comp_iff φ).2 h1, z.2 h2, fun a => z.2 (h3 a), fun j a i => φ (v j a i),
      fun j => ⟨(hNonzeroIff _ _).2 (h4 j).1, fun i => (has_bounded_implicit_derivative_map_iff φ).2 ((h4 j).2 i)⟩,
      (cast_val_of_dvd φ (fun _ => (map_zero φ).symm) (fun j => e (u j) (v j)) fun _ _ => (map_zero φ).symm).2 h5⟩

theorem field_embedding_transfer_of_growth (grw : UniformPoints2.boundedPredicatesMonotone) : UniformPoints2.blockCoordinatesCharacterize := by
  intro E Ω _ _ L _ _ φ e
  refine ⟨?_, fun top n => ?_⟩
  · rintro b n ⟨m, p, c, τ', u', f', l, q, h⟩ g
    obtain ⟨f, rfl⟩ := bounded_rational_value_in_range φ (y := pre e n) q
    choose τ hτ using fun i => bounded_rational_value_in_range φ (y := pre e n) (h i).1
    choose u hu using fun j i => bounded_rational_value_in_range φ (y := pre e n) ((h i).2 j)
    obtain rfl : φ ∘ τ = τ' := funext hτ
    obtain rfl : (fun j => φ ∘ u j) = u' := funext fun j => funext (hu j)
    exact g b m p c τ u f ((padded_tensor_map_iff φ τ u f).1 l)
  · have ex : ∃ b m p c, ∃ (τ : Fin p → Ω) (u : Fin c → Fin p → Ω) (f : Ω), CertificateConditions (E b) b m τ u f :=
      by_contra fun x => n fun b m p c τ u f l => x ⟨b, m, p, c, τ, u, f, l⟩
    obtain ⟨b, m, p, c, τ, u, f, l⟩ := ex
    have q : ∀ t : Ω, ∀ᶠ n in atTop, HasBoundedRationalExpression n (pre (φ ∘ e) n) (φ t) := fun t =>
      (((grw Ω Unit (fun _ => 0) t).2 e).1 (top.ge IntermediateField.mem_top)).mono fun n h => (has_bounded_rational_expression_map_iff φ (y := pre e n)).2 h
    refine ⟨b, ?_⟩
    filter_upwards [q f, eventually_all.2 fun i => q (τ i), eventually_all.2 fun i => eventually_all.2 fun j => q (u j i)] with n hfGood hTauGood hUGood
    exact ⟨m, p, c, φ ∘ τ, fun j => φ ∘ u j, φ f, (padded_tensor_map_iff φ τ u f).2 l, hfGood, fun i => ⟨hTauGood i, hUGood i⟩⟩

end UniformPoints2.FieldEmbeddingTransfer2
