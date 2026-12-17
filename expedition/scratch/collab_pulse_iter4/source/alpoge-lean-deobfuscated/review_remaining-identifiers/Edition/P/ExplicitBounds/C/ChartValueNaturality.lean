/- Reading edition
Proves that chart quantities such as forms, leading minors, base determinant, active
ratios and auxiliary data commute with applying a ring homomorphism to the underlying
configuration.
-/

import P.ExplicitBounds.T.TransferCertificateBoundStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.TransferCertificate
open ProjectiveEstimates.LevelBounds

namespace BoxExpressionNaturality
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem lead_map {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem minorEntry_map {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    updatedLeadEntry (M.map f) τ i l = f (updatedLeadEntry M τ i l) :=
  lead_map f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : GaussianRayAgreement σ s s' r)
  (z : ColumnExchange (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem forms_map : κ.forms2 (z.map f) = (κ.forms2 z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [GaussianRayAgreement.forms2, ColumnExchange.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem activeRatio_map (i : Fin (s + r + 1)) : κ.leadCoordinate (z.map f) i = f (κ.leadCoordinate z i) := by
  unfold GaussianRayAgreement.leadCoordinate
  rw [forms_map, lead_map]

omit [Fintype σ] [DecidableEq σ] in
theorem base_map : κ.base_proof (z.map f) = f (κ.base_proof z) := by
  unfold GaussianRayAgreement.base_proof
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem x_map (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem snocMatrix_map (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
        (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [ColumnExchange.map]

end BoxExpressionNaturality

open BoxExpressionNaturality in
theorem chart_values_natural : BoxExpressionNaturality := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨activeRatio_map f κ z, base_map f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [GaussianRayAgreement.chartCoordinate, x_map, activeRatio_map, base_map, forms_map, minorEntry_map, snocMatrix_map, lead_map,
          apply_ite f, map_ofNat]
  · simp [GaussianRayAgreement.scaledQuotientTuple, x_map, activeRatio_map, map_prod]

end ArithBounds.ProjectiveEstimates.TransferCertificate
