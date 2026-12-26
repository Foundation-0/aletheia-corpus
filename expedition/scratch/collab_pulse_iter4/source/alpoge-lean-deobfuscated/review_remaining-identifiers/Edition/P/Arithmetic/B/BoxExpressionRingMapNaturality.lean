/- Reading edition
Proves that ring homomorphisms preserve box forms, leading minors, active ratios, base
determinants and the components of box quotient expressions.
-/

module
public import P.Arithmetic.T.TransferCertificateBoundPrerequisites

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open ArithmeticCore.One

namespace CertificateMapCompatibility
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem lead_map {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem row_replacement_det_map {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    updatedLeadingMinor (M.map f) τ i l = f (updatedLeadingMinor M τ i l) :=
  lead_map f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : GaussianRayAgreement σ s s' r)
  (z : GaussianRayData (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem forms_map : κ.forms2 (z.map f) = (κ.forms2 z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [GaussianRayAgreement.forms2, GaussianRayData.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem active_ratio_variable_map (i : Fin (s + r + 1)) : κ.leadingMinor (z.map f) i = f (κ.leadingMinor z i) := by
  unfold GaussianRayAgreement.leadingMinor
  rw [forms_map, lead_map]

omit [Fintype σ] [DecidableEq σ] in
theorem base_det_map : κ.base_proof (z.map f) = f (κ.base_proof z) := by
  unfold GaussianRayAgreement.base_proof
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem map_x_apply (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem snoc_matrix_map (a : Fin r') : (Matrix.of fun l' => Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [GaussianRayData.map]

end CertificateMapCompatibility

open CertificateMapCompatibility in
theorem certificate_map_compatibility : CertificateMapCompatibility := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨active_ratio_variable_map f κ z, base_det_map f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [GaussianRayAgreement.differenceQuotientData, map_x_apply, active_ratio_variable_map,
          base_det_map, forms_map, row_replacement_det_map, snoc_matrix_map, lead_map, apply_ite f, map_ofNat]
  · simp [GaussianRayAgreement.scaledQuotientTuple, map_x_apply, active_ratio_variable_map, map_prod]

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
