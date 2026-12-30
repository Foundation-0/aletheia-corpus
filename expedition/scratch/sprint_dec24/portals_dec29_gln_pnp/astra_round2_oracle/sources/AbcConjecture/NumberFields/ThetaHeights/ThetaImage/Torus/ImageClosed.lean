module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Torus.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

private lemma mem_thetaRelations_of_eval_thetaVector {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (Characteristic g M) ℂ}
    (hG : ∀ z, eval (thetaFunctionVector M τ z) G = 0) :
    G ∈ thetaRelations ℂ (RingHom.id ℂ) τ M := by
  rw [thetaRelations, RingHom.mem_ker]
  funext z
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => thetaFunction M τ z c) G
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ := by
    ext; rfl
  rw [hc] at h
  simpa [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval, thetaFunctionVector, Function.comp_def] using
    h.trans (hG z)

theorem thetaImageClosedOf_holds : ThetaImageClosedOf := by
  intro hCut g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := hCut g M (Nat.le_of_dvd hM hdvd)
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (mem_thetaRelations_of_eval_thetaVector hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [thetaFunctionVector] using congrFun hz c

end AbcNumberFields.ThetaHeights
