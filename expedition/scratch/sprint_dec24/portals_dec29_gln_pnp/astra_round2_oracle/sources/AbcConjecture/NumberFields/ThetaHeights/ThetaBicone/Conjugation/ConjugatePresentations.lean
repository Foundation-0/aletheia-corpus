module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private lemma eval₂Hom_const_apply {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P z = eval (fun c => θ c z) (P.map f) := by
  rw [eval_map, coe_eval₂Hom]
  exact MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ P

private lemma mem_ker_eval₂Hom_const_iff {ι R : Type*} [CommSemiring R] (f : R →+* ℂ)
    (θ : ι → (Fin g → ℂ) → ℂ) (P : MvPolynomial ι R) :
    P ∈ RingHom.ker (eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp f) θ) ↔
      ∀ z, eval (fun c => θ c z) (P.map f) = 0 := by
  rw [RingHom.mem_ker, funext_iff]
  simp only [eval₂Hom_const_apply, Pi.zero_apply]

theorem conjugatePresentationsAtOf_holds : ConjugatePresentationsAtOf := by
  intro hcyc hext g M hM hconj τ hτ L _ _ i y hy hζ F _ _ ρ hρ s k hk hks σ hσ
  obtain ⟨φ, hφ⟩ := hext L i s
  obtain ⟨ζ₁, hζ₁⟩ := (hcyc M hM L i s hζ).1
  have hφζ : φ (levelRootOfUnity M 1) = levelRootOfUnity M k := by
    rw [← hζ₁, hφ, hks ζ₁ hζ₁]
  obtain ⟨τ', κ', hτ', hnull, hrel⟩ := hconj φ k hk hφζ σ hσ τ hτ
  obtain ⟨κ₀, hκ₀⟩ := hy
  have hcomp : (φ : ℂ →+* ℂ).comp i = s := RingHom.ext hφ
  refine ⟨τ', κ' * φ κ₀, hτ', ?_, ?_⟩
  · ext P
    rw [hρ, thetaRelations, twistedThetaRelations, mem_ker_eval₂Hom_const_iff,
      mem_ker_eval₂Hom_const_iff, hrel, map_map, hcomp]
  · rw [hnull, hκ₀]
    funext c
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, hφ, mul_assoc]

end AbcNumberFields.ThetaHeights
