module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.StabilizerOrbits

@[expose] public section

namespace AbcNumberFields.ThetaHeights

open Matrix

theorem nullStabilizerFree_of_stages (g M : ℕ) (hmul : SiegelActionMul)
    (hfin : SiegelFixedFiniteOrder) (hmink : FiniteOrderCongruentOne)
    (hcong : NullStabilizerCongruent g M) : NullStabilizerFree g M := by
  intro γ τ hγ hτ hfix
  rcases hcong γ hγ with h | h
  · left
    obtain ⟨k, hk, hpow⟩ := hfin g γ τ hγ.1 hτ hfix
    exact hmink _ γ 3 k le_rfl hk hpow h
  · right
    have hneg : -γ ∈ symplecticGroup (Fin g) ℤ := SymplecticGroup.neg_mem hγ.1
    have hfix' : siegelAction (-γ) τ = τ := by
      rw [(hmul g γ γ τ hγ.1 hγ.1 hτ).2]
      exact hfix
    obtain ⟨k, hk, hpow⟩ := hfin g (-γ) τ hneg hτ hfix'
    have h1 : -γ = 1 := hmink _ (-γ) 3 k le_rfl hk hpow h
    rw [← neg_neg γ, h1]

theorem nullMapCongruent_of_stages (hB : ThetaNullsGiveTorsionValues) (hE : TorsionValuesGiveImage)
    (hLift : TorusMapLift) (hPer : LiftPeriodic) (hAff : TorusMapAffine)
    (hInj : ThetaMapInjective) (hJ : AffineTorusMapSymplectic) (g : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → 2 * K ∣ M →
      ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' → NullProportional M τ τ' →
        ∃ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ ∧
          CongruentOne (M * 2) γ ∧ τ' = siegelAction γ τ := by
  obtain ⟨K, hK, hE'⟩ := hE g 2 le_rfl
  refine ⟨K, hK, fun M hM hdiv τ τ' hτ hτ' hprop => ?_⟩
  have h2 : 2 ∣ M := dvd_trans ⟨K, rfl⟩ hdiv
  have hKM : K ∣ M := dvd_trans ⟨2, by ring⟩ hdiv
  have htors := fun p q => hB g 2 M τ τ' p q hM h2 hτ.1 hτ'.1 hprop
  obtain ⟨F, hFd, hF⟩ := hLift g 2 τ τ' le_rfl hτ hτ' (hE' M hM hKM τ τ' hτ hτ' htors)
  have hper := hPer g 2 τ τ' F le_rfl hτ hτ' hFd.continuous hF
  obtain ⟨R, b, hRb⟩ := hAff g 2 τ F two_pos hτ hFd hper
  have hF' : ∀ z, ThetaProportional 2 τ τ' z (R *ᵥ z + b) := fun z => by
    rw [← hRb z]
    exact hF z
  have hlab : ∀ p q, ∃ p' q' : Fin g → ℤ, R *ᵥ torsionPoint τ M p q + b =
      torsionPoint τ' M p q + ((2 : ℕ) : ℂ) • latticePoint τ' p' q' := by
    intro p q
    obtain ⟨κ₁, hκ₁, e₁⟩ := hF' (torsionPoint τ M p q)
    obtain ⟨κ₂, hκ₂, e₂⟩ := htors p q
    refine hInj g 2 τ' _ _ le_rfl hτ' ⟨κ₁ / κ₂, div_ne_zero hκ₁ hκ₂, ?_⟩
    rw [e₁, e₂, smul_smul, div_mul_cancel₀ _ hκ₂]
  exact hJ g 2 M τ τ' R b le_rfl hM h2 hτ hτ' hF' hlab

theorem nullMapSeparates_of_stages (hB : ThetaNullsGiveTorsionValues) (hE : TorsionValuesGiveImage)
    (hLift : TorusMapLift) (hPer : LiftPeriodic) (hAff : TorusMapAffine)
    (hInj : ThetaMapInjective) (hJ : AffineTorusMapSymplectic) (hS : CongruentThetaNullsScalar)
    (g : ℕ) : ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → NullMapSeparates g M := by
  obtain ⟨K, hK, hC⟩ := nullMapCongruent_of_stages hB hE hLift hPer hAff hInj hJ g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM hdiv τ τ' hτ hτ' hprop => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ'⟩ :=
    hC M hM (dvd_trans ⟨K₂, rfl⟩ hdiv) τ τ' hτ hτ' hprop
  refine ⟨γ, hS' M hM (dvd_trans ⟨2 * K, by ring⟩ hdiv)
    (dvd_trans ⟨K * K₂, by ring⟩ hdiv) γ τ hγ hcong hτ ?_, hτ'⟩
  rw [← hτ']
  exact hprop

theorem nullStabilizerCongruent_of_stages (hB : ThetaNullsGiveTorsionValues)
    (hE : TorsionValuesGiveImage) (hLift : TorusMapLift) (hPer : LiftPeriodic)
    (hAff : TorusMapAffine) (hInj : ThetaMapInjective) (hJ : AffineTorusMapSymplectic)
    (hsieg : SiegelActionSiegel) (hmul : SiegelActionMul) (hone : SiegelActionOne)
    (hgen : SiegelGenericFree) (g : ℕ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → NullStabilizerCongruent g M := by
  obtain ⟨K, hK, hC⟩ := nullMapCongruent_of_stages hB hE hLift hPer hAff hInj hJ g
  obtain ⟨τ₀, hτ₀, hfree⟩ := hgen g
  refine ⟨2 * K * 3, by positivity, fun M hM hdiv γ hγ => ?_⟩
  have h3 : (3 : ℤ) ∣ ((M * 2 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K, by ring⟩ (dvd_mul_of_dvd_left hdiv 2))
  obtain ⟨γ', hγ', hcong, heq⟩ := hC M hM (dvd_trans ⟨3, rfl⟩ hdiv) τ₀ (siegelAction γ τ₀) hτ₀
    (hsieg g γ τ₀ hγ.1 hτ₀).2 (hγ.2 τ₀ hτ₀)
  let G : symplecticGroup (Fin g) ℤ := ⟨γ', hγ'⟩
  have hδγ' : ((G⁻¹ : symplecticGroup (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) *
      γ' = 1 := congrArg Subtype.val (inv_mul_cancel G)
  have hγ'δ : γ' * ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel G)
  set δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ := ((G⁻¹ : symplecticGroup (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
  have hδ : δ ∈ symplecticGroup (Fin g) ℤ := (G⁻¹).2
  have hfix : siegelAction (δ * γ) τ₀ = τ₀ := by
    rw [(hmul g δ γ τ₀ hδ hγ.1 hτ₀).1, heq, ← (hmul g δ γ' τ₀ hδ hγ' hτ₀).1, hδγ', hone]
  have hγeq : γ = γ' * (δ * γ) := by rw [← mul_assoc, hγ'δ, one_mul]
  rcases hfree (δ * γ) (Submonoid.mul_mem _ hδ hγ.1) hfix with h | h
  · left
    rw [hγeq, h, mul_one]
    exact fun i j => dvd_trans h3 (hcong i j)
  · right
    rw [hγeq, h, mul_neg, mul_one, neg_neg]
    exact fun i j => dvd_trans h3 (hcong i j)

end AbcNumberFields.ThetaHeights
