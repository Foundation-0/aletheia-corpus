module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaImageFieldOfDefinition

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

private theorem mem_thetaRelations_iff {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (Characteristic g M) L) :
    P ∈ thetaRelations L i τ M ↔
      ∀ z, eval (fun c => thetaFunction M τ z c) (P.map i) = 0 := by
  rw [thetaRelations, RingHom.mem_ker, funext_iff]
  refine forall_congr' fun z => ?_
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => thetaFunction M τ z c) P
  rw [MvPolynomial.coe_eval₂Hom, Pi.zero_apply, MvPolynomial.eval_map]
  exact Eq.congr_left h

private theorem twistCharacteristic_one (hM : 0 < M) (c : Characteristic g M) :
    twistCharacteristic hM 1 c = c := by
  refine Prod.ext rfl (funext fun j => Fin.ext ?_)
  simp [twistCharacteristic, Nat.mod_eq_of_lt (c.2 j).isLt]

private theorem twistScalar_one (c : Characteristic g M) : twistScalar M 1 c = 1 := by
  simp [twistScalar, Nat.div_eq_of_lt (c.2 _).isLt]

private theorem levelRootOfUnity_fixed (hM : 0 < M) {L : Type} [Field L] (i : L →+* ℂ)
    (hζ : ∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) (φ : ℂ ≃+* ℂ) (hφ : ∀ a, φ (i a) = i a) :
    φ (levelRootOfUnity M 1) = levelRootOfUnity M 1 := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero _ hM.ne'
  have hi : IsPrimitiveRoot (i ζ) (M ^ 2) := hζ.map_of_injective i.injective
  have he : IsPrimitiveRoot (levelRootOfUnity M 1) (M ^ 2) := by
    have := Complex.isPrimitiveRoot_exp (M ^ 2) hM2
    simpa [levelRootOfUnity, mul_div_assoc] using this
  have : NeZero (M ^ 2) := ⟨hM2⟩
  obtain ⟨j, -, hj⟩ := hi.eq_pow_of_pow_eq_one he.pow_eq_one
  rw [← hj, ← map_pow, hφ]

variable (M) in
private theorem thetaRelationsOverL_of (hM : 0 < M)
    (hNZ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → thetaConstant M τ ≠ 0)
    (hC : ConjugateThetaAt g M hM) (hS : NullMapSeparates g M)
    (hR : ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      InNullStabilizer M γ → Siegel τ →
        thetaRelations ℂ (RingHom.id ℂ) (siegelAction γ τ) M = thetaRelations ℂ (RingHom.id ℂ) τ M)
    (hD : AutStableIdealDescends) : ThetaRelationsOverL g M := by
  intro τ hτ L _ _ i y hy hζ
  obtain ⟨κ₀, hκ₀⟩ := hy
  have hstable : ∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) →
      ∀ P ∈ thetaRelations ℂ (RingHom.id ℂ) τ M,
        P.map (φ : ℂ →+* ℂ) ∈ thetaRelations ℂ (RingHom.id ℂ) τ M := by
    intro φ hφ P hP
    obtain ⟨τ', κ, hτ', hθ, hrel⟩ := hC φ 1 (Nat.coprime_one_left M)
      (by simpa using levelRootOfUnity_fixed hM i hζ φ hφ) (Equiv.refl _)
      (fun c => (twistCharacteristic_one hM c).symm) τ hτ
    simp only [twistScalar_one, one_mul, Equiv.refl_apply] at hθ hrel
    have hθ' : thetaConstant M τ' = (κ * φ κ₀) • (i ∘ y) := by
      funext c
      have := congrFun hθ c
      rw [hκ₀] at this
      simpa [hφ, mul_assoc] using this
    have hκ₀0 : κ₀ ≠ 0 := by
      rintro rfl
      exact hNZ τ hτ (by simpa using hκ₀)
    have hprop : thetaConstant M τ' = (κ * φ κ₀ / κ₀) • thetaConstant M τ := by
      rw [hθ', hκ₀, smul_smul, div_mul_cancel₀ _ hκ₀0]
    have hne : κ * φ κ₀ / κ₀ ≠ 0 := by
      intro h0
      exact hNZ τ' hτ' (by rw [hprop, h0, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hS τ τ' hτ hτ' ⟨_, hne, hprop⟩
    rw [← hR γ τ hγ hτ, mem_thetaRelations_iff, MvPolynomial.map_id]
    rw [mem_thetaRelations_iff, MvPolynomial.map_id] at hP
    exact (hrel P).mp hP
  have hcomap : Ideal.comap (MvPolynomial.map i) (thetaRelations ℂ (RingHom.id ℂ) τ M) =
      thetaRelations L i τ M := by
    ext P
    rw [Ideal.mem_comap, mem_thetaRelations_iff, mem_thetaRelations_iff, MvPolynomial.map_id]
  rw [← hcomap]
  exact hD L i _ _ hstable

theorem thetaRelationsOverLOf_holds : ThetaRelationsOverLOf := by
  intro hNZ hC hS hR hD g
  obtain ⟨M₁, hM₁, h₁⟩ := hC g
  obtain ⟨M₂, hM₂, h₂⟩ := hS g
  obtain ⟨M₃, hM₃, h₃⟩ := hR g
  obtain ⟨M₄, hM₄, h₄⟩ := hNZ g
  refine ⟨M₁ * M₂ * M₃ * M₄, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M :=
    (Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₂ : M₂ ∣ M :=
    (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans ((Dvd.intro _ rfl).trans hdvd))
  have d₃ : M₃ ∣ M := (Dvd.intro_left _ rfl).trans ((Dvd.intro _ rfl).trans hdvd)
  have d₄ : M₄ ∣ M := (Dvd.intro_left _ rfl).trans hdvd
  exact thetaRelationsOverL_of M hM (h₄ M hM d₄) (h₁ M hM d₁) (h₂ M hM d₂)
    (fun γ τ hγ hτ => h₃ M hM d₃ γ τ hγ hτ) hD

end AbcNumberFields.ThetaHeights
