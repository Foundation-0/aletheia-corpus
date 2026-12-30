module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem conjugateThetaOut_of_stages (hfacts : CyclotomicFieldFacts)
    (hdesc : ∀ g M : ℕ, BiconeFourierDescent g M)
    (htwist : ∀ (g M : ℕ) (hM : 0 < M), CyclotomicBiconeTwist g M hM)
    (hzeroOf : ConjugateBiconeZeroOf) (hfibOf : ConjugateFibrePointOf)
    (hB : ThetaBiconeImage) (hχ : ThetaChiNonvanishing) (hT : TwistTransversal)
    (hv : ThetaVectorNonzero) (hsame : ProportionalThetaNullsSameImage) (hsc : TwistScalarFacts)
    (hof : ConjugateThetaAtOf) (hhom : TwistedRelationsHomogeneous)
    (hprime : TwistedRelationsPrime) (htrd : TwistedRelationsTrdeg) (hpeq : PrimeEqOfTrdeg)
    (hctrd : ConjugateIdealTrdeg) (hzero : ConjugateThetaAtZero) : ConjugateThetaOut := by
  intro g
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨1, one_pos, fun M hM _ => hzero M hM⟩
  obtain ⟨M₁, hM₁, h₁⟩ := hfibOf hB hχ hT hv hsame hsc g
  refine ⟨2 * M₁, by positivity, fun M hM hdvd => ?_⟩
  have h2d : 2 ∣ M := Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd
  have h2 : 2 ≤ M := Nat.le_of_dvd hM h2d
  exact hof hhom hprime htrd hpeq hctrd g M hM hg h2 h2d
    (h₁ M hM (Dvd.dvd.trans ⟨2, by ring⟩ hdvd)
      (hzeroOf hfacts g M hM (hdesc g M) (htwist g M hM)))

theorem thetaPresentationsOut_of_stages (hAt : ThetaPresentationsAtOf)
    (hcyc : CyclotomicExponent) (hbij : TwistBijective) (hsc : TwistScalarFacts)
    (hrefl : TwistedRelationsRefl) (hCof : ConjugatePresentationsAtOf) (hext : ExtendToRingAut)
    (hconj : ConjugateThetaOut)
    (hN : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → NormalizedFormAt g M hM)
    (hB : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ BracketIntegralAt g M hM N₁) : ThetaPresentationsOut := by
  intro g
  obtain ⟨M₁, hM₁, h₁⟩ := hconj g
  obtain ⟨M₂, hM₂, h₂⟩ := hN g
  obtain ⟨M₃, hM₃, h₃⟩ := hB g
  refine ⟨M₁ * M₂ * M₃, by positivity, fun M hM hdvd => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂ * M₃, by ring⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁ * M₃, by ring⟩ hdvd
  have d₃ : M₃ ∣ M := Dvd.dvd.trans ⟨M₁ * M₂, by ring⟩ hdvd
  obtain ⟨N₁, hN₁, hb⟩ := h₃ M hM d₃
  exact ⟨N₁, hN₁, hAt hcyc hbij hsc hrefl g M hM N₁ (hCof hcyc hext g M hM (h₁ M hM d₁))
    (h₂ M hM d₂) hb⟩

end AbcNumberFields.ThetaHeights
