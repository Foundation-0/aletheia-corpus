module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.ConjugateEmbeddings
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Fourier
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Rationality

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

theorem biconeFourier_of_stages (hdOf : BiconeFourierDescentOf) (htOf : CyclotomicBiconeTwistOf)
    (heOf : BiconeFourierExpansionOf) (huOf : FourierUniquenessSiegelOf)
    (hcOf : BiconeFourierCoeffTwistOf) (hcomp : ∀ g M : ℕ, BiconeComponentsVanish g M)
    (hfin : ∀ g M : ℕ, MonomialFourierFinite g M) (hexp : ∀ g M : ℕ, MonomialThetaExpansion g M)
    (htor : TorusSeriesUnique) (hlat : ∀ g M : ℕ, MonomialFourierLattice g M)
    (hker : KernelSpanSubfield) (hmt : ∀ (g M : ℕ) (hM : 0 < M), MonomialFourierTwist g M hM)
    (hbt : ∀ g M : ℕ, BiconeTwistComponent g M) :
    (∀ g M : ℕ, BiconeFourierDescent g M) ∧
      ∀ (g M : ℕ) (hM : 0 < M), CyclotomicBiconeTwist g M hM := by
  have hE : ∀ g M : ℕ, BiconeFourierExpansion g M := fun g M => heOf g M (hfin g M) (hexp g M)
  have hU := huOf htor
  refine ⟨fun g M => hdOf g M (hcomp g M) (hfin g M) (hE g M) (hU g) (hlat g M) hker,
    fun g M hM => htOf g M hM (hcomp g M) (hfin g M) (hE g M) (hU g) (hlat g M)
      (hcOf g M hM (hfin g M) (hmt g M hM)) (hbt g M)⟩

theorem bracketIntegralOut_of_stages (hOf : BracketIntegralAtOf)
    (h₁ : KaehlerWronskianQuotient) (h₂ : KaehlerWronskianExpand) (h₃ : TopFormsLine)
    (h₄ : WronskianBaseChange) (h₅ : RealizeInjective) (h₆ : RealizeAeval)
    (h₇ : RealizeWronskianCoefficient) (hχ : ThetaChiNonvanishing)
    (hU : UniversalBracketIntegralOut) :
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ∃ N₁ : ℕ, 0 < N₁ ∧ BracketIntegralAt g M hM N₁ := by
  intro g
  obtain ⟨M₁, hM₁, hU'⟩ := hU g
  refine ⟨4 * M₁, by positivity, fun M hM hdvd => ?_⟩
  obtain ⟨N₁, hN₁, hu⟩ := hU' M hM (Dvd.dvd.trans ⟨4, by ring⟩ hdvd)
  exact ⟨N₁, hN₁, hOf h₁ h₂ h₃ h₄ h₅ h₆ h₇ hχ g M hM N₁ (Dvd.dvd.trans ⟨M₁, rfl⟩ hdvd) hu⟩

theorem canonicalIdentityExists_of_stages (hOf : CanonicalIdentityExistsOf)
    (hrOf : CanonicalFunctionRationalOf)
    (hF : ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → FibreJacobianIntegral g M)
    (h₁ : WronskianSingleValued) (h₂ : WronskianContinuousOnBicone)
    (h₃ : GraphPresentationAtPoint) (h₄ : ContinuousRootRational) (h₅ : DiscriminantDenominator)
    (h₆ : BiconeIdealPrime) (h₇ : ThetaFunctionNotZero) (h₈ : ThetaAnalytic)
    (h₉ : ZeroLocusClosureOffPolynomial) (h₁₀ : ThetaChiNonvanishing)
    (hdesc : ∀ g M : ℕ, CanonicalIdentityDescent g M) : CanonicalIdentityExists :=
  hOf (hrOf hF h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀) hdesc

end AbcNumberFields.ThetaHeights
