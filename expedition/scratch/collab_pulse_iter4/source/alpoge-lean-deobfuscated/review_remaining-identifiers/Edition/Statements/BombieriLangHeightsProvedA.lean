/- Reading edition
The proof transfers seven height bounds from the imported results by identifying the
underlying arithmetic definitions, converting height transfer sites in both directions,
and proving that the two definitions of hyperbolicity modulo a subset agree. It then
combines the four projective and three logarithmic bounds to establish FromEquations.
-/

import Statements.BombieriLangHeights
import P.Arithmetic.L.LogarithmicBoundsFromUniformPoints
import P.Arithmetic.D.DoubleExponentialInputInstances

namespace BombieriLangHeightFromEquationsProof

theorem definitions_eq :
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Bounded = @_root_.ArithmeticCore.V.Vojta.Bounded2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Exceptional = @_root_.ArithmeticCore.V.Vojta.Exceptional2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.AlgOfSize = @_root_.ArithmeticCore.V.Vojta.AlgOfSize2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.EffectiveForm.Specialises = @_root_.ArithmeticCore.V.Vojta.Specialises2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.wedgeD = @_root_.ArithmeticCore.V.SchemeSetting2.wedgeD2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.PluriForm = @_root_.ArithmeticCore.V.SchemeSetting2.PluriForm2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsRegularOn = @_root_.ArithmeticCore.V.SchemeSetting2.IsRegularOn2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.HasTrdeg = @_root_.ArithmeticCore.V.SchemeSetting2.HasTrdeg2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsDivisorial = @_root_.ArithmeticCore.V.SchemeSetting2.IsDivisorial2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IndependentRatios = @_root_.ArithmeticCore.V.SchemeSetting2.IndependentRatios2 ∧
    @BombieriLangHeights.Arithmetic.VojtaInequality.SchemeSetting.IsGeneralType = @_root_.ArithmeticCore.V.SchemeSetting2.IsGeneralType2 ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.count = @_root_.ArithmeticCore.HeightTransfer2.count2 ∧
    @BombieriLangHeights.Arithmetic.HeightTransfer.Data = @_root_.ArithmeticCore.HeightTransfer2.Data2 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Space = @_root_.ArithmeticCore.Hyperbolic2.ComplexVec ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.NoEntireCurve = @_root_.ArithmeticCore.Hyperbolic2.NoEntireCurve2 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.OffBoundary = @_root_.ArithmeticCore.Hyperbolic2.Log2.OffBoundary2 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogOn = @_root_.ArithmeticCore.Hyperbolic2.Log2.IsLogOn2 ∧
    @BombieriLangHeights.Arithmetic.Hyperbolic.Log.IsLogGeneralType = @_root_.ArithmeticCore.Hyperbolic2.Log2.IsLogGeneralType2 ∧
    @BombieriLangHeights.Arithmetic.Brody.value = @_root_.ArithmeticCore.Brody2.value2 ∧
    @BombieriLangHeights.Arithmetic.Brody.IsForm = @_root_.ArithmeticCore.Brody2.IsForm2 ∧
    @BombieriLangHeights.Arithmetic.Brody.cone = @_root_.ArithmeticCore.Brody2.cone2 ∧
    @BombieriLangHeights.Arithmetic.Brody.boundary = @_root_.ArithmeticCore.Brody2.boundary2 ∧
    @BombieriLangHeights.Arithmetic.ProjectiveHeights.zerosAt = @_root_.ArithmeticCore.ProjectiveHeights2.zerosAt2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def toImportedHeightTransferSite2 {M : ℕ} (X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M) : _root_.ArithmeticCore.HeightTransfer2.ImportedHeightTransferSite M :=
  @_root_.ArithmeticCore.HeightTransfer2.ImportedHeightTransferSite.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

def ofImportedHeightTransferSite {M : ℕ} (X : _root_.ArithmeticCore.HeightTransfer2.ImportedHeightTransferSite M) : BombieriLangHeights.Arithmetic.HeightTransfer.Site M :=
  @BombieriLangHeights.Arithmetic.HeightTransfer.Site.mk M X.K X.field X.charZero X.n X.x X.T X.D X.one X.top X.basis X.dual

theorem inverse {M : ℕ} : (∀ X : BombieriLangHeights.Arithmetic.HeightTransfer.Site M, ofImportedHeightTransferSite (toImportedHeightTransferSite2 X) = X) ∧
    ∀ X : _root_.ArithmeticCore.HeightTransfer2.ImportedHeightTransferSite M, toImportedHeightTransferSite2 (ofImportedHeightTransferSite X) = X :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem chainIff {N : ℕ} (S : Set (Fin N → ℂ)) (L : ℝ) (p q : Fin N → ℂ) :
    BombieriLangHeights.Arithmetic.Hyperbolic.Chain S L p q ↔ _root_.ArithmeticCore.Hyperbolic2.ImportedChain S L p q := by
  constructor
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih
  · intro h
    induction h with
    | refl p c hc => exact .refl p c hc
    | step L p X a c h1 h2 h3 h4 _ ih => exact .step L p X a c h1 h2 h3 h4 ih

theorem hyperbolicModuloIff {N : ℕ} (S Δ : Set (Fin N → ℂ)) :
    BombieriLangHeights.Arithmetic.Hyperbolic.HyperbolicModulo S Δ ↔ _root_.ArithmeticCore.Hyperbolic2.importedHyperbolicModulo S Δ :=
  ⟨fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chainIff S L p q).2 hL.2⟩,
    fun h p hp q hq hc => h p hp q hq fun ε hε => (hc ε hε).imp fun L hL => ⟨hL.1, (chainIff S L p q).1 hL.2⟩⟩

theorem projectiveLevelWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.LevelWith G ↔ _root_.ArithmeticCore.ProjectiveHeights2.importedProjectiveLevelWith G :=
  ⟨fun h g M r m B e X => h g M r m B e (ofImportedHeightTransferSite X),
    fun h g M r m B e X => h g M r m B e (toImportedHeightTransferSite2 X)⟩

theorem generalCase_iff_imported (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.GeneralWith G ↔ _root_.ArithmeticCore.ProjectiveHeights2.projectiveGeneralWith G :=
  ⟨fun h g M X => h g M (ofImportedHeightTransferSite X),
    fun h g M X => h g M (toImportedHeightTransferSite2 X)⟩

theorem projectiveSpecialWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.SpecialWith G ↔ _root_.ArithmeticCore.ProjectiveHeights2.projectiveSpecialWith G :=
  ⟨fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨toImportedHeightTransferSite2 X, hX⟩,
    fun h g M hM F _ _ y hy => (h g M hM F y hy).elim Or.inl fun hX => hX.elim fun X hX => Or.inr ⟨ofImportedHeightTransferSite X, hX⟩⟩

theorem projectiveHyperbolicWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.ProjectiveHeights.HyperbolicWith G ↔ _root_.ArithmeticCore.ProjectiveHeights2.projectiveHyperbolicWith G :=
  ⟨fun h g M E hM hE F _ _ σ θ hθ y hy hAlternative => h g M E hM hE F σ θ hθ y hy (hAlternative.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (hyperbolicModuloIff _ _).2 h3⟩),
    fun h g M E hM hE F _ _ σ θ hθ y hy hAlternative => h g M E hM hE F σ θ hθ y hy (hAlternative.elim (fun x => Or.inl x)
      fun ⟨s, a, f, h1, h2, h3⟩ => Or.inr ⟨s, a, f, h1, h2, (hyperbolicModuloIff _ _).1 h3⟩)⟩

theorem logarithmicGeneralWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.GeneralWith G ↔ _root_.ArithmeticCore.DoubleExpInput.importedLogarithmicGeneralWith G :=
  ⟨fun h g M r e B X => h g M r e B (ofImportedHeightTransferSite X),
    fun h g M r e B X => h g M r e B (toImportedHeightTransferSite2 X)⟩

theorem logarithmicSpecialWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.SpecialWith G ↔ _root_.ArithmeticCore.DoubleExpInput.importedLogarithmicSpecialWith G :=
  ⟨fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨toImportedHeightTransferSite2 X, hX⟩,
    fun h g M r e B hD F _ _ y hy hB => (h g M r e B hD F y hy hB).elim (fun x => Or.inl x)
      fun hX => hX.elim fun X hX => Or.inr ⟨ofImportedHeightTransferSite X, hX⟩⟩

theorem logarithmicHyperbolicWithIff (G : ℕ → ℕ) : BombieriLangHeights.Arithmetic.LogarithmicHeights.HyperbolicWith G ↔ _root_.ArithmeticCore.DoubleExpInput.importedLogarithmicHyperbolicWith G :=
  ⟨fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((hyperbolicModuloIff _ _).2 hm),
    fun h g M r s e a' t E a B f h1 h2 h3 h4 F _ _ σ θ hθ hm =>
      h g M r s e a' t E a B f h1 h2 h3 h4 F σ θ hθ ((hyperbolicModuloIff _ _).1 hm)⟩

theorem iff : BombieriLangHeights.FromEquations ↔
    ((type_of% @ArithmeticCore.ProjectiveHeights2.recursive_step_holds) ∧
      (type_of% @ArithmeticCore.ProjectiveHeights2.projectiveGeneralBound) ∧
      (type_of% @ArithmeticCore.ProjectiveHeights2.projectiveSpecialBound) ∧
      (type_of% @ArithmeticCore.ProjectiveHeights2.projectiveHyperbolicBound) ∧
      (type_of% @ArithmeticCore.DoubleExpInput.importedLogarithmicGeneralBound) ∧
      (type_of% @ArithmeticCore.DoubleExpInput.importedLogarithmicSpecialBound) ∧
      (type_of% @ArithmeticCore.DoubleExpInput.importedLogarithmicHyperbolicBound)) :=
  and_congr (projectiveLevelWithIff _) (and_congr (generalCase_iff_imported _) (and_congr (projectiveSpecialWithIff _) (and_congr (projectiveHyperbolicWithIff _)
    (and_congr (logarithmicGeneralWithIff _) (and_congr (logarithmicSpecialWithIff _) (logarithmicHyperbolicWithIff _))))))

theorem published_result : BombieriLangHeights.FromEquations :=
  iff.2 ⟨ArithmeticCore.ProjectiveHeights2.recursive_step_holds, ArithmeticCore.ProjectiveHeights2.projectiveGeneralBound, ArithmeticCore.ProjectiveHeights2.projectiveSpecialBound, ArithmeticCore.ProjectiveHeights2.projectiveHyperbolicBound, ArithmeticCore.DoubleExpInput.importedLogarithmicGeneralBound, ArithmeticCore.DoubleExpInput.importedLogarithmicSpecialBound, ArithmeticCore.DoubleExpInput.importedLogarithmicHyperbolicBound⟩

end BombieriLangHeightFromEquationsProof
