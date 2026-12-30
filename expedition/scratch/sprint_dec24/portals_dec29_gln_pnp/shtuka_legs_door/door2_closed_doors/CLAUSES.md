# Results in comparator order

Root declarations and their immediate local type references. The ranges are inclusive. Repeated types from type_of% appear as their elaborated dependencies. Follow any name through DEFINITIONS.md or the typed graph. The proof holes belong to the challenge.

## Results.words

**L37621–37625**  `Results.words`

```lean
theorem words : MainClauses.ArithmeticGeometry.Words ∧ LocalCorrespondence.LLC ∧ CompletedLFunctionResults.CompletedLDataExist ∧ MainClauses.ArithmeticGeometry.Model.Extensions ∧ (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → MainClauses.ArithmeticGeometry.Model.AutomorphicFormDictionary ε rec) ∧
    (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Model.MultiplicityOne rec F ∧ MainClauses.ArithmeticGeometry.Field.Choices F) ∧
    MainClauses.ArithmeticGeometry.FlathDecomposition.Result ∧ MainClauses.ArithmeticGeometry.LocalConstantsAreDeligne ∧ MainClauses.ArithmeticGeometry.AutomorphicFormDictionary ∧ MainClauses.ArithmeticGeometry.Ring.PeriodRingsComparison ∧ MainClauses.ArithmeticGeometry.Ring.FontaineDefinitionsAgree ∧
    (MainClauses.ArithmeticGeometry.Ring.EveryField ∧ MainClauses.ArithmeticGeometry.Ring.Applications ∧ MainClauses.ArithmeticGeometry.Ring.Weights ∧ ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Place.Words F) ∧
    (ReciprocityAllWeights.LocalGlobalCompatibility.WeilDeligneDefinitionsAgree ∧ ReciprocityAllWeights.LocalGlobalCompatibility.DeRhamDefinitionsAgree ∧ ReciprocityAllWeights.LocalGlobalCompatibility.RingsAgree) ∧ MainClauses.ArithmeticGeometry.Existence ∧ ArtinSatoTate.FrobeniusExistsAtEveryPlace := sorry
```


**L4316–4317**  `ArtinSatoTate.FrobeniusExistsAtEveryPlace`

```lean
def FrobeniusExistsAtEveryPlace : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L]
  (v : HeightOneSpectrum (𝓞 F)), Nonempty (FrobAt L v)
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L8289–8292**  `LocalCorrespondence.LLC`

```lean
def LLC : Prop := All ∧ LocalDataNonempty ∧ (∃ a ε r, IsLocalLanglandsData a ε r) ∧ (∀ a a', IsArt a → IsArt a' → a = a') ∧
  (∀ a ε ε', IsArt a → IsEps a ε → IsEps a ε' → ∀ x (D : Ms x) n (V : WD x n), ε x D.ψ V.tr = ε' x D.ψ V.tr) ∧
  (∀ a ε r a' ε' r', IsLocalLanglandsData a ε r → IsLocalLanglandsData a' ε' r' → ∀ x n σ, (r x n σ).Iso (r' x n σ)) ∧
  ∀ a ε r, IsLocalLanglandsData a ε r → HenniartUniqueness a ε r ∧ Natural a ε r
```


**L9328–9329**  `CompletedLFunctionResults.CompletedLDataExist`

```lean
def CompletedLDataExist : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ c, ∃ A : Aux F, A.c = c) ∧
  (∀ n (χ : Fam F n), ∃ χ', IsDualParameterFamily χ χ') ∧ ∀ n n' (φ : Fam F n) (φ' : Fam F n'), ∃ χ, φ.IsTensorFamily φ' χ
```


**L9572–9576**  `ReciprocityAllWeights.LocalGlobalCompatibility.WeilDeligneDefinitionsAgree`

```lean
def WeilDeligneDefinitionsAgree : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ → FontaineMazurTheory.IsDeRham ρ →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ), PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P → ∀ V : WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r,
      IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf (ρ.comp i.autCongr.toMonoidHom)) V ↔ IsFontaineWeilDeligneAt (ρ.comp i.autCongr.toMonoidHom) e V
```


**L9593–9598**  `ReciprocityAllWeights.LocalGlobalCompatibility.DeRhamDefinitionsAgree`

```lean
def DeRhamDefinitionsAgree : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ →
    let IsLocal (e : AlgebraicClosure F →+* PadicAlgCl ℓ) (H : Subgroup (PadicHodge.Γ ℓ)) (L : PadicHodge.LRep ℓ r) : Prop :=
      (∀ g, g ∈ H ↔ ∀ x : F, g (e (algebraMap F _ x)) = e (algebraMap F _ x)) ∧
        ∀ (g : PadicHodge.Γ ℓ) (s : Gal(AlgebraicClosure F/F)), (∀ x, e (s x) = g (e x)) → L g = ρ s
    (∀ e, ∃ H L, IsLocal e H L) ∧ (FontaineMazurTheory.IsDeRham ρ ↔ ∀ e H L, IsLocal e H L → PadicHodge.DeR H L)
```


**L9600–9604**  `ReciprocityAllWeights.LocalGlobalCompatibility.RingsAgree`

```lean
def RingsAgree : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ f : PadicHodge.BdR ℓ ≃+* FontaineMazurTheory.DeRhamPeriods ℓ,
    (∀ c : ℤ_[ℓ], f (algebraMap _ _ c) = algebraMap ℚ_[ℓ] _ c) ∧
    (∀ (g : PadicHodge.Γ ℓ) φ, PeriodRingTheory.IsLift ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (MulSemiringAction.toRingHom _ _ g) φ ↔ ∀ x, φ (f x) = f (PadicHodge.σD g x)) ∧
    f '' Set.range (algebraMap (PadicHodge.BdRPlus ℓ) (PadicHodge.BdR ℓ)) = Set.range (PeriodRingTheory.toB ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]))
```


**L19589–19593**  `MainClauses.ArithmeticGeometry.LocalConstantsAreDeligne`

```lean
def LocalConstantsAreDeligne : Prop :=
  WeilDeligneTheory.IsEps WeilDeligneTheory.deligneEpsilon ∧ ∀ x : WeilDeligneTheory.Pt, WeilDeligneTheory.IsPhiL x (WeilDeligneTheory.localArtinMap₂ x) ∧
    (∀ (u : x.W) (g : x.D), (g : CharactersWithLocalConditions.G) = u → WeilDeligneTheory.localArtinMap₂ x (WeilDeligneTheory.weilReciprocityMap x u) = (WeilDeligneTheory.toAb g)⁻¹) ∧ WeilDeligneTheory.IsStd x (WeilDeligneTheory.psi x) ∧ WeilDeligneTheory.GoodPsi x (WeilDeligneTheory.psi x) ∧
    (WeilDeligneTheory.sd x (WeilDeligneTheory.psi x)).IsAddHaarMeasure ∧ (WeilDeligneTheory.sd x (WeilDeligneTheory.psi x)).real x.O = (x.q : ℝ) ^ (-(WeilDeligneTheory.nPsi x (WeilDeligneTheory.psi x) : ℝ) / 2) ∧
    CharactersWithLocalConditions.IsFrob x.k x.P (WeilDeligneTheory.Phi x.k x.P)⁻¹ ∧ ∀ u : x.W, WeilDeligneTheory.IsDeg x.k x.P u (WeilDeligneTheory.deg x.k x.P u)
```


**L22177–22177**  `MainClauses.ArithmeticGeometry.AutomorphicFormDictionary`

```lean
def AutomorphicFormDictionary : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], Dict.OverField k
```


**L22785–22786**  `MainClauses.ArithmeticGeometry.Words`

```lean
def Words : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ReciprocityAllWeights.CorrespondenceIsUnique ∧ LocalFields ∧ Parameters ∧ Components ∧ Multiplicities ∧
  NormPowers ∧ ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (A : AutomorphicTensorProduct.Isob k), AutomorphicTensorProduct.Unit A → LocalLanglandsTheory.TemperedFin A ∧ LocalLanglandsTheory.TemperedInf A
```


**L23620–23622**  `MainClauses.ArithmeticGeometry.Model.Extensions`

```lean
def Extensions : Prop := ArchimedeanWeilGroup.FieldModelsExist ∧ WeilDeligneDictionary.ForAllExtensionModels fun f k _ _ F K _ _ _ _ _ h s σ => ∀ (A : Isob f) (B : Isob k) (n : ℕ) (ψ : Fam K n), Has σ ψ B →
  (∀ φ : Fam F n, Has s φ A → (φ.Res ψ ↔ Transfer.IsBaseChange h A B)) ∧
  ∀ φ : Fam F (n * Module.finrank F K), Has s φ A → (ψ.Ind φ ↔ Transfer.IsInduction h B A)
```


**L23634–23634**  `MainClauses.ArithmeticGeometry.Model.MultiplicityOne`

```lean
def MultiplicityOne : Prop := ∀ n (φ ψ : Fam F n), Isobaric rec φ .univ → Isobaric rec ψ .univ → (∀ᶠ v in cofinite, (φ.fin v).Iso (ψ.fin v)) → φ.Iso ψ
```


**L23653–23654**  `MainClauses.ArithmeticGeometry.Model.AutomorphicFormDictionary`

```lean
def AutomorphicFormDictionary (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec) : Prop := WeilDeligneDictionary.ForAllNumberFieldModels fun _ _ F _ _ σ => Forms rec σ ∧ GaloisRepresentations σ ∧
  ∀ n (ψ : Fam F n) A, Has σ ψ A → LocalFactors ε σ ψ A ∧ GlobalFactors ε ψ A
```


**L24303–24304**  `MainClauses.ArithmeticGeometry.Field.Choices`

```lean
def Choices : Prop := (∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* F)) ∧ (∀ (k : Fld) [NumberField k] (σ : k ≃+* F), ∃ θ, IsChart σ θ) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ)
```


**L27339–27340**  `MainClauses.ArithmeticGeometry.Ring.PeriodRingsComparison`

```lean
def PeriodRingsComparison : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], GaussRing ℓ ∧ ∃ v f j α β, IsPeriodRingIdentification (ℓ := ℓ) v f j ∧ Images f ∧ IsSandwich j α β ∧ PeriodRingInvariantsAgree j
```


**L27344–27356**  `MainClauses.ArithmeticGeometry.Ring.FontaineDefinitionsAgree`

```lean
def FontaineDefinitionsAgree : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous R →
    (∀ i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F,
      FontaineMazurTheory.IsDeRham (R.comp i.autCongr.symm.toMonoidHom) ↔ ∀ e, IsDeRham (completion F e) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e)) ∧
    ∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ,
      let K := completion F e
      let ρ := ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e
      K.fixingSubgroup = (CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e) ∧ IsRep K ρ ∧
      (∀ (g : PadicHodge.Γ ℓ) (s : Gal(CharactersWithLocalConditions.Qb/F)), (∀ x, e (s x) = g (e x)) → ρ g = R s) ∧
      (ReciprocityAllWeights.LocalGlobalCompatibility.IsCrystalline R e ↔ IsCrystalline K ρ) ∧ (ReciprocityAllWeights.LocalGlobalCompatibility.IsSemistable R e ↔ IsSemistable K ρ) ∧
      (IsDeRham K ρ → ∀ h, ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e h ↔ ∀ i, gradedPieceDim (deRhamEmbeddingPart K ρ 1) i = h.count i) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P → ∀ V : WeilDeligneTheory.WeilDeligneRep₂ F (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r,
        IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V ↔ IsFontaineWeilDeligne K ρ (fun g => WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (PadicHodge.res e g)) V.N
```


**L27383–27390**  `MainClauses.ArithmeticGeometry.Ring.EveryField`

```lean
def EveryField : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous R →
    Nonempty (AlgebraicClosure F →+* PadicAlgCl ℓ) ∧ (∀ e, ∃ K ρ, IsLocal R e K ρ) ∧ (∀ e K ρ, IsLocal R e K ρ → IsRep K ρ) ∧
    (FontaineMazurTheory.IsDeRham R ↔ ∀ e K ρ, IsLocal R e K ρ → IsDeRham K ρ) ∧
    (FontaineMazurTheory.HasNonnegativeWeights R ↔ ∀ e K ρ, IsLocal R e K ρ → IsDeRham K ρ ∧ FontaineDdR K ρ ≤ DeRhamFiltrationTensor ℓ _ r 0) ∧
    ∀ e K ρ, IsLocal R e K ρ → IsDeRham K ρ →
      (∀ h, FontaineMazurTheory.HasSignedWeights R e h ↔ ∀ a, gradedPieceDim (deRhamEmbeddingPart K ρ 1) a = h.count a) ∧
      ∀ h, FontaineMazurTheory.HasTateWeights R e h ↔ ∀ a, gradedPieceDim (deRhamEmbeddingPart K ρ 1) a = (h.map (Nat.cast : ℕ → ℤ)).count a
```


**L27467–27468**  `MainClauses.ArithmeticGeometry.Ring.Applications`

```lean
def Applications : Prop :=
  OverLocalFields ∧ OverNumberFields ∧ ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity ∧ ReciprocityAllWeights.LocalGlobalCompatibility.ForMatchingPairs IsCompatibleAtEll
```


**L27499–27507**  `MainClauses.ArithmeticGeometry.Ring.Weights`

```lean
def Weights : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous R →
    (∀ C, (∀ (T : GL (Fin r) (PadicAlgCl ℓ)) Φ N q, C Φ N q → C (T.val * Φ * T⁻¹.val) (T.val * N * T⁻¹.val) q) →
      WeightMonodromyEveryPrime.AtEveryPrime R C → AlongEmbeddings R C) ∧
    Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) ∧ Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ ∀ c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F,
      let ρ := R.comp c.autCongr.symm.toMonoidHom
      (∀ (σ : PadicAlgCl ℓ ≃+* ℂ) (w : ℤ), IsGeometric ρ → MainClauses.ArithmeticGeometry.IsPure σ R w → AlongEmbeddings R (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · w)) ∧
      (IsGeometric ρ → IsSemisimple ρ → AlongEmbeddings R fun Φ _ _ => Module.End.IsSemisimple Φ.mulVecLin) ∧
      ∀ w : ℕ, WeightMonodromyEveryPrime.IsArithmetic ρ w → IsSemisimple ρ → AlongEmbeddings R (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · w)
```


**L27568–27582**  `MainClauses.ArithmeticGeometry.Existence`

```lean
structure Existence : Prop where
  pairs : AutomorphicRepresentationsGL.JPSSRankinSelbergLocalFactors
  central : AutomorphicRepresentationsGL.T.CentralCharacterExistsUnique ∧ (∀ (x : WeilDeligneTheory.Pt) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι x.v)), ρ.Good → ∃ ω, AutomorphicRepresentationsGL.IsLocalCentralCharacter ρ ω) ∧
    ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n), ∃ ω : x.Kˣ →* ℂˣ, Continuous ω ∧ σ.IsCentralCharacter ω
  artin : ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], CompletedLFunctionResults.ArtinFunctionalEquation F ε
  shifts (k : CharactersWithLocalConditions.Fld) [NumberField k] : Dict.Shifts k
  quadratic (k K : CharactersWithLocalConditions.Fld) [NumberField k] [NumberField K] : k ≤ K → k.relfinrank K = 2 → ∃ s θ η, AutomorphicRepresentationsGL.CycExt k K 2 s θ η
  weight : FunctorialOperations.ForPairs fun i _ _ _ σ ρ A => ∀ (w : ℤ) (Y), AutomorphicTensorProduct.Unit Y → A = Y.map (normTwist (-(w / 2) : ℝ)) →
    IsExact σ (ρ.comp i.autCongr.toMonoidHom) A fun _ => w
  embedding (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ : ℕ) [Fact ℓ.Prime] (v : HeightOneSpectrum (𝓞 k)) : (ℓ : 𝓞 k) ∈ v.asIdeal →
    ∃ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, PadicHodge.Ind e (WeilDeligneTheory.ptV k v).P
  frobenius (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K] : ∃ Φ j, 0 < j ∧ ReciprocityAllWeights.EtaleCohomologyOfVarieties.HasDegree K j Φ
  proper (p : ℕ) [Fact p.Prime] (K : PadicHodge.PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) (d : ℕ) : Proper.IsSmoothProper d f →
    ∀ (i r : ℕ) (R : Gal(PadicAlgCl p/K) →* GL (Fin r) (PadicAlgCl p)) (ρ : PadicHodge.Γ p → GL (Fin r) (PadicHodge.Qp p)),
      ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R → (∀ g : Gal(PadicAlgCl p/K), ρ (g.restrictScalars ℚ_[p]) = R g) → Ring.IsPure K ρ i
```


**L30884–30884**  `MainClauses.ArithmeticGeometry.FlathDecomposition.Result`

```lean
def Result : Prop := Universal ∧ ∀ (F : Type) [Field F] [NumberField F], Factorisation F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → Uniqueness F rec
```


**L32011–32015**  `MainClauses.ArithmeticGeometry.Place.Words`

```lean
def Words : Prop := (∀ v : HeightOneSpectrum (𝓞 F), ∃ Φ : (lf v).W, deg Φ = -1) ∧
  (∀ τ : F →+* ℂ, ComplexEmbedding.IsReal τ → ∃ (e : AlgebraicClosure F →+* ℂ) (c : Gal(AlgebraicClosure F/F)) (j : ArchimedeanLanglandsParameter.W τ),
    e.comp (algebraMap F _) = τ ∧ ComplexEmbedding.IsConj e c ∧ j.1.val = ⟨0, 0, 1, 0⟩) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], (∀ (ι : PadicAlgCl ℓ ≃+* ℂ) (τ : F →+* ℂ), ∃ e, under ι e = τ) ∧
    ∀ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ → WordsFor ρ
```


## Results.cusp_forms_are_covers

**L37627–37628**  `Results.cusp_forms_are_covers`

```lean
theorem cusp_forms_are_covers : (∀ (K : Type) [Field K] [NumberField K], ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n K, FormsAsCovers.Statement.IsCover f) ∧
    MainClauses.ArithmeticGeometry.CoverRepresentations.CoverEveryPlace.Result ∧ MainClauses.ArithmeticGeometry.AllSums.Covers := sorry
```


**L10130–10135**  `FormsOfAllRanks.Statement.Eigenform`

```lean
structure Eigenform (n : ℕ) (E : Type) [Field E] [NumberField E] where
  φ : GL (Fin n) 𝔸[E] → ℂ
  S : Finset (HeightOneSpectrum (𝓞 E))
  α : HeightOneSpectrum (𝓞 E) → Fin n → ℂ
  cusp : IsCuspForm φ
  satake : ∀ p ∉ S, HasSatake p φ (α p)
```


**L15347–15351**  `FormsAsCovers.Statement.IsCover`

```lean
def IsCover (f : Eigenform n E) : Prop :=
  ∀ (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z), Equipped L → IsAbsolute N →
    Nonempty (Labels N E) ∧ ∀ Λ : Labels N E, ∃ ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin n) ℂ,
      (∀ᶠ v in cofinite, (∃ u, Λ.IsFrob v u) ∧ ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = params f v) ∧
      ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤
```


**L23353–23356**  `MainClauses.ArithmeticGeometry.CoverRepresentations.CoverEveryPlace.Result`

```lean
def Result : Prop := CoverGroupIdentification ∧ WeilDeligneParameters ∧ (∀ (k : Fld) [NumberField k] n pos, Eigen.EveryRank k n pos) ∧ (∀ (K : Type) [Field K] [NumberField K], Forms K) ∧
  ∀ (L : Lin) [World L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z) (D : Datum) (f : D.Z ≃ₜ* Z), D.IsLanglands → Everywhere N D f →
    ∃ i : ∀ p : Nat.Primes, Qb →+* PadicAlgCl p, (∀ p (a : 𝓞 Qb), a ∈ D.P p ↔ ‖i p a‖ < 1) ∧
      ∀ (K : Type) [Field K] [NumberField K] (Λ : Labels N K) (k : Fld) [NumberField k] (σ : k ≃+* K), ∃ y, Composite D f σ Λ y i
```


**L32677–32681**  `MainClauses.ArithmeticGeometry.AllSums.Covers`

```lean
def Covers : Prop := (∀ (F : Type) [Field F] [NumberField F], ∀ n ≥ 1, ∀ x : ℝ, ∃ π : AutomorphicRepresentation.Rep F n, π.Cuspidal ∧ π.HasCentralExponent₃ x) ∧
  ∀ (L : Lin) [World L] (Θ : Integers.Theta L) (Z : Flow) (N : Integers.Cover Θ Z) (F : Type) [Field F] [NumberField F] (Λ : Labels N F),
    (∀ [Integers.Large L], Equipped L → IsAbsolute N → ∀ n, CuspForms Λ n) ∧
    ∀ (D : Datum) (f : D.Z ≃ₜ* Z), D.IsLanglands → GeneralLinearForms.Langlands.Compact D → GeneralLinearForms.Langlands.Cover.Everywhere N D f → ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) y i,
      CoverRepresentations.CoverEveryPlace.Composite D f σ Λ y i → Composite D f σ Λ y
```


## Results.ramanujan_selberg

**L37630–37632**  `Results.ramanujan_selberg`

```lean
theorem ramanujan_selberg : (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Model.Ramanujan rec F) ∧
    (∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (pos : 0 < n), MainClauses.ArithmeticGeometry.Eigen.OverField k n pos) ∧
    (∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Infinity.Result F) ∧ GeneralLinearForms.Main.Laplace ∧ SectionsAndComplements.Close.SpecialLinearHaarMeasure.Result ∧ MainClauses.ArithmeticGeometry.Congruence.SelbergBoundClassicalForms := sorry
```


**L1002–1002**  `CharactersWithLocalConditions.Qb`

```lean
abbrev Qb : Type := AlgebraicClosure ℚ
```


**L1008–1008**  `CharactersWithLocalConditions.Fld`

```lean
abbrev Fld : Type := IntermediateField ℚ Qb
```


**L4274–4275**  `GeneralLinearForms.Main.Laplace`

```lean
def Laplace : Prop := ∀ (n N : ℕ) (φ : GL (Fin n) ℝ → ℂ), (∀ l, ClassicalForms.MaassFn N l φ → ∀ z ∈ l, z.re = 0) ∧
  ∀ c, ClassicalForms.LapFn N c φ → ∃ x : ℝ, c = x ∧ ((n : ℝ) ^ 3 - n) / 24 ≤ x
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L22882–22889**  `MainClauses.ArithmeticGeometry.Eigen.OverField`

```lean
structure OverField : Prop where
  forms : Forms k n pos
  tempered (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (u) : Tempered pos σ u
  spectrum : Spectrum k n
  hecke : Hecke k n
  selberg : GeneralLinearForms.Main.SelbergConj k
  senses : Local k n
  artin : Artin k n
```


**L23632–23632**  `MainClauses.ArithmeticGeometry.Model.Ramanujan`

```lean
def Ramanujan : Prop := ∀ n (π : Rep F n), π.Cuspidal → π.Unitary → π.Tempered ∧ (∀ φ, π.Rec rec φ → φ.Tempered) ∧ ∀ v a, π.HasSatakeParameters v a → ∀ z ∈ a, ‖z‖ = 1
```


**L31131–31132**  `MainClauses.ArithmeticGeometry.Congruence.SelbergBoundClassicalForms`

```lean
def SelbergBoundClassicalForms : Prop := (∀ (F : Type) [Field F] [NumberField F], (∀ n > 0, Selberg F n) ∧ Hyperbolic F ∧ Hecke F ∧
  ∀ k, ∃ (𝔫 : Ideal (𝓞 F)), ∃ χ μ f b, IsEigenform 𝔫 χ k μ f b) ∧ ∀ N > 0, Rational N
```


**L31430–31436**  `MainClauses.ArithmeticGeometry.Infinity.Result`

```lean
def Result : Prop := ∀ (n : ℕ) (τ : F →+* ℂ), 0 < n → (∃ π : Rep F n, π.Cuspidal ∧ π.Unitary) ∧
  (ComplexEmbedding.IsReal τ → Local (n := n) (τ := τ) ArchimedeanLanglandsParameter.IsRealParameterOf ∧ Nonempty ((InfinitePlace.mk τ).Completion ≃+* ℝ) ∧
    ∀ (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (π : Rep F n), π.Cuspidal → π.Unitary → ∃ σ, Component (τ := τ) ArchimedeanLanglandsParameter.IsRealParameterOf π (infinitePlaceEmbedding _ e) σ) ∧
  (¬ ComplexEmbedding.IsReal τ → Local (n := n) (τ := τ) ArchimedeanLanglandsParameter.IsComplexParameterOf ∧
    (∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ ∀ y : F, e (algebraMap F _ y) = τ y) ∧
    ∀ (e : (InfinitePlace.mk τ).Completion ≃+* ℂ) (π : Rep F n), Continuous e → (∀ y : F, e (algebraMap F _ y) = τ y) → π.Cuspidal → π.Unitary →
      ∃ σ, Component (τ := τ) ArchimedeanLanglandsParameter.IsComplexParameterOf π (infinitePlaceEmbedding _ e) σ)
```


**L32048–32049**  `SectionsAndComplements.Close.SpecialLinearHaarMeasure.Result`

```lean
def Result : Prop := ∀ n : ℕ,
  (∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), Has n (v.adicCompletion F)) ∧ Has n ℝ ∧ Has n ℂ
```


## Results.riemann_hypothesis_standard_and_pairs

**L37634–37637**  `Results.riemann_hypothesis_standard_and_pairs`

```lean
theorem riemann_hypothesis_standard_and_pairs : (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Model.GrandRiemann ε rec F ∧
      SectionsAndComplements.Close.NonUnitaryPairs.GrandRiemann ε rec F ∧ SectionsAndComplements.Close.NonUnitaryPairs.Exist rec F ∧ SectionsAndComplements.Close.NonUnitaryPairs.AutomorphicFormDictionary ε rec F) ∧
    (MainClauses.ArithmeticGeometry.GrandRiemannIsobaric ∧ MainClauses.ArithmeticGeometry.GrandRiemannCuspidal ∧ MainClauses.ArithmeticGeometry.GrandRiemannPairs) ∧
    ((MainClauses.ArithmeticGeometry.Growth.Exponents ∧ MainClauses.ArithmeticGeometry.Growth.AllSums ∧ MainClauses.ArithmeticGeometry.Growth.AllPairs) ∧ MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.Orders ∧ SectionsAndComplements.Close.Gu.Products) ∧ MainClauses.ArithmeticGeometry.RankinSelbergFactors ∧ _root_.RiemannHypothesis := sorry
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L21884–21887**  `MainClauses.ArithmeticGeometry.RankinSelbergFactors`

```lean
def RankinSelbergFactors : Prop := ∀ (k : Fld) [NumberField k] (π π' : CF k) (v : AutomorphicTensorProduct.Pl k), GoodPsi (ptV k v) (AutomorphicTensorProduct.ψv v) ∧ ∀ ψ, GoodPsi (ptV k v) ψ →
  (∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) (π'.f.loc v) ψ P Pd ε) ∧ ∀ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) (π'.f.loc v) ψ P Pd ε → ∀ s : ℂ,
    P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (tensorParameterFinite {π} {π'} v) s ∧ Pd.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (tensorParameterFinite {π} {π'} v)) s ∧
    ε s = epsPsi (ptV k v) ψ (tensorParameterFinite {π} {π'} v) s
```


**L22064–22065**  `MainClauses.ArithmeticGeometry.GrandRiemannIsobaric`

```lean
def GrandRiemannIsobaric : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k), AutomorphicTensorProduct.Unit A →
  Riemann A 0 (poles A) ∧ AutomorphicTensorProduct.Unit (dualI A) ∧ poles (dualI A) = (poles A).map Neg.neg ∧ ∀ x : ℝ, Riemann (A.map (normTwist x)) x (poles A)
```


**L22067–22067**  `MainClauses.ArithmeticGeometry.GrandRiemannCuspidal`

```lean
def GrandRiemannCuspidal : Prop := ∀ (k : Fld) [NumberField k] (π : CF k), ∃ (x : ℝ) (π₀ : CF k), π₀.f.Unitary ∧ π = normTwist x π₀ ∧ Riemann {π} x (poles {π₀})
```


**L22069–22073**  `MainClauses.ArithmeticGeometry.GrandRiemannPairs`

```lean
def GrandRiemannPairs : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → ∃ Y : Isob k, AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = AutomorphicTensorProduct.rank A * AutomorphicTensorProduct.rank B ∧
  (∀ v, finiteParameter (ptV k v) Y = tensorParameterFinite A B v ∧ finiteParameter (ptV k v) (dualI Y) = tensorParameterFinite (dualI A) (dualI B) v) ∧
  (∀ w, realParameter Y w = tensorParameterReal A B w ∧ realParameter (dualI Y) w = tensorParameterReal (dualI A) (dualI B) w) ∧
  (∀ w, complexParameter Y w = tensorParameterComplex A B w ∧ complexParameter (dualI Y) w = tensorParameterComplex (dualI A) (dualI B) w) ∧
  (∀ t, (poles Y).count t = (A ×ˢ B).countP fun p => RankinSelbergTheory.Du p.1.f p.2.f t) ∧ Riemann Y 0 (poles Y)
```


**L23636–23639**  `MainClauses.ArithmeticGeometry.Model.GrandRiemann`

```lean
def GrandRiemann : Prop := ∀ n r (m : Fin r → ℕ) (π : ∀ i, Rep F (m i)) (ψ : Fam F n), 0 < r → ψ.IsIsobaricSum rec π 0 →
  (∃ T, Riemann ε ψ T ∧ ∀ t, T.count t = {i | CompletedLFunctionResults.IsAbs (π i) t}.ncard) ∧
  ∀ n' r' (m' : Fin r' → ℕ) (π' : ∀ i, Rep F (m' i)) (ψ' : Fam F n') χ, 0 < r' → ψ'.IsIsobaricSum rec π' 0 → ψ.IsTensorFamily ψ' χ →
    Isobaric rec χ {0} ∧ ∃ T, Riemann ε χ T ∧ ∀ t, T.count t = {p : Fin r × Fin r' | CompletedLFunctionResults.Contra (π p.1) (π' p.2) t}.ncard
```


**L24063–24065**  `MainClauses.ArithmeticGeometry.Growth.Exponents`

```lean
def Exponents : Prop := ∀ (k : Fld) [NumberField k], (∀ π : CF k, ∃ x, exponents {π} = {x}) ∧ ∀ A : Isob k, (exponents A).Finite ∧
  (∀ v, exponents A = {x | ∃ a ∈ finiteParameter (ptV k v) A, a.2 = x}) ∧ (AutomorphicTensorProduct.Unit A ↔ exponents A ⊆ {0}) ∧ exponents (dualI A) = -exponents A ∧
  (∀ z, (allPoles A).count z = A.count (normPower k (-z))) ∧ allPoles (dualI A) = (allPoles A).map Neg.neg
```


**L24067–24069**  `MainClauses.ArithmeticGeometry.Growth.AllSums`

```lean
def AllSums : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k),
  (∃ Ξ f Ξ' f', IsContinuation A Ξ f ∧ IsContinuation (dualI A) Ξ' f' ∧ ∀ s, Ξ s = epsilon A s * Ξ' (1 - s)) ∧ (∀ᶠ v in cofinite, localEpsilonFactor A v = 1) ∧
  (∀ s, epsilon A s = (A.map fun π => epsilon {π} s).prod) ∧ ∃ (C : ℝ) (η : ℂ), IsConductor A C ∧ η ≠ 0 ∧ ∀ s, epsilon A s = η * (C : ℂ) ^ (1 / 2 - s)
```


**L24071–24073**  `MainClauses.ArithmeticGeometry.Growth.AllPairs`

```lean
def AllPairs : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), ∃ Y : Isob k, IsProduct A B Y ∧ IsProduct (dualI A) (dualI B) (dualI Y) ∧
  (∀ Y', (∀ᶠ v in cofinite, finiteParameter (ptV k v) Y' = tensorParameterFinite A B v) → Y' = Y) ∧ AutomorphicTensorProduct.rank Y = AutomorphicTensorProduct.rank A * AutomorphicTensorProduct.rank B ∧ exponents Y = exponents A + exponents B ∧
  ∀ z, (allPoles Y).count z = (A ×ˢ B).countP fun p => normTwist z p.2 = contragredient p.1
```


**L32941–32946**  `SectionsAndComplements.Close.NonUnitaryPairs.GrandRiemann`

```lean
def GrandRiemann : Prop := ∀ n r (m : Fin r → ℕ) (π : ∀ i, Rep F (m i)) (ψ : Fam F n) x (φ : ∀ i, Fam F (m i)), ψ.IsIsobaricSum rec π x → (∀ i, (π i).Rec rec (φ i)) →
  (∀ u, Isobaric rec ψ u ↔ Set.range x ⊆ u) ∧ (∃ P, Mixed ε ψ φ x P ∧ ∀ i z, (P i).count z = if IsAbs (π i) z then 1 else 0) ∧
  ∀ n' r' (m' : Fin r' → ℕ) (π' : ∀ j, Rep F (m' j)) (ψ' : Fam F n') x' (φ' : ∀ j, Fam F (m' j)) χ (τ : ∀ p : Fin r × Fin r', Fam F (m p.1 * m' p.2)),
    ψ'.IsIsobaricSum rec π' x' → (∀ j, (π' j).Rec rec (φ' j)) → ψ.IsTensorFamily ψ' χ → (∀ p, (φ p.1).IsTensorFamily (φ' p.2) (τ p)) →
    (∀ u, Isobaric rec χ u ↔ Set.range x + Set.range x' ⊆ u) ∧ (∀ p, Isobaric rec (τ p) {x p.1 + x' p.2}) ∧
      ∃ P, Mixed ε χ τ (fun p => x p.1 + x' p.2) P ∧ ∀ p z, (P p).count z = if Contra (π p.1) (π' p.2) z then 1 else 0
```


**L32948–32953**  `SectionsAndComplements.Close.NonUnitaryPairs.Exist`

```lean
structure Exist : Prop where
  exponent (n) (π : Rep F n) : π.Cuspidal → ∃! x, π.HasCentralExponent₃ x
  sums (r) (m : Fin r → ℕ) (π : ∀ i, Rep F (m i)) : (∀ i, (π i).Cuspidal) →
    ∃ (ψ : Fam F (∑ i, m i)) (x : _) (φ : ∀ i, Fam F (m i)), ψ.IsIsobaricSum rec π x ∧ ∀ i, (π i).Rec rec (φ i)
  abs (z : ℂ) : ∃ π : Rep F 1, π.Cuspidal ∧ π.HasCentralExponent₃ (-z.re) ∧ IsAbs π z
  contra (n) (π : Rep F n) (x) (z : ℂ) : π.Cuspidal → π.HasCentralExponent₃ x → ∃ π' : Rep F n, π'.Cuspidal ∧ π'.HasCentralExponent₃ (-x - z.re) ∧ Contra π π' z
```


**L32955–32957**  `SectionsAndComplements.Close.NonUnitaryPairs.AutomorphicFormDictionary`

```lean
def AutomorphicFormDictionary : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F) n (ψ : Fam F n) A, Has σ ψ A →
  (∀ X, globalEpsilon ε X ψ = epsilon A) ∧ IsConductor A (globalConductorNorm ψ) ∧ (∀ u, Isobaric rec ψ u ↔ Growth.exponents A ⊆ u) ∧
    Riemann ε ψ (Growth.exponents A) (Growth.allPoles A) ‖epsilon A (1 / 2)‖
```


**L33538–33538**  `SectionsAndComplements.Close.Gu.Products`

```lean
def Products : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Sums rec F ∧ ∃ ord, IsOrder (F := F) rec ord
```


**L33594–33596**  `MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.Orders`

```lean
def Orders : Prop := ∀ (k : Fld) [NumberField k], (∃! ord : Isob k → ℂ → ℤ, IsOrder ord) ∧ ∀ (A : Isob k) Ξ f, IsContinuation A Ξ f →
  IsComplete A (fun s => Ξ s / ((allPoles A).map fun z => (s - z) * (s - 1 - z)).prod) ∧ (A ≠ 0 → ¬OrderLtOne Ξ) ∧ (∀ Ξ' f', IsContinuation A Ξ' f' → Ξ' = Ξ ∧ f' = f) ∧
  ∀ B Ξ' f', IsContinuation B Ξ' f' → IsContinuation (A + B) (Ξ * Ξ') (f * f')
```


## Results.base_change_induction_strong_artin

**L37639–37641**  `Results.base_change_induction_strong_artin`

```lean
theorem base_change_induction_strong_artin : (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Model.Transfers rec F ∧ MainClauses.ArithmeticGeometry.Model.StrongArtin ε rec F) ∧ MainClauses.ArithmeticGeometry.Transfers ∧
    MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.Extension ∧ MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.CyclicDescent ∧ MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.Clifford ∧ (MainClauses.ArithmeticGeometry.Twist.Descent ∧ SectionsAndComplements.Close.Gu.Descents) ∧
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.DescentOverNumberFields.Descents rec F := sorry
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L23021–23022**  `MainClauses.ArithmeticGeometry.Transfers`

```lean
def MainClauses.ArithmeticGeometry.Transfers : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ Embeddings ∧ BaseChange ∧ Induction ∧ InductivityOfLAndEpsilon ∧ Reciprocity ∧ CuspidalityCriterion ∧ Mackey ∧ Galois ∧ Cyclic ∧ Descent ∧ Existence ∧
  LocalLanglandsTheory.LanglandsGroup ∧ ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → TransferOnLanglandsGroup D ∧ GlobalParameters D
```


**L23641–23643**  `MainClauses.ArithmeticGeometry.Model.Transfers`

```lean
def Transfers : Prop := ∀ (K : Type) [Field K] [NumberField K] [Algebra F K] (n : ℕ) (u : Set ℝ),
  (∀ φ : Fam F n, Isobaric rec φ u → (∃ ψ : Fam K n, φ.Res ψ) ∧ ∀ ψ : Fam K n, φ.Res ψ → Isobaric rec ψ u) ∧
  ∀ ψ : Fam K n, Isobaric rec ψ u → (∃ φ : Fam F (n * Module.finrank F K), ψ.Ind φ) ∧ ∀ φ : Fam F (n * Module.finrank F K), ψ.Ind φ → Isobaric rec φ u
```


**L23645–23649**  `MainClauses.ArithmeticGeometry.Model.StrongArtin`

```lean
def StrongArtin : Prop := ∀ n : ℕ,
  (∀ r : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ, Continuous r → (∃ ψ : Fam F n, ψ.Gal r) ∧ ∀ ψ : Fam F n, ψ.Gal r → Isobaric rec ψ {0} ∧ (ψ.Cuspidal rec ↔ IsIrreducible r) ∧
    (∀ r' : Gal(AlgebraicClosure F/F) →* GL (Fin n) ℂ, Continuous r' → (ψ.Gal r' ↔ ∃ a, ∀ g, r g * a = a * r' g)) ∧
    (0 < n → Riemann ε ψ (Multiset.replicate (Module.finrank ℂ (Artin.invariants ((Units.coeHom _).comp r))) 0))) ∧
  ∀ ψ : Fam F n, Isobaric rec ψ {0} → ((∃ r, ψ.Gal r ∧ Continuous r) ↔ ∀ τ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ), x.1.val = z → ψ.inf τ x = 1)
```


**L25276–25280**  `MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.Extension`

```lean
def Extension : Prop := ForAll fun k K _ _ h => ∀ B : Isob K, (∀ A, IsBaseChange h A B → (AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit A) ∧ (IsLAlgebraic B → IsLAlgebraic A)) ∧
  (∀ D : Datum, D.IsLanglands → ∀ n (r : D.Z → LocalLanglandsTheory.Mat n), AutomorphicTensorProduct.Unit B → D.IsRep (inc K) r → Compatible B D r →
    ((∃ A, IsBaseChange h A B) ↔ ∃ ρ, D.IsRep (inc k) ρ ∧ ∀ g, D.H (inc K) g → ρ g = r g)) ∧
  ∀ (j : Qb ≃ₐ[K] AlgebraicClosure K) (ℓ n : ℕ) [Fact ℓ.Prime] σ (τ : FunctorialOperations.Rep K ℓ n) res, IsRestriction h res → FunctorialOperations.Corresponds j σ τ B →
    ((∃ A, IsBaseChange h A B) ↔ ∃ ρ : FunctorialOperations.Rep k ℓ n, ρ.comp res = τ) ∧ ∀ ρ : FunctorialOperations.Rep k ℓ n, ρ.comp res = τ → IsGeometric ρ ∧ IsSemisimple ρ
```


**L25282–25283**  `MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.CyclicDescent`

```lean
def CyclicDescent : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] d s σ η (C : CycExt k K d s σ η),
  (∀ B : Isob K, (∃ A, IsBaseChange C.le A B) ↔ cjI σ B = B) ∧ ∀ A : Isob k, (∃ B, IsInduction C.le B A) ↔ twI η A = A
```


**L25285–25290**  `MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.Clifford`

```lean
def Clifford : Prop := ForAll fun k K _ _ h => GalOver k K → ∀ π : CF K, let O := (aut h).image fun σ => cf (π.f.cj σ.toRingEquiv) π.2
  (∃ (τ : CF k) (B : _), IsBaseChange h {τ} B ∧ π ∈ B) ∧
  (∀ (τ : CF k) B A, IsBaseChange h {τ} B → IsInduction h {π} A → B.count π = A.count τ ∧ (π ∈ B → B = B.count π • O.val ∧ B.count π ^ 2 * O.card ≤ k.relfinrank K)) ∧
  ∀ τ : CF k, IsBaseChange h {τ} {π} → (∀ ξ : CF k, IsBaseChange h {ξ} (ξ.rk • {normPower K 0}) → ∃ τ' : CF k, FunctorialOperations.IsProduct {τ} {ξ} {τ'}) ∧ ∀ (τ' : CF k) B, IsBaseChange h {τ'} B →
    (π ∈ B ↔ ∃! ξ : CF k, IsBaseChange h {ξ} (ξ.rk • {normPower K 0}) ∧ FunctorialOperations.IsProduct {τ} {ξ} {τ'}) ∧
    (B = {π} ↔ ∃ χ : Hecke k, IsBaseChange h (isobaricOfHecke χ) {normPower K 0} ∧ {τ'} = twI χ {τ})
```


**L25325–25326**  `MainClauses.ArithmeticGeometry.Twist.Descent`

```lean
def Descent : Prop := ForAll fun k K _ _ h => GalOver k K → ∀ π : CF K, (∀ σ ∈ aut h, π.f.cj σ.toRingEquiv = π.f) →
  ∃ (χ : Hecke K) (τ : CF k), IsOfFinOrder χ.χ ∧ (∀ σ ∈ aut h, χ.cusp.cj σ.toRingEquiv = χ.cusp) ∧ τ.rk = π.rk ∧ (π.f.Unitary → τ.f.Unitary) ∧ IsBaseChange h {τ} (twI χ {π})
```


**L31241–31241**  `MainClauses.ArithmeticGeometry.DescentOverNumberFields.Descents`

```lean
def Descents (rec : LocalCorrespondence.Rec) (F : Type) [Field F] [NumberField F] : Prop := Sums rec F ∧ ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], Descent rec F K
```


**L33536–33536**  `SectionsAndComplements.Close.Gu.Descents`

```lean
def Descents : Prop := Extension ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K], IsGalois F K → Descent rec F K
```


## Results.purity_and_riemann_hypothesis

**L37643–37645**  `Results.purity_and_riemann_hypothesis`

```lean
theorem purity_and_riemann_hypothesis : MainClauses.IntegralRep.Main ∧ FontaineMazurTheory.HasseWeilWithTrueFactors ∧
    (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Field.PureRepresentations ε rec F) ∧ (MainClauses.ArithmeticGeometry.FunctionalEquation ∧ MainClauses.ArithmeticGeometry.Purity.Result) ∧
    ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], MainClauses.ArithmeticGeometry.Dict.AdicRepresentations k := sorry
```


**L1002–1002**  `CharactersWithLocalConditions.Qb`

```lean
abbrev Qb : Type := AlgebraicClosure ℚ
```


**L1008–1008**  `CharactersWithLocalConditions.Fld`

```lean
abbrev Fld : Type := IntermediateField ℚ Qb
```


**L7688–7723**  `FontaineMazurTheory.HasseWeilWithTrueFactors`

```lean
def HasseWeilWithTrueFactors : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (ι : PadicAlgCl ℓ →+* ℂ) (w r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    Continuous ρ →
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ = 1) ∧
      ∀ σ : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = (P 𝔭).map j) →
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) →
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) →
    ∃ (Q : HeightOneSpectrum (𝓞 F) → (PadicAlgCl ℓ)[X]) (β : Multiset ℂ) (μ : Multiset ℕ) (N m : ℕ) (ε : ℂ) (ξ : ℂ → ℂ),
      (∀ (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) (σ : Gal(AlgebraicClosure F/F)),
        𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        HasCharpolyOn (ρ σ⁻¹).val (fixedVectors ρ (𝔓.inertia Gal(AlgebraicClosure F/F))) (Q 𝔭)) ∧
      (β.card ≤ r * Module.finrank ℚ F ∧ ∀ α ∈ β, ‖α‖ ≤ 1) ∧
      (μ.card = r * Module.finrank ℚ F ∧ ∀ k ∈ μ, k ≤ w + 2 ∧ k % 2 = w % 2) ∧ 0 < N ∧ ‖ε‖ = 1 ∧
      Differentiable ℂ ξ ∧
      (∀ s : ℂ, 1 < s.re → ∃ L : ℂ, HasProd
        (fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 F) // (ℓ : 𝓞 F) ∉ 𝔭.asIdeal} => (((Q 𝔭.1).map ι).roots.map fun α =>
          (1 - α * (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (-((w : ℂ) / 2) - s))⁻¹).prod) L ∧
        ξ s = (s * (s - 1)) ^ m * (N : ℂ) ^ (s / 2) * (μ.map fun k : ℕ => Complex.Gammaℝ (s + (k : ℂ) / 2)).prod *
          (β.map fun α => (1 - α * (ℓ : ℂ) ^ (-s))⁻¹).prod * L) ∧
      (∀ s : ℂ, ξ s = ε * conj (ξ (1 - conj s))) ∧
      (∀ s : ℂ, ξ s = 0 → s.re = 1 / 2) ∧
      (Odd w → m = 0) ∧
      ∀ (k n : ℕ) (W : ℕ → Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ)),
        w = 2 * k → W 0 = ⊥ → W n = ⊤ →
        (∀ i < n, Minimal (fun U => W i < U ∧ ∀ σ, ∀ v ∈ U, (ρ σ).val *ᵥ v ∈ U) (W (i + 1))) →
        m = Set.ncard {i | i < n ∧ ∀ σ, ∀ v ∈ W (i + 1), (ρ σ).val *ᵥ v -
          algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
            (cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv) ^ (-(k : ℤ)) • v ∈ W i}
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L18678–18678**  `MainClauses.IntegralRep.Main`

```lean
def Main : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], Theorems K ℓ
```


**L22436–22439**  `MainClauses.ArithmeticGeometry.FunctionalEquation`

```lean
def FunctionalEquation : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ LocalConstantsAreDeligne ∧
  (∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (π : AutomorphicTensorProduct.CF F),
    (∀ v, π.f.IsLoc v (π.f.loc v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.f.1 (π.f.parR v)) ∧ ∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.f.1 (π.f.parC v)) ∧ NormPowers ∧
  PureFunctionalEquation ∧ SemisimpleFunctionalEquation
```


**L22607–22609**  `MainClauses.ArithmeticGeometry.Dict.AdicRepresentations`

```lean
def AdicRepresentations : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (r : GaloisRep k (PadicAlgCl ℓ) d), (Semisimple fun g => (r g).val) →
  (Arithmetic r ↔ IsGeometric r.toMonoidHom) ∧ ∀ (j : PadicAlgCl ℓ ≃+* ℂ) (P : Shifted k) (A : Isob k), SameSatakeAsShifted P A → IsLAlgebraic₂ P →
    (GeneralLinearForms.MainStatements₂.Matches j r P ↔ Matches j (dual r.toMonoidHom) A)
```


**L24284–24285**  `MainClauses.ArithmeticGeometry.Field.PureRepresentations`

```lean
def PureRepresentations : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ),
  Geometric ρ → IsPure ι ρ w → (∃ ψ D m, IsLFunction ε rec w ψ D m ∧ IsGaloisSide rec w ψ D m ι ρ) ∧ Geometric (dual ρ) ∧ IsPure ι (dual ρ) (-w)
```


**L31748–31749**  `MainClauses.ArithmeticGeometry.Purity.Result`

```lean
def Result : Prop := (∀ (F : Type) [Field F] [NumberField F], Criterion F ∧ Unramified F) ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], PureSystems ε rec F ∧ Systems ε rec F ∧ Pieces ε rec F
```


## Results.eigenvalue_one_quarter_implies_artin

**L37647–37648**  `Results.eigenvalue_one_quarter_implies_artin`

```lean
theorem eigenvalue_one_quarter_implies_artin : Quarter.EigenvaluesAreAlgebraic ∧ MainClauses.ArithmeticGeometry.MaassFormsAdelic.Result ∧ MainClauses.ArithmeticGeometry.Newform.LocalGlobal ∧ FiniteCoverTheory.Statement.ArtinAtEveryPrime ∧
    SectionsAndComplements.Close.Two.RankTwoAndConverse ∧ SectionsAndComplements.Close.Two.Existence ∧ MainClauses.ArithmeticGeometry.Congruence.EigenvalueOneQuarterClassicalForms ∧ MainClauses.ArithmeticGeometry.Congruence.Conductor := sorry
```


**L18033–18035**  `FiniteCoverTheory.Statement.ArtinAtEveryPrime`

```lean
def ArtinAtEveryPrime : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : Eigenform F), IsAlgebraic f 0 →
  ∃ r : GaloisGroup F →ₜ* GL (Fin 2) ℂ, (Set.range r).Finite ∧ IsIrreducible r ∧
    ∀ v : HeightOneSpectrum (𝓞 F), ¬v.asIdeal ∣ f.level → HasPolynomial r v (polynomial (satake f) 0 v)
```


**L24360–24363**  `MainClauses.ArithmeticGeometry.Newform.LocalGlobal`

```lean
def LocalGlobal : Prop := (∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* ℚ)) ∧
  (∀ (κ N) (χ : DirichletCharacter ℂ N) (f a), IsNew κ χ f a → ∃ (x : ℂ), ∃ b e η, Normal κ χ (x • f) b e η) ∧ ∀ (k : Fld) [NumberField k], Nonempty (k ≃+* ℚ) →
  ∀ (κ N) (χ : DirichletCharacter ℂ N) (f b e η), Normal κ χ f b e η →
    ∃ π : CF k, (∀ A : Isob k, HasEigenvalues χ b A ↔ A = {π}) ∧ IsLocalGlobal κ χ b e η π
```


**L24896–24898**  `Quarter.EigenvaluesAreAlgebraic`

```lean
def EigenvaluesAreAlgebraic : Prop :=
  ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ), 0 < N → IsMaassForm N χ f →
    f ≠ 0 → (∀ n, 0 < n → maassHecke χ n f = a n • f) → ∀ n, 0 < n → IsAlgebraic ℚ (a n)
```


**L25007–25015**  `MainClauses.ArithmeticGeometry.MaassFormsAdelic.Result`

```lean
structure Result : Prop where
  correspondence : AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec'
  forms : ∀ N > 0, ∀ χ : DirichletCharacter ℂ N, DefinitionsAgree χ ∧ Eigenvalues χ
  systems : Systems
  coefficients (t N) (χ : DirichletCharacter ℂ N) (f b e η) : Normal (.maass t) χ f b e η → Coefficients χ t f b e
  oldforms (κ N) (χ : DirichletCharacter ℂ N) (f a) : IsEigenform κ χ f a → ∃ M, ∃ ψ : DirichletCharacter ℂ M, ∃ g b e η, IsSource χ κ f a ψ g b e η
  converse : Converse
  nonempty : (∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b e η, Normal (.maass 0) χ f b e η) ∧
    (∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k), Nonempty (k ≃+* ℚ)) ∧ ∃ σ, IsConjugation σ
```


**L30765–30765**  `SectionsAndComplements.Close.Two.RankTwoAndConverse`

```lean
def RankTwoAndConverse : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], MainClauses.ArithmeticGeometry.Eigen.RankTwo k ∧ Converse k
```


**L30767–30767**  `SectionsAndComplements.Close.Two.Existence`

```lean
def Existence : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], ∃ f : Eigenform k, IsAlgebraic f 0
```


**L31134–31134**  `MainClauses.ArithmeticGeometry.Congruence.EigenvalueOneQuarterClassicalForms`

```lean
def EigenvalueOneQuarterClassicalForms : Prop := (∀ (F : Type) [Field F] [NumberField F], Quarter F ∧ Tie F ∧ Hyperbolic F ∧ Hecke F) ∧ ∀ N > 0, Rational N
```


**L31462–31467**  `MainClauses.ArithmeticGeometry.Congruence.Conductor`

```lean
def Conductor : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : GaloisRep F ℂ 2), FiniteCoverTheory.Statement.IsIrreducible r → ∃ a β, HasFactors r a β ∧ ∀ k,
  (∀ 𝔫 χ f b, IsEigenform 𝔫 χ k quarter f b → IsArtinOf 𝔫 χ k f b r →
    ∀ v, a v ≤ multiplicity v.asIdeal 𝔫 ∧ (a v = multiplicity v.asIdeal 𝔫 → hecke χ f v = (β v).sum • f)) ∧
  ((∀ w c, IsConjugation w c → (r c).val.det = (-1) ^ k w) →
    ∃ 𝔫 χ f b, IsEigenform 𝔫 χ k quarter f b ∧ IsArtinOf 𝔫 χ k f b r ∧ (∀ v, a v = multiplicity v.asIdeal 𝔫) ∧
      ∀ χ' f' b', IsEigenform 𝔫 χ' k quarter f' b' → IsArtinOf 𝔫 χ' k f' b' r → ∃ c : ℂ, f' = c • f)
```


## Results.cusp_forms_equiv_irreducible_representations

**L37650–37656**  `Results.cusp_forms_equiv_irreducible_representations`

```lean
theorem cusp_forms_equiv_irreducible_representations : (MainClauses.ArithmeticGeometry.WeilDeligneParameters ∧ MainClauses.ArithmeticGeometry.AllSums.Groups ∧ MainClauses.ArithmeticGeometry.AllSums.BorelJacquetCompatibility) ∧ MainClauses.ArithmeticGeometry.LanglandsGroupDefinitionsAgree ∧ (GeneralLinearForms.MainStatements₂.Weil2.Free ∧ SectionsAndComplements.Close.Gr.Uniqueness) ∧
    (open GeneralLinearForms.MainStatements₂ LanglandsGroupUniqueness in ∀ (L L' : Langlands) (s : Shape.Splitting L) (s' : Shape.Splitting L'), IsModel ℚ L → IsModel ℚ L' →
      Same (IsFrobeniusOverRat s) (IsFrobeniusOverRat s') (gal s) (gal s') ∧ Isogenous (IsFrobeniusOverRat s) (IsFrobeniusOverRat s') (gal s) (gal s')) ∧ ∀ (K : Type) [Field K] [NumberField K],
    (∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L → ∀ α : GeneralLinearForms.SatakeSystemBackground.Sys K, LanglandsGroupTheory.Represents Θ α ↔ GeneralLinearForms.LanglandsGroupStatements.IsWeaklyAutomorphic α) ∧
    ModelCorollaries.Statement.Claims K ∧ ModelCorollaries.Statement.NotEmpty K ∧ GeneralLinearForms.MainStatements₂.Foundations K ∧ GeneralLinearForms.MainStatements₂.Lifts K ∧
    (∀ (E : Type) [Field E] [NumberField E] [Algebra K E], GeneralLinearForms.MainStatements₂.Extension K E) ∧ (∀ r : GeneralLinearForms.MainStatements₂.Artin K, ∃! P, r.Gives P) ∧
    GeneralLinearForms.MainStatements₂.Group.OnGood GeneralLinearForms.MainStatements₂.Every K ∧ GeneralLinearForms.MainStatements₂.Weil2.OnGood GeneralLinearForms.MainStatements₂.Every K := sorry
```


**L3939–3939**  `RamanujanSelberg.Pl`

```lean
abbrev Pl := HeightOneSpectrum (𝓞 F)
```


**L7868–7868**  `GeneralLinearForms.SatakeSystemBackground.Sys`

```lean
abbrev Sys (k : Type) [Field k] [NumberField k] : Type := Pl k → Multiset ℂ
```


**L10215–10222**  `GaussianFoundations.Lin`

```lean
structure Lin where
  M : Type
  [group : AddCommGroup M]
  IsSub : ∀ {ι : Type}, AddSubgroup (ι → M) → Prop
  top {ι : Type} [Finite ι] : IsSub (⊤ : AddSubgroup (ι → M))
  inf {ι : Type} [Finite ι] {X Y : AddSubgroup (ι → M)} : IsSub X → IsSub Y → IsSub (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (ι → M)} : IsSub X → IsSub (X.map f.app)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (κ → M)} : IsSub X → IsSub (X.comap f.app)
```


**L10655–10663**  `GaussianFoundations.World`

```lean
class World (L : Lin) extends Tensor L, Complete L, Degrees L, Invariant L where
  exists_packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl Φ ∧ ht Φ = 0
  deg_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} :
    On S X → On Sᶜ Y → Bdl X → Bdl Y → deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y
  slopes_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} :
    On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → Bdl X' → Bdl X → Bdl Y' → Bdl Y → X' ≤ X → Y' ≤ Y →
      let F (p : ι × κ) := D p.1 + E p.2
      deg F (X'.tens Y ⊔ X.tens Y') = deg F (X'.tens Y) + deg F (X.tens Y') - deg F (X'.tens Y') ∧
        ∀ a b, SlopesLe D X' X a → SlopesLe E Y' Y b → SlopesLe F (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b)
```


**L11768–11775**  `GaussianFoundations.Integers.Theta`

```lean
structure Theta (L : Lin) [World L] where
  primes : PrimeDivisors L Nat.Primes
  A : ℝ → L.Sub Unit
  uniformContinuous : UniformContinuous A
  ht_le : ∃ C, ∀ t, Bdl (A t) ∧ ht (A t) ≤ C * Real.exp t
  congruent : ∃ C, ∀ h > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ t, ∀ j ≥ (1 : ℕ),
    distAt ((h * Real.exp t * Real.log p) • primes.div p) (A (t + j * Real.log p)) (A t) ≤ C * h
  exists_ne : ∃ s t, A s ≠ A t
```


**L11873–11878**  `GaussianFoundations.Integers.Large`

```lean
class Integers.Large (L : Lin) [World L] : Prop where
  swaps : (Neutral : Class L).HasSwaps
  copy {L' : Lin} [World L'] (φ : Ext L L') : φ.KeepsSlopes → (Neutral : Class L').HasSwaps →
    ∀ {σ : ℕ → Type} [∀ n, Finite (σ n)] (X : ∀ n, L.Sub (σ n)) (V : ℕ → L.Div) (Y : ∀ n, L'.Sub (σ n)),
      ∃ (P : Lin) (_ : World P) (i : Ext P L') (j : Ext P L), (Neutral : Class P).HasSwaps ∧ i.KeepsSlopes ∧ j.KeepsSlopes ∧
        ∀ n, (∃ Z, i Z = Y n) ∧ (∃ Z, i Z = φ (X n) ∧ j Z = X n) ∧ ∃ U, i.div U = φ.div (V n) ∧ j.div U = V n
```


**L14109–14109**  `LanglandsGroupTheory.Represents`

```lean
def Represents (Θ : Integers.Theta L) (α : Place E → Multiset ℂ) : Prop := ∃ (Z : Flow) (N : Cover Θ Z) (Λ : Labels N E), Λ.Represents α
```


**L15257–15260**  `LanglandsGroupTheory.Equipped`

```lean
structure Equipped (L : Lin) [World L] : Prop where
  matrices : ∃ τ : Scale, Nonempty (AllFields τ L)
  readings : Motives.HasReadings L
  separating : Maass.HardSubspace₂.Separating (Neutral : Class L)
```


**L15589–15589**  `GeneralLinearForms.LanglandsGroupStatements.IsWeaklyAutomorphic`

```lean
def IsWeaklyAutomorphic (γ : Sys k) : Prop := ∃ (S : Finset (Pl k)) (m : Multiset (Sys k)), (∀ c ∈ m, IsUnimodularCuspidalOff S c) ∧ ∀ v ∉ S, γ v = m.bind (· v)
```


**L17847–17850**  `ModelCorollaries.Statement.NotEmpty`

```lean
structure NotEmpty : Prop where
  satake (π : CuspFormAnyRank E) : ∀ v ∉ π.form.S, ∃ c, π.IsSatake v c
  twist (π : CuspFormAnyRank E) : ∃ (π' : CuspFormAnyRank E) (t : ℝ), π'.IsNormalised ∧
    ∀ v, π'.params v = (π.params v).map (· * (v.asIdeal.absNorm : ℂ) ^ (t * Complex.I))
```


**L17957–17962**  `ModelCorollaries.Statement.Claims`

```lean
structure Claims : Prop where
  corollaryC : SatoTateLawCuspForms E
  corollaryD : WeakFunctoriality E
  corollaryE : LanglandsRiemannHypothesis E
  group (L : Lin) [World L] [Integers.Large L] (Θ : Integers.Theta L) (Z : Flow) (K : Integers.Cover Θ Z) : Equipped L → IsAbsolute K →
    Nonempty (Labels K E) ∧ ∀ Λ : Labels K E, TheoremB Λ ∧ Lemma42 Λ ∧ Section5 Λ
```


**L19819–19819**  `GeneralLinearForms.MainStatements₂.Isobaric`

```lean
abbrev Isobaric : Type := Multiset (CuspidalRep K)
```


**L19842–19850**  `GeneralLinearForms.MainStatements₂.Foundations`

```lean
structure Foundations : Prop where
  measure (n : ℕ) : 0 < n → ∃! μ : Measure (G K n ⧸ RationalTimesCentre K n), IsInvariant μ
  eigenforms (f : Form K) : f.φ ∈ generated f.φ ∧ (∃ ψ ∈ generated f.φ, IsEigen ψ) ∧ (IsEigen f.φ → ∀ ψ ∈ generated f.φ, generated ψ = generated f.φ)
  hilbert (π : CuspidalRep K) (μ : Measure (G K π.n ⧸ RationalTimesCentre K π.n)) : IsInvariant μ → ∀ φ ∈ π.vectors,
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (U : G K π.n →* H ≃ₗᵢ[ℂ] H) (ξ : H),
      (∀ η, Continuous fun g => U g η) ∧ (∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ g, ∀ η ∈ W, U g η ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ∀ g, ⟪ξ, U g ξ⟫_ℂ = ∫ y, φ (y.out⁻¹ * g) * star (φ y.out⁻¹) ∂μ
  invariants (π : CuspidalRep K) : π.Invariants
  unique (P Q : Isobaric K) : P.roots =ᶠ[cofinite] Q.roots → P = Q
```


**L19880–19885**  `GeneralLinearForms.MainStatements₂.Lifts`

```lean
structure Lifts : Prop where
  lift (s m : ℕ) (π : Fin s → CuspidalRep K) (r : UnitaryRep (Compact π) m) : ∃! P, IsLift π r P
  of_one (v) : Satake (one K) v {1}
  of_dual (P : Isobaric K) (v a) : Satake P v a → Satake (dual P) v (a.map conj)
  of_tensor (P Q : Isobaric K) (v a b) : Satake P v a → Satake Q v b → Satake (tensor P Q) v (ten a b)
  of_powers (π : CuspidalRep K) (k v a) : Satake {π} v a → Satake (symPow k π) v (symmetric k a) ∧ Satake (altPow k π) v (exterior k a)
```


**L19904–19914**  `GeneralLinearForms.MainStatements₂.Extension`

```lean
structure Extension : Prop where
  of_baseChange (P : Isobaric K) (w : Pl E) (a) : Satake P (w.under (𝓞 K)) a → Satake (baseChange E P) w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 K)))
  of_induce (P : Isobaric E) (v : Pl K) : UnramifiedOver P v → Satake (induce K P) v (inducedRoots K P v)
  tensorInduction (P : Isobaric E) : ∃ Q : Isobaric K, Q.rank = P.rank ^ Module.finrank K E ∧ ∀ v, UnramifiedOver P v → Q.conductor v = 0 ∧ ∀ j : ℕ,
    powerSum j (Q.roots v) = ∏ᶠ w ∈ {w : Pl E | w.under (𝓞 K) = v},
      powerSum (j / j.gcd (w.asIdeal.inertiaDeg (𝓞 K))) (P.roots w) ^ j.gcd (w.asIdeal.inertiaDeg (𝓞 K))
  asai (P : Isobaric E) (s : ℂ) : Module.finrank K E = 2 → s = 1 ∨ s = -1 → ∃ Q : Isobaric K, Q.rank = P.rank ^ 2 ∧ ∀ w a, Satake P w a →
    (∀ (w' : Pl E) a', w' ≠ w → w'.under (𝓞 K) = w.under (𝓞 K) → Satake P w' a' → Satake Q (w.under (𝓞 K)) (ten a a')) ∧
    (w.asIdeal.inertiaDeg (𝓞 K) = 2 → Satake Q (w.under (𝓞 K)) (a.map (s * ·) + (exterior 2 a).bind (Polynomial.nthRoots 2))) ∧
    (w.asIdeal.ramificationIdx (𝓞 K) = 2 → Q.roots (w.under (𝓞 K)) = exterior 2 a + if s = 1 then a.map (· ^ 2) else 0)
  cuspidal (π : CuspidalRep K) : (baseChange E {π}).card = 1 ↔ ∀ α ∈ induce K (one E), α ∈ tensorDual₂ π → {α} = one K
```


**L19942–19949**  `GeneralLinearForms.MainStatements₂.Artin`

```lean
structure Artin : Type 1 where
  N : Type
  [field : Field N]
  [numberField : NumberField N]
  [algebra : Algebra K N]
  [galois : IsGalois K N]
  d : ℕ
  ρ : Gal(N/K) →* ComplexUnitaryGroup₂ d
```


**L19960–19966**  `GeneralLinearForms.MainStatements₂.Artin.Gives`

```lean
structure Gives (P : Isobaric K) : Prop where
  rank : P.rank = r.d
  unramified (Q : Pl r.N) (a) : Satake P (Q.under (𝓞 K)) a ↔ (∀ σ ∈ r.frobenius Q 0, r.ρ σ = 1) ∧ ∀ σ ∈ r.frobenius Q 1, unitaryMatrixEigenvalues (r.ρ σ) = a
  factor (Q : Pl r.N) (j : ℕ) : 0 < j → (r.frobenius Q j).card * powerSum j (P.roots (Q.under (𝓞 K))) = ∑ σ ∈ r.frobenius Q j, (r.ρ σ).val.trace
  infinite (τ) : P.exponents τ = Multiset.replicate r.d 0
  cuspidal : P.card = 1 ↔ Simple fun σ => (r.ρ σ).val
  poles (u : ℝ) : P.isobaricPoleOrder u = if u = 0 then fixedDim fun σ => (r.ρ σ).val else 0
```


**L20133–20133**  `GeneralLinearForms.MainStatements₂.Qbar`

```lean
abbrev Qbar : Type := AlgebraicClosure ℚ
```


**L20135–20150**  `GeneralLinearForms.MainStatements₂.Langlands`

```lean
structure Langlands : Type 1 where
  Z : Type
  [group : Group Z]
  [topology : TopologicalSpace Z]
  [isGroup : IsTopologicalGroup Z]
  separated : T2Space Z
  split : ∃ C : Subgroup Z, IsCompact (C : Set Z) ∧ Nonempty (Z ≃ₜ* Multiplicative ℝ × C)
  gal : Z →ₜ* (Qbar ≃ₐ[ℚ] Qbar)
  onto : Function.Surjective gal
  padic (p : ℕ) [Fact p.Prime] : Qbar →+* PadicAlgCl p
  fin (p : ℕ) [Fact p.Prime] : WeilDeligne p →ₜ* Z
  gal_fin (p : ℕ) [Fact p.Prime] (g a) : padic p (gal (fin p g) a) = g.1.val.1 (padic p a)
  complex : Qbar →+* ℂ
  inf : WeilReal →ₜ* Z
  gal_inf (w a) : complex (gal (inf w) a) = if phase w = 0 then conj (complex a) else complex a
  χ {F : Type} [Field F] [NumberField F] : (F →+* Qbar) → Isobaric F → Z → ℂ
```


**L20891–20902**  `GeneralLinearForms.MainStatements₂.Shape.Splitting`

```lean
structure Splitting : Type 1 where
  G : Type
  [group : Group G]
  [topology : TopologicalSpace G]
  [isGroup : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [metrisable : TopologicalSpace.MetrizableSpace G]
  f : L.Z ≃ₜ* Multiplicative ℝ × G
  fin (p : ℕ) [Fact p.Prime] (g : WeilDeligne p) : (f (L.fin p g)).1.toAdd = g.1.val.2.toAdd * Real.log p
  inf (w : WeilReal) : (f (L.inf w)).1.toAdd = logNorm w
  dense (O : Set G) (δ : ℝ) : IsOpen O → O.Nonempty → 0 < δ → ∀ᶠ t in atTop, ∃ (p : ℕ) (_ : Fact p.Prime) (w : Weil p) (y : G),
    w.val.2.toAdd = 1 ∧ |Real.log p - t| < δ ∧ y * (f (L.fin p (w, 1))).2 * y⁻¹ ∈ O
```


**L20892–20892**  `GeneralLinearForms.MainStatements₂.Shape.Splitting.G`

```lean
  G : Type
```


**L20893–20893**  `GeneralLinearForms.MainStatements₂.Shape.Splitting.group`

```lean
  [group : Group G]
```


**L20894–20894**  `GeneralLinearForms.MainStatements₂.Shape.Splitting.topology`

```lean
  [topology : TopologicalSpace G]
```


**L20895–20895**  `GeneralLinearForms.MainStatements₂.Shape.Splitting.isGroup`

```lean
  [isGroup : IsTopologicalGroup G]
```


**L21154–21162**  `GeneralLinearForms.MainStatements₂.Group.OnGood`

```lean
structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  classes (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) : (∀ i, Allowed 𝒢 (D.P i)) → D.Classes
  lift (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) (m : ℕ) (r : D.L →* ComplexUnitaryGroup₂ m) : (∀ i, Allowed 𝒢 (D.P i)) → IsContinuous r →
    (∃! Y, D.IsLift r Y) ∧ ∀ Y, D.IsLift r Y → D.Lifted r Y
  poles (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) : (∀ i, Allowed 𝒢 (D.P i)) → ∃ Γ z g, D.Poles Γ z g
  transfer (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (s m : ℕ) (π : Fin s → CuspidalRep K) (r : ComplexGroup N π →ₜ* GL (Fin m) ℂ) : ∃! Q, IsTransfer r Q
  incomplete (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (s m : ℕ) (π : Fin s → CuspidalRep K) (r : ComplexGroup N π →ₜ* GL (Fin m) ℂ) (S : Finset (Pl K))
    (c : Pl K → ComplexGroup N π) : (∀ v ∉ S, (∀ i, (π i).conductor v = 0) ∧ IsClass v (c v)) → ∃ L, ObeysRiemann S (fun v => r (c v)) L
  induction (F : Type) [Field F] [NumberField F] [Algebra K F] (P : Isobaric F) : P.rank = 1 → (induce K P).roots = inducedRoots K P
```


**L21307–21313**  `GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness.Same`

```lean
structure Same : Prop where
  classes : SameClasses F F'
  aligned : ∃ S Φ, (∀ g g', S g g' → Rel F F' g g') ∧ Strong γ γ' S ∧ Aligned γ γ' S Φ
  images : ∀ (d : ℕ) (ρ : UnitaryRep G d) (ρ' : UnitaryRep G' d), FTwin F F' (tr ρ) (tr ρ') → ∀ σ : Γ,
    ∃ B, (fun g => B * ρ g * B⁻¹) '' (pre γ (.zpowers σ) : Set G) = ρ' '' (pre γ' (.zpowers σ) : Set G')
  adjoint : ∃ e, Adapted F F' γ γ' (Cen γ) (Cen γ') e ∧ ∀ e', Adapted F F' γ γ' (Cen γ) (Cen γ') e' →
    ∃ y ∈ kr γ, ∀ g, e' (QuotientGroup.mk g) = e (QuotientGroup.mk (y * g * y⁻¹))
```


**L21329–21331**  `GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness.Isogenous`

```lean
def Isogenous : Prop :=
  (Flat G = ⊥ ↔ Flat G' = ⊥) ∧ ∃ (_ : (Flat G).Normal) (_ : (Flat G').Normal) (e : G ⧸ Flat G ≃ₜ* G' ⧸ Flat G'), Adapted F F' γ γ' _ _ e ∧
    ∀ e', Adapted F F' γ γ' (Flat G) (Flat G') e' → ∃ y ∈ kr γ, ∀ g, e' (QuotientGroup.mk g) = e (QuotientGroup.mk (y * g * y⁻¹))
```


**L21341–21341**  `GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness.gal`

```lean
def gal : s.G →ₜ* (Qbar ≃ₐ[ℚ] Qbar) := L.gal.comp (into s)
```


**L21345–21345**  `GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness.IsFrobeniusOverRat`

```lean
abbrev IsFrobeniusOverRat : Pl ℚ → s.G → Prop := Fr s (algebraMap ℚ Qbar)
```


**L21351–21355**  `GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness.IsModel`

```lean
structure IsModel (L : Langlands) : Prop where
  shape : Shape.Shape L
  bijection (ε : K →+* Qbar) : L.Bijection ε
  finite (ε : K →+* Qbar) (p : ℕ) [Fact p.Prime] (v P) : L.IsPlace ε p v → L.AtPrime ε p v P
  infinite (P : Isobaric K) : L.AtInfinity P
```


**L21547–21556**  `GeneralLinearForms.MainStatements₂.Weil2.Free`

```lean
structure Free : Prop where
  adeles (E N : Type) [Field E] [NumberField E] [Field N] [NumberField N] (f : E →+* N) : ∃! A, Induces f A
  product (E : Type) [Field E] [NumberField E] (x : (Ad E)ˣ) : modulus (QuotientGroup.mk x : IdeleClass E).out = modulus x
  characters (E : Type) [Field E] [NumberField E] : (∀ χ : IdeleClass E →ₜ* Circle, ∃! π, IsCharacter χ π) ∧ ∀ π : CuspidalRep E, π.n = 1 → ∃! χ, IsCharacter χ π
  existence : ∃ F : Candidate, F.IsWeil
  unique (F F' : Candidate) : F.IsWeil → F'.IsWeil → ∃ θ : F.W ≃ₜ* F'.W, F.Keeps F' θ
  places (F : Candidate) : F.IsWeil → (∀ (p : ℕ) [Fact p.Prime] (e : Qbar →+* PadicAlgCl p), ∃ l, F.AtPrime e l) ∧
    ∀ e : Qbar →+* ℂ, ∃ l : WeilReal →ₜ* F.W, ∀ g, F.height (l g) = logNorm g ∧ ∀ x, e (F.gal (l g) x) = if phase g = 0 then conj (e x) else e x
  law (F : Candidate) (K N : Type) [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (i : N →+* Qbar) (Q) :
    F.IsWeil → (∀ σ τ : Gal(N/K), σ * τ = τ * σ) → F.ArtinLaw K i Q
```


**L21558–21562**  `GeneralLinearForms.MainStatements₂.Weil2.OnGood`

```lean
structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  characters (χ : IdeleClass K →ₜ* Circle) (π : CuspidalRep K) (v ϖ a) : IsCharacter χ π → Unif v ϖ →
    (Satake {π} v a ↔ (∀ x : (v.adicCompletion K)ˣ, ‖x.val‖ = 1 → χ (atPlace v x) = 1) ∧ a = {(χ (atPlace v ϖ) : ℂ)})
  artinWeil (F : Candidate) (i : K →+* Qbar) (m : ℕ) (r : UnitaryRep (F.sub i) m) : F.IsWeil → (∃! P, F.Gives r P) ∧ ∀ P, F.Gives r P → (P.card = 1 ↔ Simple fun w => (r w).val)
  lifts (F : Candidate) (N : Type) [Field N] [NumberField N] [Algebra K N] [IsGalois K N] (D : Datum K N) (i : N →+* Qbar) : F.IsWeil → (∀ k, 𝒢 (D.E k)) → D.Lifts F i
```


**L21691–21691**  `GeneralLinearForms.MainStatements₂.Every`

```lean
abbrev Every : FieldClass := fun _ _ _ => True
```


**L23218–23218**  `MainClauses.ArithmeticGeometry.WeilDeligneParameters`

```lean
def MainClauses.ArithmeticGeometry.WeilDeligneParameters : Prop := MainClauses.ArithmeticGeometry.GlobalCorrespondence ∧ MainClauses.ArithmeticGeometry.WeilDeligneForm
```


**L23516–23516**  `MainClauses.ArithmeticGeometry.LanglandsGroupDefinitionsAgree`

```lean
def MainClauses.ArithmeticGeometry.LanglandsGroupDefinitionsAgree : Prop := MainClauses.ArithmeticGeometry.Words ∧ MainClauses.ArithmeticGeometry.AutomorphicFormDictionary ∧ (∀ L, MainClauses.ArithmeticGeometry.Param.Comparison L) ∧ MainClauses.ArithmeticGeometry.Param.OneGroup
```


**L32671–32674**  `MainClauses.ArithmeticGeometry.AllSums.Groups`

```lean
def Groups : Prop := (∃ D : Datum, D.IsLanglands ∧ GeneralLinearForms.Langlands.Compact D) ∧
  (∀ (F : Type) [Field F] [NumberField F] (e : F →+* Qb), ∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F), (inc k).comp σ.symm.toRingHom = e) ∧
  ∀ D : Datum, D.IsLanglands → GeneralLinearForms.Langlands.Compact D → ∀ (k : Fld) [NumberField k], OverField D k ∧
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (σ : k ≃+* F) (n : ℕ), Families rec D σ n
```


**L33113–33117**  `MainClauses.ArithmeticGeometry.AllSums.BorelJacquetCompatibility`

```lean
def MainClauses.ArithmeticGeometry.AllSums.BorelJacquetCompatibility : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ n ≥ 1, (∀ φ : FormsOfAllRanks.Statement.Eigenform n F, ∃! π : AutomorphicRepresentation.Rep F n, π.IsUnitaryCuspidalWithSatake (FormsAsCovers.Statement.params φ)) ∧
    ∀ π : AutomorphicRepresentation.Rep F n, π.Cuspidal → π.Unitary → ∃ φ : FormsOfAllRanks.Statement.Eigenform n F, π.HasSatakeFamily (FormsAsCovers.Statement.params φ)) ∧
  ∀ α : GeneralLinearForms.SatakeSystemBackground.Sys F, GeneralLinearForms.LanglandsGroupStatements.IsWeaklyAutomorphic α ↔
    ∃ (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, AutomorphicRepresentation.Rep F (m i)) (a : Fin r → GeneralLinearForms.SatakeSystemBackground.Sys F), (∀ i, (π i).IsUnitaryCuspidalWithSatake (a i)) ∧ ∀ᶠ v in cofinite, α v = ∑ i, a i v
```


**L33415–33418**  `SectionsAndComplements.Close.Gr.Uniqueness`

```lean
def Uniqueness : Prop := ∀ D : Datum, D.IsLanglands → (GeneralLinearForms.Langlands.Compact D ↔ Nonempty (Splitting D)) ∧
  (∀ D' : Datum, D'.IsLanglands → ∀ (S : Splitting D) (S' : Splitting D'), Same S.Frobenius S'.Frobenius S.γ S'.γ ∧ Isogenous S.Frobenius S'.Frobenius S.γ S'.γ) ∧
  ∀ 𝒲 : Candidate, 𝒲.IsWeil → ∀ (k : Fld) [NumberField k], ((∃ w : Grp D k →* WeilForm.Weil 𝒲 k, WeilForm.IsTied D w) ↔ ∃ ν : Grp D k → ℂ, IsNorm 1 ν) ∧
    (GeneralLinearForms.Langlands.Compact D → ∃ w : Grp D k →* WeilForm.Weil 𝒲 k, WeilForm.IsTied D w ∧ Function.Surjective w)
```


## Results.functoriality_all_representations

**L37658–37659**  `Results.functoriality_all_representations`

```lean
theorem functoriality_all_representations : (SectionsAndComplements.Close.LawsOfLifts.Result ∧ MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂.SubquotientsInductionsAboveEll) ∧ MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.LGroupGaloisRepresentationsTheorem ∧ (SectionsAndComplements.Close.FunctorialLifts.Result ∧ SectionsAndComplements.Close.Gq.Result ∧ SectionsAndComplements.Close.Gq.More ∧ SectionsAndComplements.Close.Gq.OtherForms) ∧
    (MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.OtherForms ∧ SectionsAndComplements.Close.WeilForm.Result ∧ SectionsAndComplements.Close.Gr.Result ∧ SectionsAndComplements.Close.Gr.ResultAdic) ∧ SectionsAndComplements.Close.BlockLifts.Result := sorry
```


**L25248–25248**  `MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.LGroupGaloisRepresentationsTheorem`

```lean
def LGroupGaloisRepresentationsTheorem : Prop := OperationsAndLiftsProperties ∧ Transfers ∧ FunctionalEquation ∧ Algebraic ∧ Representations ∧ Shapiro ∧ Geometric ∧ BuzzardGee ∧ Satake ∧ Functorial ∧ Serre ∧ Inductions ∧ AsaiLifts ∧ Squares
```


**L25292–25296**  `MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations.OtherForms`

```lean
def OtherForms : Prop := ∀ D : Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) →
  ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] (w : Grp D k →* Γ) (p : Γ →* Gal k), Continuous w → (∀ z, (p (w z) : GQ) = D.gal z) →
  ∀ (m : ℕ) (r : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) ⋊[(permute k E _).comp p] Γ →* Lift.U m), (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Γ => r ⟨a.1, a.2⟩) →
    ∃ Y : Isob k, AutomorphicTensorProduct.rank Y = m ∧ Riemann Y 0 (poles Y) ∧ ∀ φ (ρ : D.Z → LocalLanglandsTheory.Mat m), IsGlobal D k f φ → (∀ z : Grp D k, ρ z = (r ⟨(φ z).left, w z⟩).val) →
      D.IsRep (inc k) ρ ∧ (Y.card = 1 ↔ LocalLanglandsTheory.Irreducible k D ρ) ∧ ∀ Y' : Isob k, AutomorphicTensorProduct.Unit Y' ∧ Compatible Y' D ρ ↔ Y' = Y
```


**L31842–31842**  `SectionsAndComplements.Close.BlockLifts.Result`

```lean
def Result : Prop := Embeddings ∧ Splittings ∧ Lifts ∧ Attached ∧ Satake ∧ Functorial
```


**L32246–32246**  `SectionsAndComplements.Close.WeilForm.Result`

```lean
def Result : Prop := Places ∧ LanglandsGroupOverWeilGroup ∧ GrandRiemann ∧ ComplexLifts ∧ GlobalParameters
```


**L32881–32881**  `SectionsAndComplements.Close.FunctorialLifts.Result`

```lean
def Result : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], OverField ε rec F
```


**L33099–33099**  `SectionsAndComplements.Close.Gr.Result`

```lean
def Result : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], OverField a ε rec F
```


**L33312–33312**  `SectionsAndComplements.Close.Gr.ResultAdic`

```lean
def ResultAdic : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], HomologicalMotiveRealisations a rec F
```


**L34579–34579**  `SectionsAndComplements.Close.LawsOfLifts.Result`

```lean
def Result : Prop := Laws ∧ Rest.Hom.Result ∧ Rest.TensorInduction₂.Result ∧ Rest.WeilDeligneOperations₂.WeilDeligneOperationsAwayFromEll
```


**L34871–34873**  `SectionsAndComplements.Close.Gq.Result`

```lean
def Result : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Twists rec F ∧
  (∀ n n' m (ψ : Fam F n) (ψ' : Fam F n') S (Y : Fam F m), Isobaric rec ψ .univ → Isobaric rec ψ' .univ → IsSum₂ ψ ψ' S → Sums ψ ψ' S Y) ∧
  TensorLifts rec F ∧ Signs ε rec F ∧ Galois rec F ∧ Models rec F ∧ LGroups rec F
```


**L34893–34894**  `MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂.SubquotientsInductionsAboveEll`

```lean
def SubquotientsInductionsAboveEll : Prop := ∀ (F : Fld) [NumberField F] (i : Qb ≃ₐ[F] AlgebraicClosure F) (ℓ n : ℕ) [Fact ℓ.Prime] σ (ρ : Rep F ℓ n), IsGeometric ρ →
  (∀ v, (ℓ : 𝓞 F) ∈ v.asIdeal → SubquotientAt i σ ρ v) ∧ ∀ (k : Fld) [NumberField k] (h : k ≤ F) v, (ℓ : 𝓞 k) ∈ v.asIdeal → InducedAt i σ ρ h v
```


**L34948–34950**  `SectionsAndComplements.Close.Gq.More`

```lean
def More : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Over F fun E _ _ _ n =>
  (∀ ψ : ∀ i, Fam (E i) (n i), (∀ i, Isobaric rec (ψ i) .univ) → Over F fun E' _ _ _ n' => ∀ u : _ →* LGroup ℂ F E' n', IsLHom u → TwistedTransfers rec u ψ) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] j (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Admissible _ F E n), GeometricRepresentations₂ rec j ι ρ
```


**L35002–35003**  `SectionsAndComplements.Close.Gq.OtherForms`

```lean
def OtherForms : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → GeneralLinearForms.Langlands.Compact D → ∀ (F : Type) [Field F] [NumberField F] (k : Fld) [NumberField k] (σ : k ≃+* F) J, Gr.Lies σ J →
  Over F fun E _ _ _ n => ∀ ψ : ∀ i, Fam (E i) (n i), (∀ i, Isobaric rec (ψ i) .univ) → Forms ε rec D σ J ψ
```


## Results.galois_to_automorphic

**L37661–37662**  `Results.galois_to_automorphic`

```lean
theorem galois_to_automorphic : ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], (MainClauses.ArithmeticGeometry.Field.GeometricRepresentations rec F ∧ MainClauses.ArithmeticGeometry.Place.Compatibility rec F ∧ SectionsAndComplements.Close.Gs.Automorphy rec F) ∧
    MainClauses.ArithmeticGeometry.Field.PureRepresentations ε rec F ∧ MainClauses.ArithmeticGeometry.Field.TateTwistSubquotients F := sorry
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L24284–24285**  `MainClauses.ArithmeticGeometry.Field.PureRepresentations`

```lean
def PureRepresentations : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ),
  Geometric ρ → IsPure ι ρ w → (∃ ψ D m, IsLFunction ε rec w ψ D m ∧ IsGaloisSide rec w ψ D m ι ρ) ∧ Geometric (dual ρ) ∧ IsPure ι (dual ρ) (-w)
```


**L24287–24288**  `MainClauses.ArithmeticGeometry.Field.GeometricRepresentations`

```lean
def GeometricRepresentations : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Geometric ρ →
  (∃ ψ : Fam F r, Isobaric rec ψ .univ ∧ Algebraic ψ ∧ ∀ ψ', Isobaric rec ψ' .univ → (Matching ι ρ ψ' ↔ ψ.Iso ψ')) ∧ (IsIrreducible ρ → ∃ w, IsPure ι ρ w)
```


**L24293–24295**  `MainClauses.ArithmeticGeometry.Field.TateTwistSubquotients`

```lean
def TateTwistSubquotients : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ (ℓ i r : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (m : ℤ),
  IsCohomology f i ρ → (∃ ρ', IsTwist ρ m ρ') ∧ ∀ ρ', IsTwist ρ m ρ' → ∀ (n : ℕ) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsSubquotient τ ρ' →
    Geometric τ ∧ ∀ ι, IsPure ι τ (i + 2 * m)
```


**L32017–32018**  `MainClauses.ArithmeticGeometry.Place.Compatibility`

```lean
def Compatibility : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r),
  Geometric ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → IsCompatible rec ι ρ ψ
```


**L33803–33804**  `SectionsAndComplements.Close.Gs.Automorphy`

```lean
def Automorphy : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r),
  Geometric ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → IsAutomorphic rec ι ρ ψ
```


## Results.riemann_hypothesis_automorphic_and_sato_tate

**L37664–37670**  `Results.riemann_hypothesis_automorphic_and_sato_tate`

```lean
theorem riemann_hypothesis_automorphic_and_sato_tate : ((∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], SectionsAndComplements.Close.Gb.GrandRiemann ε rec F) ∧
    MainClauses.ArithmeticGeometry.Lift.GrandRiemann ∧ MainClauses.ArithmeticGeometry.GrandRiemannLifts ∧ SectionsAndComplements.Close.WeilForm.GrandRiemann ∧ SectionsAndComplements.Close.Gr.Result) ∧
    (MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.Lifts ∧ MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.ComplexLifts) ∧
    (∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], MainClauses.ArithmeticGeometry.Joint.Twists k ∧ ∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → 
      MainClauses.ArithmeticGeometry.Name.OverField D k ∧ MainClauses.ArithmeticGeometry.Joint.Groups D k ∧ MainClauses.ArithmeticGeometry.Joint.Cohomology D k ∧
      MainClauses.ArithmeticGeometry.Name.Cases D k ∧ MainClauses.ArithmeticGeometry.Name.Conjugate D k) ∧
    (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Field.SatoTate rec F ∧ SectionsAndComplements.Close.Gb.SatoTate ε rec F ∧ SectionsAndComplements.Close.Gr.TwoGroups F) := sorry
```


**L1002–1002**  `CharactersWithLocalConditions.Qb`

```lean
abbrev Qb : Type := AlgebraicClosure ℚ
```


**L1008–1008**  `CharactersWithLocalConditions.Fld`

```lean
abbrev Fld : Type := IntermediateField ℚ Qb
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L9804–9829**  `LocalLanglandsTheory.Datum`

```lean
structure Datum : Type 1 where
  Z : Type
  [grp : Group Z]
  [top : TopologicalSpace Z]
  [tg : IsTopologicalGroup Z]
  gal : Z →* GQ
  onto : Function.Surjective gal
  isOpen : ∀ a, IsOpen {z | gal z a = a}
  P : Nat.Primes → Ideal (𝓞 Qb)
  max : ∀ p, (P p).IsMaximal ∧ ((p : ℕ) : 𝓞 Qb) ∈ P p
  w : Nat.Primes → GQ → Z
  w_mul : ∀ p σ τ m n, Deg (P p) p σ m → Deg (P p) p τ n → w p (σ * τ) = w p σ * w p τ
  w_gal : ∀ p σ n, Deg (P p) p σ n → gal (w p σ) = σ
  w_cont : ∀ p, ∀ U ∈ 𝓝 (1 : Z), ∃ A : Finset Qb, ∀ σ, Deg (P p) p σ 0 → (∀ a ∈ A, σ a = a) → w p σ ∈ U
  s : Nat.Primes → SU2 →* Z
  s_cont : ∀ p, Continuous (s p)
  s_gal : ∀ p c, gal (s p c) = 1
  comm : ∀ p σ n c, Deg (P p) p σ n → w p σ * s p c = s p c * w p σ
  e : Qb →+* ℂ
  ι : ℂˣ →* Z
  ι_cont : Continuous ι
  ι_gal : ∀ u, gal (ι u) = 1
  j : Z
  j_sq : j * j = ι (-1)
  j_conj : ∀ u u' : ℂˣ, (u' : ℂ) = conj (u : ℂ) → j * ι u = ι u' * j
  j_gal : ∀ a, e (gal j a) = conj (e a)
```


**L9890–9890**  `LocalLanglandsTheory.Datum.IsLanglands`

```lean
def IsLanglands : Prop := ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb), D.Laws ε
```


**L22006–22015**  `MainClauses.ArithmeticGeometry.Lift.GrandRiemann`

```lean
def GrandRiemann : Prop := IsRecs rec' ∧ ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) →
  LocalParameters k f ∧ Nonempty (Parameters k f) ∧
  ∀ (m : ℕ) (r : L k f →* U m), (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) →
  ∃ (F : Constituents k) (Y : Isob k) (μ : Multiset ℂ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ), (∀ (l : Parameters k f) (F' : Constituents k), F'.ListsConstituents r l ↔ F' = F) ∧
    Completes (fun v => euler (RamanujanSelberg.q v) (F.artin v)) μ (poles Y) C η Λ ∧ (∀ z, (μ.map fun x => (Gammaℝ (z + x))⁻¹).prod = F.archimedeanLFactorInv z) ∧
    (∀ z, Λ z = 0 → z.re = 1 / 2) ∧
    (∀ᶠ v in cofinite, F.deligneLanglandsEpsilonFactor v = 1) ∧ (∀ z, η * (C : ℂ) ^ (1 / 2 - z) = F.epsInf * ∏ᶠ v, F.deligneLanglandsEpsilonFactor v z) ∧
    (∀ v z, euler (RamanujanSelberg.q v) (F.artin v) z = ParameterLFactorInv (F.fin v) z) ∧
    AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = m ∧ (∀ v, finiteParameter (ptV k v) Y = F.fin v) ∧ realParameter Y = F.real ∧ complexParameter Y = F.complex ∧
    ∀ Y' : Isob k, AutomorphicTensorProduct.Unit Y' → (∀ᶠ v in cofinite, finiteParameter (ptV k v) Y' = F.fin v) → Y' = Y
```


**L22075–22079**  `MainClauses.ArithmeticGeometry.GrandRiemannLifts`

```lean
def GrandRiemannLifts : Prop := ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) →
  Lift.LocalParameters k f ∧ Nonempty (Lift.Parameters k f) ∧
  ∀ (m : ℕ) (r : Lift.L k f →* Lift.U m), (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) →
  ∃ (F : Lift.Constituents k) (Y : Isob k), (∀ (l : Lift.Parameters k f) (F' : Lift.Constituents k), F'.ListsConstituents r l ↔ F' = F) ∧
    AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = m ∧ (∀ v, finiteParameter (ptV k v) Y = F.fin v) ∧ realParameter Y = F.real ∧ complexParameter Y = F.complex ∧ Riemann Y 0 (poles Y)
```


**L24297–24301**  `MainClauses.ArithmeticGeometry.Field.SatoTate`

```lean
def SatoTate : Prop :=
  (∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), (Geometric ρ → FontaineMazurTheory.SatoTate.Law ι ρ) ∧
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d i : ℕ), IsVariety d f → IsCohomology f i ρ → HasWeight ρ i ∧ FontaineMazurTheory.SatoTate.Law ι ρ) ∧
  ∀ (r : ℕ) (ψ : Fam F r), Isobaric rec ψ .univ → Algebraic ψ → ∃ K : Subgroup (Matrix.unitaryGroup (Fin r) ℂ), IsClosed (K : Set (Matrix.unitaryGroup (Fin r) ℂ)) ∧
    ∃ (x : HeightOneSpectrum (𝓞 F) → K) (b : _), FontaineMazurTheory.SatoTate.IsEquidistributed x ∧ CompletedLFunctionResults.HasFrobeniusEigenvalues ψ b ∧ ∀ᶠ v in cofinite, (x v).val.val.charpoly.roots = (b v).map fun α : ℂ => α / ‖α‖
```


**L25430–25431**  `MainClauses.ArithmeticGeometry.Joint.Twists`

```lean
def Twists : Prop := ∀ π : CF k, (IsNormalised {π} → π.f.Unitary) ∧ (π.f.Unitary → (∃! t : ℝ, IsNormalised {normTwist (t * I) π}) ∧
  (∀ t : ℝ, satI {normTwist (t * I) π} =ᶠ[cofinite] twist (satI {π}) t) ∧ ((FiniteDet (satI {π}) ∨ ∀ᶠ v in cofinite, ∀ z ∈ satI {π} v, IsAlgebraic ℚ z) → IsNormalised {π}))
```


**L25457–25464**  `MainClauses.ArithmeticGeometry.Joint.Groups`

```lean
structure Groups : Prop where
  named (n) (π : CF k) (ρ : Rep D k n) : IsParameter {π} ρ → Untwisted ρ → SatoTateGroupClassification (satI {π}) (image ρ)
  projection (J : Type) [Fintype J] (n : J → ℕ) (A : J → Isob k) (ρ : ∀ i, Rep D k (n i)) (i) : (∀ i, IsParameter (A i) (ρ i)) → Untwisted (family ρ) → (A i).card = 1 →
    Projection (fun i => satI (A i)) (image (family ρ)) i
  two (π : CF k) (ρ : Rep D k 2) : IsParameter {π} ρ → Untwisted ρ → (HasNonscalarInfChar π → (¬Dihedral π → Full (image ρ)) ∧ (Dihedral π → Monomial (image ρ))) ∧
    (¬HasNonscalarInfChar π → ∃ p r, Klein (image ρ ⧸ Subgroup.center (image ρ)) p r)
  product (J : Type) [Fintype J] (π : J → CF k) (ρ : J → Rep D k 2) : (∀ i, IsParameter {π i} (ρ i) ∧ HasNonscalarInfChar (π i) ∧ ¬Dihedral (π i)) → Untwisted (family ρ) →
    (Pairwise fun i j => ¬∃ χ, IsTwist (π i) (π j) χ) → ∀ s : J → U 2, (∀ i, (s i).val.det = 1) → s ∈ image (family ρ)
```


**L25471–25474**  `MainClauses.ArithmeticGeometry.Joint.Cohomology`

```lean
def Cohomology : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f → ∃ b P, Etale.IsWeilSystem d f b P ∧ Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) ∧
  ∀ i, ∃ B, IsUnitaryPart (fun v => (P i v).aroots ℂ) B ∧ IsNormalised B ∧ AutomorphicTensorProduct.rank B = b i ∧
    ∀ (ρ : Rep D k (b i)) (ℓ : ℕ) [Fact ℓ.Prime] (c : Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) R, IsParameter B ρ → ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R →
      Governs ρ σ (R.comp c.autCongr.symm.toMonoidHom)
```


**L25541–25545**  `MainClauses.ArithmeticGeometry.Name.OverField`

```lean
def OverField : Prop := Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) ∧ Sums D k ∧ Algebraic D k ∧ ∀ n : ℕ,
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsGeometric R →
    FontaineMazurTheory.SatoTate.Law σ.toRingHom R ∧ ∃ (A B : Isob k) (ρ : Rep D k n), IsLAlgebraic A ∧ MainClauses.ArithmeticGeometry.Matches σ R A ∧ IsUnitaryPart (satI A) B ∧ IsParameter B ρ) ∧
  ∀ ρ : Rep D k n, ∃ L q, IsField ρ L q ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) R A B c K, IsGeometric R → MainClauses.ArithmeticGeometry.Matches σ R A → IsUnitaryPart (satI A) B → IsParameter B ρ →
    IsMaximalCompact (algebraicGroup σ.toRingHom R) K → ∃ (p : K →* Gal(L/k)) (e : _), Agree σ R q c p e ∧ Aligned p q e
```


**L25577–25578**  `MainClauses.ArithmeticGeometry.Name.Cases`

```lean
def Cases : Prop := ∀ (n : ℕ) B (ρ : Rep D k n), IsParameter B ρ →
  ((∀ π ∈ B, Squarefree π.rk) ∨ (B.card = 1 ∧ LowRank n) ∨ ∀ x ∈ connectedComponent (1 : image ρ), ∀ y ∈ connectedComponent (1 : image ρ), Commute x y) → IsRigid (image ρ)
```


**L25580–25582**  `MainClauses.ArithmeticGeometry.Name.Conjugate`

```lean
def Conjugate : Prop := ∀ (n : ℕ) (ρ : Rep D k n) L q, IsField ρ L q → IsRigid (image ρ) → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) R A B c K,
  IsGeometric R → MainClauses.ArithmeticGeometry.Matches σ R A → IsUnitaryPart (satI A) B → IsParameter B ρ → IsMaximalCompact (algebraicGroup σ.toRingHom R) K →
    ∃ (p : K →* Gal(L/k)) (e : _) (b : _), Agree σ R q c p e ∧ Carries p q e b ⊤
```


**L32217–32224**  `SectionsAndComplements.Close.WeilForm.GrandRiemann`

```lean
def GrandRiemann : Prop := ForFamilies fun F k _ _ _ _ f => LocalParameters F k f ∧ Nonempty (Parameters F k f) ∧
  (∀ (m : ℕ) (r : L F k f →* U m), IsContinuous r → ∃ (c : Constituents k) (Y : Isob k) (μ : Multiset ℂ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ),
    (∀ (l : Parameters F k f) (c' : Constituents k), Lists c' r l ↔ c' = c) ∧
    Completes (fun v => euler (RamanujanSelberg.q v) (c.artin v)) μ (poles Y) C η Λ ∧ (∀ z, (μ.map fun x => (Gammaℝ (z + x))⁻¹).prod = c.archimedeanLFactorInv z) ∧ (∀ z, Λ z = 0 → z.re = 1 / 2) ∧
    (∀ᶠ v in cofinite, c.deligneLanglandsEpsilonFactor v = 1) ∧ (∀ z, η * (C : ℂ) ^ (1 / 2 - z) = c.epsInf * ∏ᶠ v, c.deligneLanglandsEpsilonFactor v z) ∧ (∀ v z, euler (RamanujanSelberg.q v) (c.artin v) z = ParameterLFactorInv (c.fin v) z) ∧
    AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = m ∧ (∀ v, finiteParameter (ptV k v) Y = c.fin v) ∧ realParameter Y = c.real ∧ complexParameter Y = c.complex ∧ Riemann Y 0 (poles Y) ∧
    (∀ Y' : Isob k, AutomorphicTensorProduct.Unit Y' → (∀ᶠ v in cofinite, finiteParameter (ptV k v) Y' = c.fin v) → Y' = Y) ∧ ∀ Y', IsLift (fun a => (r a).val) Y' ↔ Y' = Y) ∧
  ∀ (m : ℕ) (r : Lift.L k f →* U m), IsContinuous r → IsContinuous (fun a : L F k f => r (galois a)) ∧ ∀ Y, IsLift (fun a : L F k f => (r (galois a)).val) Y ↔ Transfer.IsLift r Y
```


**L32998–33002**  `SectionsAndComplements.Close.Gb.GrandRiemann`

```lean
def GrandRiemann : Prop := (∀ n (ψ : Fam F n), Isobaric rec ψ .univ → ∃ ξ, HasExponents rec ψ ξ) ∧
  ∀ (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ) (ψ : ∀ i, Fam (E i) (n i)), (∀ i, Isobaric rec (ψ i) .univ) →
    (∀ v : RamanujanSelberg.Pl F, (∃ ι, IsOver v ι) ∧ ∀ ι, IsOver v ι → ∃ l N, IsFin ψ v ι l N) ∧ (∀ θ : AlgebraicClosure F →+* ℂ, ∃ l, IsInf ψ θ l) ∧
    ∀ (m : ℕ) (r : LGroup ℂ F E n →* GL (Fin m) ℂ), IsHolomorphic r → IsHolomorphic (dual r) ∧ (IsIrreducible r → ∀ x, ∃ y : ℝ, ∀ z, (r (central x z)).val = exp (z * y) • 1) ∧
      One (IsFunctorialLift r ψ) ∧ ∀ χ, IsFunctorialLift r ψ χ → IsLFunction ε rec r ψ χ
```


**L33099–33099**  `SectionsAndComplements.Close.Gr.Result`

```lean
def Result : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], OverField a ε rec F
```


**L33271–33272**  `SectionsAndComplements.Close.Gb.SatoTate`

```lean
def SatoTate : Prop := LanglandsGroup ∧ Field.Choices F ∧ Twists rec F ∧ ∀ D : Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k] (σ : k ≃+* F),
  Parameters rec D σ ∧ Sums ε rec D σ ∧ Groups rec D σ ∧ Algebraic rec D σ ∧ Cohomology rec D σ ∧ Components rec D σ
```


**L33372–33375**  `SectionsAndComplements.Close.Gr.TwoGroups`

```lean
def TwoGroups : Prop := ∀ D D' : Datum, D.IsLanglands → D'.IsLanglands → ∀ (k k' : Fld) [NumberField k] [NumberField k'] (σ : k ≃+* F) (σ' : k' ≃+* F) θ θ', Field.IsChart σ θ → Field.IsChart σ' θ' →
  (∀ n (ψ : Fam F n) (ρ : Param.Rep D k n) (ρ' : Param.Rep D' k' n), Gb.IsParameter σ ψ ρ → Gb.IsParameter σ' ψ ρ' → ∃ L q q' e, Agree σ σ' θ θ' ρ ρ' (IsRigid (image ρ)) L q q' e) ∧
  ∀ (I : Type) [Fintype I] (n : I → ℕ) (ψ : ∀ i, Fam F (n i)) (ρ : ∀ i, Param.Rep D k (n i)) (ρ' : ∀ i, Param.Rep D' k' (n i)), (∀ i, Gb.IsParameter σ (ψ i) (ρ i) ∧ Gb.IsParameter σ' (ψ i) (ρ' i)) →
    ∃ L q q' e, Agree σ σ' θ θ' (family ρ) (family ρ') (CentralIsogenyKernel (image (family ρ)) = ⊥) L q q' e
```


**L33602–33610**  `MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.Lifts`

```lean
def Lifts : Prop := ForParameters fun {D k} _ _ {E} _ {f} φ => ∀ (m : ℕ) (r : Lift.L k f →* Lift.U m) (l : Lift.Parameters k f) (F : Lift.Constituents k),
  (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) → F.ListsConstituents r l → let C := Continues (fun v => euler (RamanujanSelberg.q v) (F.artin v)) F.archimedeanLFactorInv {s | 1 < s.re}
  let a (v : AutomorphicTensorProduct.Pl k) (Φ : WW k (ptV k v).P) := (r (l.fin v (Φ, 1))).val.trace
  ∃ T : Multiset ℝ, (∀ (τ : ℝ) ν, IsNorm D k (-(τ * I)) ν → T.count τ = Transfer.multiplicity (r.comp φ) ν) ∧ T.count 0 = Transfer.multiplicity (r.comp φ) 1 ∧
    (1 < m → Irred ((Submonoid.subtype _).comp (r.comp φ)) → T = 0) ∧
    ((∃ Λ, C Λ) ∧ ∀ Λ, C Λ → (∀ τ : ℝ, meromorphicOrderAt Λ (1 + τ * I) = (-T.count τ : ℤ) ∧ meromorphicOrderAt Λ (τ * I) = (-T.count τ : ℤ)) ∧
      (∀ s, (meromorphicOrderAt Λ s < 0 → s.re = 0 ∨ s.re = 1) ∧ (0 < meromorphicOrderAt Λ s → s.re = 1 / 2)) ∧ (0 < m → {s | 0 < meromorphicOrderAt Λ s}.Infinite)) ∧
    ∀ Φ : ∀ v, WW k (ptV k v).P, (∀ v, deg k (ptV k v).P (Φ v) = -1) →
      GeneralLinearForms.MainStatements₂.PrimeSum (fun v => a v (Φ v)) (Joint.primeNumberMainTerm T) ∧ Joint.HasLogarithmicMean (fun v => a v (Φ v)) (T.count 0)
```


**L33613–33616**  `MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.ComplexLifts`

```lean
def ComplexLifts : Prop := ForParameters fun {D k} _ _ _ _ {f} φ => ∀ x m (r : _ →* GL (Fin m) ℂ) Y (y : ℝ), IsHolomorphic r → IsComplexLift f x r Y →
  let V : Submodule ℂ (Fin m → ℂ) := ⨅ z, LinearMap.ker ((r (central x z)).val - exp (z * y) • 1).mulVecLin
  AutomorphicTensorProduct.rank (part Y y) = Module.finrank ℂ V ∧ ∀ (τ : ℝ) ν, IsNorm D k (-(τ * I)) ν →
    Y.count (normPower k (y - τ * I)) = Module.finrank ℂ (V ⊓ ⨅ g, LinearMap.ker ((r (compact (φ g))).val - ν g • 1).mulVecLin : Submodule ℂ (Fin m → ℂ))
```


## Results.automorphic_to_galois

**L37672–37675**  `Results.automorphic_to_galois`

```lean
theorem automorphic_to_galois : (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F] (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ),
    MainClauses.ArithmeticGeometry.Model.AdicReciprocity rec F r ι) ∧ MainClauses.ArithmeticGeometry.IsobaricReciprocity ∧ (MainClauses.ArithmeticGeometry.IsobaricIndependence ∧ MainClauses.ArithmeticGeometry.Place.Result ∧ SectionsAndComplements.Close.Gs.Result) ∧
    (ReciprocityAllWeights.LocalGlobalCompatibility.ForMatchingPairs fun σ R P => ReciprocityAllWeights.LocalGlobalCompatibility.SemistableAway σ R P ∧ ReciprocityAllWeights.LocalGlobalCompatibility.SemistableAbove σ R P) ∧ ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic ∧ (LocalLanglandsTheory.ConjugatesUnderAutComplex.Result ∧ SectionsAndComplements.Close.RationalityOfParameters.Result ∧ SectionsAndComplements.Close.RationalityOfParameters.UniqueModelsAndConverse) ∧
    (ReciprocityAllWeights.LocalGlobalCompatibility.ForMatchingPairs fun σ R P => ReciprocityAllWeights.LocalGlobalCompatibility.UnramifiedAway σ R P ∧ ReciprocityAllWeights.LocalGlobalCompatibility.CrystallineAbove σ R P) := sorry
```


**L682–683**  `AutomorphicRepresentationsGL.Cusp`

```lean
def Cusp (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] :
    Type := {V : Submodule ℂ (GA K ι → ℂ) // IsCusp V}
```


**L1002–1002**  `CharactersWithLocalConditions.Qb`

```lean
abbrev Qb : Type := AlgebraicClosure ℚ
```


**L1008–1008**  `CharactersWithLocalConditions.Fld`

```lean
abbrev Fld : Type := IntermediateField ℚ Qb
```


**L7759–7759**  `GeneralLinearForms.RamanujanBridge.Ops.toAdd`

```lean
class Ops (T : Type) extends Add T, Mul T, Neg T, Zero T, One T
```


**L7759–7759**  `GeneralLinearForms.RamanujanBridge.Ops.toMul`

```lean
class Ops (T : Type) extends Add T, Mul T, Neg T, Zero T, One T
```


**L7775–7775**  `GeneralLinearForms.RamanujanBridge.ofRing`

```lean
instance ofRing (R : Type) [CommRing R] : Ops R := {}
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L8429–8430**  `ReciprocityAllWeights.GaloisConjugates.AlgebraicFormsAreArithmetic`

```lean
def AlgebraicFormsAreArithmetic : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (r : ℕ) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), 0 < r → IsLAlgebraic P → IsArithmeticForm P
```


**L8489–8492**  `ReciprocityAllWeights.LocalGlobalCompatibility.UnramifiedAway`

```lean
def UnramifiedAway : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
    ((P.loc v).Sph ↔ ∀ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F), R g = 1) ∧ ((P.loc v).Sph → ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α ∧ ∀ g : Gal(CharactersWithLocalConditions.Qb/F),
      (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ((R g⁻¹).val.charpoly.map σ.toRingHom).roots = AutomorphicRepresentationsGL.ms α)
```


**L8494–8498**  `ReciprocityAllWeights.LocalGlobalCompatibility.CrystallineAbove`

```lean
def CrystallineAbove : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
    (∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, (∀ z : 𝓞 F, z ∈ v.asIdeal ↔ ‖e (algebraMap F CharactersWithLocalConditions.Qb z)‖ < 1) → ((P.loc v).Sph ↔ IsCrystalline R e)) ∧
    ((P.loc v).Sph → ∃ α, AutomorphicRepresentationsGL.HeckeM (P.loc v) α ∧ ∀ V, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V → ∀ Φ : (WeilDeligneTheory.ptV F v).W,
      WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 → ((V.ρ Φ).charpoly.map σ.toRingHom).roots = AutomorphicRepresentationsGL.ms α)
```


**L8502–8506**  `ReciprocityAllWeights.LocalGlobalCompatibility.ForMatchingPairs`

```lean
def ForMatchingPairs (C : ∀ {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime], (PadicAlgCl ℓ ≃+* ℂ) →
    (Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)) → AutomorphicRepresentationsGL.Cusp F (Fin r) → Prop) : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (P : AutomorphicRepresentationsGL.Cusp F (Fin r)), 0 < r →
    GaloisAwayFromEll.IsIrreducibleGeometric ρ → GaloisAwayFromEll.Matches σ ρ P → C σ (ρ.comp i.autCongr.toMonoidHom) P
```


**L10101–10105**  `ReciprocityAllWeights.LocalGlobalCompatibility.SemistableAway`

```lean
def SemistableAway : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∉ v.asIdeal → ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
    (IwahoriSpherical P v ↔ ∀ g ∈ 𝔓.inertia Gal(CharactersWithLocalConditions.Qb/F), IsNilpotent ((R g).val - 1)) ∧
    (IwahoriSpherical P v → ∃ α, HasExponents P v α ∧ ∀ g : Gal(CharactersWithLocalConditions.Qb/F),
      (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) → ((R g⁻¹).val.charpoly.map σ.toRingHom).roots = α)
```


**L10107–10111**  `ReciprocityAllWeights.LocalGlobalCompatibility.SemistableAbove`

```lean
def SemistableAbove : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal →
    (∀ e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ, IsOver v e → (IwahoriSpherical P v ↔ IsSemistable R e)) ∧
    (IwahoriSpherical P v → ∃ α, HasExponents P v α ∧ ∀ V, IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V → ∀ Φ : (WeilDeligneTheory.ptV F v).W,
      WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 → ((V.ρ Φ).charpoly.map σ.toRingHom).roots = α)
```


**L22261–22261**  `LocalLanglandsTheory.ConjugatesUnderAutComplex.Result`

```lean
def Result : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ Local ∧ Global
```


**L22475–22477**  `MainClauses.ArithmeticGeometry.IsobaricReciprocity`

```lean
def IsobaricReciprocity : Prop :=
  AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ),
    IsobaricReciprocityFor i σ
```


**L22479–22485**  `MainClauses.ArithmeticGeometry.IsobaricIndependence`

```lean
def IsobaricIndependence : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ ℓ₁ : ℕ) [Fact ℓ.Prime] [Fact ℓ₁.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)
    (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)) (A : AutomorphicTensorProduct.Isob F),
    IsGeometric ρ → IsSemisimple ρ → IsGeometric ρ₁ → IsSemisimple ρ₁ → Matches σ ρ A → Matches σ₁ ρ₁ A →
    ∀ v V V₁, ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp i.autCongr.toMonoidHom) v V → ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ₁.comp i.autCongr.toMonoidHom) v V₁ →
      (V.map σ.toRingHom).Iso (V₁.map σ₁.toRingHom)
```


**L23721–23730**  `MainClauses.ArithmeticGeometry.Model.AdicReciprocity`

```lean
structure AdicReciprocity : Prop where
  galois (ψ : Fam F r) : Isobaric rec ψ .univ → Algebraic ψ → ∃ ρ, Geometric ρ ∧ IsSemisimple ρ ∧ Matching ι ρ ψ
  automorphic (ρ) : Geometric ρ → IsSemisimple ρ → ∃ ψ : Fam F r, Isobaric rec ψ .univ ∧ Matching ι ρ ψ
  form_unique (ρ) (ψ ψ' : Fam F r) : Isobaric rec ψ .univ → Isobaric rec ψ' .univ → Matching ι ρ ψ → (Matching ι ρ ψ' ↔ ψ.Iso ψ')
  representation_unique (ρ ρ' : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ) : Isobaric rec ψ .univ → Continuous ρ → IsSemisimple ρ → Continuous ρ' → IsSemisimple ρ' →
    Matching ι ρ ψ → (Matching ι ρ' ψ ↔ ∃ T, ∀ g, ρ' g = T * ρ g * T⁻¹)
  cuspidal (ρ) (ψ : Fam F r) : Geometric ρ → IsSemisimple ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → Algebraic ψ ∧ (IsIrreducible ρ ↔ ∃ π : Rep F r, π.Cuspidal ∧ π.Rec rec ψ)
  models (k : Fld) [NumberField k] (σ : k ≃+* F) : (∃ θ, IsTransport σ θ) ∧ Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) ∧ ∀ θ ρ (ψ : Fam F r) A, IsTransport σ θ → Has σ ψ A →
    (Geometric ρ ↔ IsGeometric (ρ.comp θ.toMonoidHom)) ∧ (Algebraic ψ ↔ IsLAlgebraic A) ∧ (Matching ι ρ ψ ↔ Matches ι (ρ.comp θ.toMonoidHom) A) ∧
    (Geometric ρ → IsSemisimple ρ → Matching ι ρ ψ → ∀ i : Qb ≃ₐ[k] AlgebraicClosure k, CompatibleAlong ι σ ((ρ.comp θ.toMonoidHom).comp i.autCongr.toMonoidHom) ψ A)
```


**L32025–32026**  `MainClauses.ArithmeticGeometry.Place.Result`

```lean
def Result : Prop := (∀ (F : Type) [Field F] [NumberField F], Words F) ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Compatibility rec F ∧ Independence rec F
```


**L33717–33717**  `SectionsAndComplements.Close.RationalityOfParameters.Result`

```lean
def Result : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ ClozelConjectureIsobaricSums ∧ ConverseAdic ∧ ConverseZero
```


**L33809–33809**  `SectionsAndComplements.Close.Gs.Result`

```lean
def Result : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Automorphy rec F ∧ Rationality rec F
```


**L35141–35141**  `SectionsAndComplements.Close.RationalityOfParameters.UniqueModelsAndConverse`

```lean
def UniqueModelsAndConverse : Prop := UniqueModels ∧ ConverseTraces
```


## Results.arithmetic_representations_de_rham

**L37677–37679**  `Results.arithmetic_representations_de_rham`

```lean
theorem arithmetic_representations_de_rham : GlobalDeRham.ArithmeticRepresentationsAreDeRham ∧
    (MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.FontaineMazur ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.DescentOverNumberFields.FontaineMazur rec F) ∧
    ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], MainClauses.ArithmeticGeometry.Dict.AdicRepresentations k := sorry
```


**L1002–1002**  `CharactersWithLocalConditions.Qb`

```lean
abbrev Qb : Type := AlgebraicClosure ℚ
```


**L1008–1008**  `CharactersWithLocalConditions.Fld`

```lean
abbrev Fld : Type := IntermediateField ℚ Qb
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L8549–8564**  `GlobalDeRham.ArithmeticRepresentationsAreDeRham`

```lean
def ArithmeticRepresentationsAreDeRham : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (w r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    Continuous ρ →
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ = 1) ∧
      ∀ σ : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = (P 𝔭).map j) →
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) →
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) →
    (∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ σ, ∀ v ∈ W, (ρ σ).val *ᵥ v ∈ W) →
      ∃ W' : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ), (∀ σ, ∀ v ∈ W', (ρ σ).val *ᵥ v ∈ W') ∧ IsCompl W W') →
    FontaineMazurTheory.IsDeRham ρ
```


**L22607–22609**  `MainClauses.ArithmeticGeometry.Dict.AdicRepresentations`

```lean
def AdicRepresentations : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (r : GaloisRep k (PadicAlgCl ℓ) d), (Semisimple fun g => (r g).val) →
  (Arithmetic r ↔ IsGeometric r.toMonoidHom) ∧ ∀ (j : PadicAlgCl ℓ ≃+* ℂ) (P : Shifted k) (A : Isob k), SameSatakeAsShifted P A → IsLAlgebraic₂ P →
    (GeneralLinearForms.MainStatements₂.Matches j r P ↔ Matches j (dual r.toMonoidHom) A)
```


**L25646–25659**  `MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.FontaineMazur`

```lean
def FontaineMazur : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ → IsSemisimple ρ →
    List.TFAE [IsGeometric ρ,
      ∃ A, IsLAlgebraic A ∧ Matches σ ρ A,
      ∃ A wt, IsExact σ (ρ.comp c.autCongr.toMonoidHom) A wt,
      ∃ 𝒮 : CompatibleSystem F r, 𝒮.IsMember c σ ρ ∧ ∀ (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ), ∃ ρ₁, 𝒮.IsMember c σ₁ ρ₁,
      ∃ (ℓ₁ : ℕ) (_ : Fact ℓ₁.Prime) (σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ₁)), IsGeometric ρ₁ ∧
        ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
          ∀ g : Gal(AlgebraicClosure F/F), (∀ x : 𝓞 (AlgebraicClosure F), g • x - x ^ Ideal.absNorm v.asIdeal ∈ 𝔓) →
            (ρ g⁻¹).val.charpoly.map σ.toRingHom = (ρ₁ g⁻¹).val.charpoly.map σ₁.toRingHom,
      ∃ (k : ℕ) (n : Fin k → ℕ) (τ : ∀ j, Gal(AlgebraicClosure F/F) →* GL (Fin (n j)) (PadicAlgCl ℓ)),
        (∀ g, (ρ g).val.charpoly = ∏ j, (τ j g).val.charpoly) ∧ ∀ j, Continuous (τ j) ∧ IsIrreducible (τ j) ∧ ∃ w m, HasArithmeticTwist (τ j) w m] ∧
    ∀ w, IsGeometric ρ ∧ IsPure σ (ρ.comp c.autCongr.toMonoidHom) w ↔ ∃ m, HasArithmeticTwist ρ w m
```


**L31282–31295**  `MainClauses.ArithmeticGeometry.DescentOverNumberFields.FontaineMazur`

```lean
def FontaineMazur : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Galois F (PadicAlgCl ℓ) r) (c : Continuous ρ), IsSemisimple ρ →
  List.TFAE [Geometric ρ,
    ∃ ψ : Fam F r, Isobaric rec ψ .univ ∧ Algebraic ψ ∧ Matching ι ρ ψ,
    ∃ (k : Fld) (_ : NumberField k) (σ : k ≃+* F) (θ A wt : _), Field.IsChart σ θ ∧ IsExact ι (ρ.comp θ.toMonoidHom) A wt,
    ∃ ψ : Fam F r, ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) θ, Field.IsChart σ θ → ∃ A, Has σ ψ A ∧ Model.CompatibleAlong ι σ (ρ.comp θ.toMonoidHom) ψ A,
    ∀ (k : Fld) [NumberField k] (σ : k ≃+* F) θ (i : Qb ≃ₐ[k] AlgebraicClosure k), Model.IsTransport σ θ → ∃ 𝒮 : CompatibleSystem k r, 𝒮.IsMember i ι (ρ.comp θ.toMonoidHom) ∧
      ∀ (ℓ₁ : ℕ) [Fact ℓ₁.Prime] (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ), ∃ ρ₁ : Galois F (PadicAlgCl ℓ₁) r, 𝒮.IsMember i ι₁ (ρ₁.comp θ.toMonoidHom),
    ∃ (ℓ₁ : ℕ) (_ : Fact ℓ₁.Prime) (ι₁ : PadicAlgCl ℓ₁ ≃+* ℂ) (ρ₁ : Galois F (PadicAlgCl ℓ₁) r), Geometric ρ₁ ∧
      ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal → ∀ g, IsFrobenius v 𝔓 g →
        (ρ g⁻¹).val.charpoly.map ι.toRingHom = (ρ₁ g⁻¹).val.charpoly.map ι₁.toRingHom,
    ∃ (s : ℕ) (n : Fin s → ℕ) (τ : ∀ j, Galois F (PadicAlgCl ℓ) (n j)),
      (∀ g, (ρ g).val.charpoly = ∏ j, (τ j g).val.charpoly) ∧ ∀ j, Continuous (τ j) ∧ IsIrreducible (τ j) ∧ ∃ w m, HasArithmeticTwist (τ j) w m,
    GeneralLinearForms.MainStatements₂.Arithmetic (K := F) ⟨ρ, c⟩] ∧
  ∀ w, Geometric ρ ∧ Field.IsPure ι ρ w ↔ ∃ m, HasArithmeticTwist ρ w m
```


## Results.weight_monodromy_theorem

**L37681–37682**  `Results.weight_monodromy_theorem`

```lean
theorem weight_monodromy_theorem : MainClauses.ArithmeticGeometry.Proper.WeightMonodromy ∧ MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.Geometric ∧ MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.Arithmetic ∧
    ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.DescentOverNumberFields.WeightMonodromy F MainClauses.ArithmeticGeometry.DescentOverNumberFields.AtEveryPlace := sorry
```


**L25628–25637**  `MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.Geometric`

```lean
def Geometric : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) (R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)),
    0 < r → IsGeometric (R.comp c.autCongr.symm.toMonoidHom) →
    (IsIrreducible R ∨ ∃ e : PadicAlgCl ℓ →+* ℂ, ∃ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 CharactersWithLocalConditions.Qb), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      ∀ g : Gal(CharactersWithLocalConditions.Qb/F), (∀ x : 𝓞 CharactersWithLocalConditions.Qb, g • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
      ∀ α β, (R g⁻¹).val.charpoly.IsRoot α → (R g⁻¹).val.charpoly.IsRoot β → ‖e α‖ = ‖e β‖) →
    ∃ (w : ℤ) (m : ℕ), (∀ w', AtEveryPrime R (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · w') ↔ w' = w) ∧ (∀ σ w', IsPure σ R w' ↔ w' = w) ∧
      (AtEveryPrime R fun Φ _ q => ∀ α, Φ.charpoly.IsRoot α → IsIntegral ℤ ((q : PadicAlgCl ℓ) ^ m * α)) ∧
      HasArithmeticTwist (R.comp c.autCongr.symm.toMonoidHom) w m ∧ (∀ σ, IsAutomorphic c σ R w) ∧
      (IsSemisimple R → AtEveryPrime R fun Φ _ _ => Module.End.IsSemisimple Φ.mulVecLin)
```


**L25639–25644**  `MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.Arithmetic`

```lean
def Arithmetic : Prop :=
  ∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (ℓ : ℕ) [Fact ℓ.Prime] (r w : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Continuous ρ → IsArithmetic ρ w → FontaineMazurTheory.IsDeRham ρ ∨ IsSemisimple ρ →
    AtEveryPrime (ρ.comp c.autCongr.toMonoidHom) fun Φ N q =>
      let V (i : ℤ) := FontaineMazurTheory.weightSpace Φ q (w + i)
      ⨆ i, V i = ⊤ ∧ ∀ i : ℕ, Set.BijOn (N ^ i).mulVec (V i) (V (-i))
```


**L26110–26111**  `MainClauses.ArithmeticGeometry.Proper.WeightMonodromy`

```lean
def WeightMonodromy : Prop := WeightMonodromyOverPadicFields ∧ JannsenWeightMonodromyPadic ∧ PureAtAllPlaces ∧
  ∀ (K : Type) [Field K] (X : Scheme.{0}) (f : X ⟶ Spec (.of K)) (d : ℕ), IsVariety d f → IsSmoothProper d f
```


**L31274–31274**  `MainClauses.ArithmeticGeometry.DescentOverNumberFields.AtEveryPlace`

```lean
def AtEveryPlace : Prop := Away ρ C ∧ Above ρ C
```


**L31297–31310**  `MainClauses.ArithmeticGeometry.DescentOverNumberFields.WeightMonodromy`

```lean
structure WeightMonodromy (At : Places F) : Prop where
  weight (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Galois F (PadicAlgCl ℓ) r) : 0 < r → Geometric ρ →
    (IsIrreducible ρ ∨ ∃ e : PadicAlgCl ℓ →+* ℂ, ∃ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
      ∀ g, IsFrobenius v 𝔓 g → ∀ α β, (ρ g⁻¹).val.charpoly.IsRoot α → (ρ g⁻¹).val.charpoly.IsRoot β → ‖e α‖ = ‖e β‖) →
    ∃ (w : ℤ) (m : ℕ), (∀ ι w', Field.IsPure ι ρ w' ↔ w' = w) ∧ HasArithmeticTwist ρ w m ∧
      At ρ fun Φ _ q => ∀ α, Φ.charpoly.IsRoot α → IsIntegral ℤ ((q : PadicAlgCl ℓ) ^ m * α)
  geometric (ℓ r : ℕ) [Fact ℓ.Prime] (ρ : Galois F (PadicAlgCl ℓ) r) : Geometric ρ → (∀ ι w, Field.IsPure ι ρ w → At ρ (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · w)) ∧
    (IsSemisimple ρ → At ρ fun Φ _ _ => Module.End.IsSemisimple Φ.mulVecLin)
  arithmetic (ℓ r w : ℕ) [Fact ℓ.Prime] (ρ : Galois F (PadicAlgCl ℓ) r) : Continuous ρ → IsArithmetic ρ w → FontaineMazurTheory.IsDeRham ρ ∨ IsSemisimple ρ → At ρ fun Φ N q =>
    let V (i : ℤ) := FontaineMazurTheory.weightSpace Φ q (w + i)
    ⨆ i, V i = ⊤ ∧ ∀ i : ℕ, Set.BijOn (N ^ i).mulVec (V i) (V (-i))
  cohomology (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d ℓ i : ℕ) [Fact ℓ.Prime] : Proper.IsSmoothProper d f →
    (∃ (r : ℕ) (ρ : Galois F (PadicAlgCl ℓ) r), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i ρ) ∧
    ∀ (r : ℕ) (ρ : Galois F (PadicAlgCl ℓ) r), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i ρ → Geometric ρ ∧ At ρ (ReciprocityAllWeights.WeightMonodromy₂.IsPure · · · i)
```


## Results.artin_type_implies_artin

**L37684–37684**  `Results.artin_type_implies_artin`

```lean
theorem artin_type_implies_artin : (MainClauses.ArithmeticGeometry.Artin.Correspondence ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.DescentOverNumberFields.ArtinType rec F) ∧ MainClauses.ArithmeticGeometry.Formal.ArtinAdicComplexComparison ∧ (SectionsAndComplements.Close.SenTheory.EveryField ∧ SectionsAndComplements.Close.SenTheory.ContinuousRepresentationEquivalences) ∧ FontaineMazurTheory.WeightZeroImpliesFiniteImage := sorry
```


**L6536–6544**  `FontaineMazurTheory.WeightZeroImpliesFiniteImage`

```lean
def WeightZeroImpliesFiniteImage : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ →
    {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ σ ≠ 1}.Finite →
    (∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal → (ℓ : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 →
      (ρ '' 𝔓.inertia Gal(AlgebraicClosure K/K)).Finite) →
    (Set.range ρ).Finite
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L22724–22724**  `MainClauses.ArithmeticGeometry.Artin.Correspondence`

```lean
def Correspondence : Prop := IsRecs rec' ∧ LocalConstantsAreDeligne ∧ Components ∧ Bijection ∧ Unramified ∧ ArtinConjectureAndRiemannHypothesis ∧ RootsOfUnity ∧ RankTwo
```


**L24864–24866**  `MainClauses.ArithmeticGeometry.Formal.ArtinAdicComplexComparison`

```lean
def ArtinAdicComplexComparison : Prop := ∀ (k : Fld) [NumberField k] (i : Qb ≃ₐ[k] AlgebraicClosure k) (ℓ n : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (A : Isob k),
  (∀ ρ : Rep k n, Continuous ρ → (Corresponds ρ A ↔ FunctorialOperations.Corresponds i σ (adicRepOfComplex ρ σ) A)) ∧ ∀ τ : FunctorialOperations.Rep k ℓ n, FunctorialOperations.Corresponds i σ τ A →
    [AutomorphicTensorProduct.Unit A ∧ Artin.IsArtinType A, ∃ ρ, τ = adicRepOfComplex ρ σ ∧ Corresponds ρ A, (Set.range τ).Finite, ∀ e, FunctorialOperations.Weights i τ e (Multiset.replicate n 0)].TFAE
```


**L31312–31323**  `MainClauses.ArithmeticGeometry.DescentOverNumberFields.ArtinType`

```lean
structure ArtinType : Prop where
  unramified (n : ℕ) (r : Galois F ℂ n) (A : Sum F) (v : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) : IsArtin rec A r → 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
    ((∀ π ∈ A, ∃ a, π.1.2.HasSatakeParameters v a) ↔ ∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), r g = 1) ∧
    ∀ (a : CuspidalRepresentation F → Multiset ℂ) g, (∀ π ∈ A, π.1.2.HasSatakeParameters v (a π)) → IsFrobenius v 𝔓 g → (r g⁻¹).val.charpoly.roots = A.bind a
  roots (n : ℕ) (ψ : Fam F n) (A : Sum F) : IsFamily rec A ψ → IsUnitary A → IsArtinType ψ → ∃ M : ℕ, 0 < M ∧ ∀ v,
    (∀ a : CuspidalRepresentation F → Multiset ℂ, (∀ π ∈ A, π.1.2.HasSatakeParameters v (a π)) → ∀ α ∈ A.bind a, α ^ M = 1) ∧
    ∃ b : Multiset ℂ, (∀ α ∈ b, α ^ M = 1) ∧ ∀ (X : CompletedLFunctionResults.Aux F) s, CompletedLFunctionResults.InverseLocalLFactor₂ X ψ (.inl v) s = (b.map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod
  adic (ℓ n : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) :
    let a (r : Galois F ℂ n) : Galois F (PadicAlgCl ℓ) n := (GeneralLinearGroup.map ι.symm.toRingHom).comp r
    (∀ r : Galois F ℂ n, Continuous r → Geometric (a r) ∧ IsSemisimple (a r) ∧ ∀ ψ, Isobaric rec ψ .univ → (ψ.Gal r ↔ Matching ι (a r) ψ)) ∧
    ∀ (τ : Galois F (PadicAlgCl ℓ) n) ψ, Geometric τ → IsSemisimple τ → Isobaric rec ψ .univ → Matching ι τ ψ →
      [Isobaric rec ψ {0} ∧ IsArtinType ψ, ∃ r, τ = a r ∧ Continuous r ∧ ψ.Gal r, (Set.range τ).Finite, ∀ e, Field.HasWeights τ e (Multiset.replicate n 0)].TFAE
```


**L31872–31879**  `SectionsAndComplements.Close.SenTheory.EveryField`

```lean
def EveryField : Prop := ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), Continuous ρ →
  Nonempty (AlgebraicClosure F →+* PadicAlgCl ℓ) ∧ (∀ e, ∃ K r, IsLocal ρ e K r) ∧
  [FiniteInertia ρ,
    ∀ e, FontaineMazurTheory.HasSignedWeights ρ e (Multiset.replicate n 0),
    ∀ e K r, IsLocal ρ e K r → ∀ τ, PadicHodge.HasHT K.fixingSubgroup r τ (Multiset.replicate n 0),
    FontaineMazurTheory.IsDeRham ρ ∧ ∀ e K r, IsLocal ρ e K r → ∀ a, gradedPieceDim (deRhamEmbeddingPart K r 1) a = (Multiset.replicate n 0).count a].TFAE ∧
  ((Set.range ρ).Finite ↔ FinitelyRamified ρ ∧ ∀ e, FontaineMazurTheory.HasSignedWeights ρ e (Multiset.replicate n 0)) ∧
  ((Set.range ρ).Finite → IsSemisimple ρ)
```


**L31881–31887**  `SectionsAndComplements.Close.SenTheory.ContinuousRepresentationEquivalences`

```lean
def ContinuousRepresentationEquivalences : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ n : ℕ) [Fact ℓ.Prime],
  Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) ∧ Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ Nonempty (CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) ∧
  ∀ (i : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (τ : FunctorialOperations.Rep k ℓ n), Continuous τ →
    [∃ A, FunctorialOperations.Corresponds i σ τ A ∧ AutomorphicTensorProduct.Unit A ∧ Artin.IsArtinType A,
      ∃ ρ A, τ = Formal.adicRepOfComplex ρ σ ∧ Formal.Corresponds ρ A,
      (Set.range τ).Finite,
      FinitelyRamified τ ∧ ∀ e, FunctorialOperations.Weights i τ e (Multiset.replicate n 0)].TFAE
```


## Results.weights_zero_one_iff_abelian_varieties

**L37686–37690**  `Results.weights_zero_one_iff_abelian_varieties`

```lean
theorem weights_zero_one_iff_abelian_varieties : MainClauses.AbelianCuspForms.WeightsZeroOneIffAbelianVarieties ∧
    (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.AbelGeometry.Clauses ε rec F ∧ MainClauses.ArithmeticGeometry.Field.Example rec F ∧
      MainClauses.ArithmeticGeometry.Field.Pairs ε rec F ∧ MainClauses.ArithmeticGeometry.Field.Converse ε rec F) ∧
    MainClauses.ArithmeticGeometry.AbelianModularity.Forms ∧ AbelianMotives.ClassicalResults₂.WeightOneSystems.EveryPlace ∧ MainClauses.AbelianCuspForms.CitedAbelianVarietyFacts ∧
    ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], AbelianMotives.ClassicalResults₂.WeightOneSystems.FontaineMazurWeightsZeroOne k := sorry
```


**L1002–1002**  `CharactersWithLocalConditions.Qb`

```lean
abbrev Qb : Type := AlgebraicClosure ℚ
```


**L1008–1008**  `CharactersWithLocalConditions.Fld`

```lean
abbrev Fld : Type := IntermediateField ℚ Qb
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L19263–19263**  `MainClauses.AbelianCuspForms.CitedAbelianVarietyFacts`

```lean
def CitedAbelianVarietyFacts : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K), A.CitedProperties
```


**L19341–19341**  `MainClauses.AbelianCuspForms.WeightsZeroOneIffAbelianVarieties`

```lean
def WeightsZeroOneIffAbelianVarieties : Prop := GaloisFormAllNumberFields ∧ CorrespondenceAllNumberFields
```


**L24504–24505**  `MainClauses.ArithmeticGeometry.AbelianModularity.Forms`

```lean
def Forms : Prop := ∀ (k : Fld) [NumberField k], (∀ f : WeightForm k, ∃! π, Same f π) ∧ (∀ π : CF k, IsWeightOne π ↔ ∃ f, Same f π) ∧
  ∀ (f : WeightForm k) π, Same f π → π.rk = f.f.n ∧ (∀ τ, π.f.inf τ = f.l τ) ∧ ∀ P, MainClauses.AbelianCuspForms.Matches P f ↔ Belongs P π
```


**L24559–24560**  `MainClauses.ArithmeticGeometry.Field.Pairs`

```lean
def Pairs : Prop := ∀ P : Pair F ℂ, NumberField P.E ∧ ∃ (n : ℕ) (ψ : Fam F n), Belongs ε rec P ψ ∧ HasWeightsZeroOne ψ ∧ (∀ ψ' : Fam F n, Belongs ε rec P ψ' ↔ ψ.Iso ψ') ∧
  ∀ P', Belongs ε rec P' ψ ↔ P.Isogenous P'
```


**L24562–24562**  `MainClauses.ArithmeticGeometry.Field.Example`

```lean
def Example : Prop := ∃ (n : ℕ) (ψ : Fam F n) (π : AutomorphicRepresentation.Rep F n), π.Cuspidal ∧ π.Rec rec ψ ∧ π.HasCentralExponent₃ (-1 / 2) ∧ HasWeightsZeroOne ψ
```


**L24564–24568**  `MainClauses.ArithmeticGeometry.Field.Converse`

```lean
def Converse : Prop :=
  (∀ (n : ℕ) (ψ : Fam F n) (π : AutomorphicRepresentation.Rep F n), π.Cuspidal → π.Rec rec ψ → π.HasCentralExponent₃ (-1 / 2) → HasWeightsZeroOne ψ → ∃ P, Belongs ε rec P ψ) ∧
  ∀ (ℓ n : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (t : Rep F ℓ n), MainClauses.AbelianCuspForms.Irreducible t →
    ((∃ (P : Pair F (PadicAlgCl ℓ)) (d : ℕ), Constituent P.A P.φ d t) ↔ Geometric (dual t.toMonoidHom) ∧ IsPure ι (dual t.toMonoidHom) 1 ∧
      ∀ e h, HasWeights (dual t.toMonoidHom) e h → ∀ a ∈ h, a = 0 ∨ a = 1)
```


**L29367–29370**  `AbelianMotives.ClassicalResults₂.WeightOneSystems.FontaineMazurWeightsZeroOne`

```lean
def FontaineMazurWeightsZeroOne : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (c : Qb ≃ₐ[k] AlgebraicClosure k) (n : ℕ) (r : GaloisGroup k →* GL (Fin n) (PadicAlgCl ℓ)),
  IsGeometric r → MainClauses.ArithmeticGeometry.IsIrreducible r → (∀ e h, HasWeights (r.comp c.autCongr.toMonoidHom) e h → ∀ a ∈ h, a = 0 ∨ a = 1) → (Set.range r).Finite ∨
    (Set.range fun g => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter (AlgebraicClosure k) ℓ g.toRingEquiv) • (r g).val).Finite ∨
    ∃ (P : Pair k (PadicAlgCl ℓ)) (d : ℕ) (t : Rep k ℓ n), Constituent P.A P.φ d t ∧ r = dual t.toMonoidHom
```


**L29384–29385**  `AbelianMotives.ClassicalResults₂.WeightOneSystems.EveryPlace`

```lean
def EveryPlace : Prop := ∀ (k : Fld) [NumberField k], Exist k ∧
  (∀ (P : Pair k ℂ) π, Belongs P π → (∀ v, EulerFactorsAt P π v ∧ LocalGlobalCompatibilityAt P π v) ∧ Weights P π) ∧ (∀ A : AbelianVariety k, HasseWeil A) ∧ ∀ P : Pair k ℂ, ProductFormula P
```


**L33885–33885**  `MainClauses.ArithmeticGeometry.AbelGeometry.Clauses`

```lean
def Clauses : Prop := Comparison F ∧ Modularity ε rec F ∧ Pairs ε rec F ∧ FontaineMazur F ∧ Forms ε rec F
```


## Results.hasse_weil_smooth_proper

**L37692–37697**  `Results.hasse_weil_smooth_proper`

```lean
theorem hasse_weil_smooth_proper : (∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], MainClauses.ArithmeticGeometry.Field.HasseWeilSerre ε rec F) ∧ MainClauses.ArithmeticGeometry.Projector.Result ∧
    (MainClauses.ArithmeticGeometry.Chow.MotiveResult ∧ MainClauses.ArithmeticGeometry.Chow.TensorResult) ∧
    (MainClauses.ArithmeticGeometry.Proper.GoodReduction ∧
      MainClauses.ArithmeticGeometry.Complete.Result ∧ MainClauses.ArithmeticGeometry.ProperChow.Result ∧ MainClauses.ArithmeticGeometry.FiniteType.Whole) ∧
    ∀ (k : CharactersWithLocalConditions.Fld) (X : AlgebraicGeometry.Scheme.{0}) (f : X ⟶ AlgebraicGeometry.Spec (.of k)) (d : ℕ),
      ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f → ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d (CategoryTheory.Limits.pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) := sorry
```


**L1002–1002**  `CharactersWithLocalConditions.Qb`

```lean
abbrev Qb : Type := AlgebraicClosure ℚ
```


**L1008–1008**  `CharactersWithLocalConditions.Fld`

```lean
abbrev Fld : Type := IntermediateField ℚ Qb
```


**L6346–6346**  `UnitarySimilitudeShimura.Sp`

```lean
abbrev Sp (R : Type) [CommRing R] : SmallScheme₃ := Spec (CommRingCat.of R)
```


**L6348–6349**  `UnitarySimilitudeShimura.spectrumMap₂`

```lean
abbrev spectrumMap₂ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) : Sp S ⟶ Sp R :=
  Spec.map (CommRingCat.ofHom φ)
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L9620–9622**  `ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety`

```lean
def IsVariety (d : ℕ) {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) : Prop :=
  SmoothOfRelativeDimension d f ∧ ∃ (n : ℕ) (e : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
    IsClosedImmersion e ∧ e ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = f
```


**L24290–24291**  `MainClauses.ArithmeticGeometry.Field.HasseWeilSerre`

```lean
def HasseWeilSerre : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∃ b P, IsWeilSystem d f b P ∧
  ∀ i, ∃ (ψ : Fam F (b i)) (D : Factors F) (m : ℕ), IsLFunctionOfCohomology ε rec ψ D m d f (P i) i
```


**L24450–24453**  `MainClauses.ArithmeticGeometry.Projector.Result`

```lean
def Result : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ LocalConstantsAreDeligne ∧
  (∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (π : AutomorphicTensorProduct.CF F),
    (∀ v, π.f.IsLoc v (π.f.loc v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.f.1 (π.f.parR v)) ∧ ∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.f.1 (π.f.parC v)) ∧
  (∀ (ℓ : ℕ) [Fact ℓ.Prime], UnitarySimilitudeShimura.WeilCoh (EtaleCohomologyTheory.W ℓ)) ∧ Endomorphisms ∧ Correspondences ∧ Traces
```


**L26068–26068**  `MainClauses.ArithmeticGeometry.Chow.MotiveResult`

```lean
def MotiveResult : Prop := RingResult ∧ Laws ∧ Pushforward ∧ Roofs ∧ HomologicalMotiveRealisations ∧ Automorphy
```


**L26430–26433**  `MainClauses.ArithmeticGeometry.Chow.TensorResult`

```lean
def TensorResult : Prop := Kunneth ∧ ∀ (k : CharactersWithLocalConditions.Fld) (E : Type) [Field E] [CharZero E],
  ∃ (_ : Category.{0} (Motive k E)) (_ : Preadditive (Motive k E)) (_ : Linear E (Motive k E)) (_ : MonoidalCategory (Motive k E)) (_ : HasBinaryBiproducts (Motive k E))
    (_ : SymmetricCategory (Motive k E)) (φ : _) (Q : _), IsTensorCategory (k := k) (E := E) φ Q ∧
      ∀ [NumberField k], (∃ h c, IsMotiveOf φ Q h c) ∧ ∀ [NumberField E] (τ : E →+* ℂ), ∃! A, IsReciprocity (k := k) τ A
```


**L26765–26767**  `MainClauses.ArithmeticGeometry.Proper.GoodReduction`

```lean
def GoodReduction : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ i, ∃ b, HasBettiNumber CharactersWithLocalConditions.Qb f i b ∧ (2 * d < i → b = 0) ∧
    ∃ A U D m, IsLFunctionOutside (HasGoodReduction d f) f (b := b) i A U D m
```


**L26884–26885**  `MainClauses.ArithmeticGeometry.Complete.Result`

```lean
def Result : Prop := Endomorphisms ∧ Traces ∧ ∀ (F : Type) [Field F] [NumberField F], Rest.Proj.Traces F ∧ Duality F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  Rest.Proj.Endomorphisms ε rec F ∧ EndomorphismsOver ε rec F ∧ Motives ε rec F ∧ Twists ε rec F ∧ TateTwistSubquotients ε rec F ∧ GoodReduction ε rec F
```


**L26957–26959**  `MainClauses.ArithmeticGeometry.ProperChow.Result`

```lean
def Result : Prop := Duality ∧ Examples ∧ Motive ∧ Roofs ∧ Traces ∧ Motives ∧ Endomorphisms ∧
  ∀ (F : Type) [Field F] [NumberField F], Rest.Proj.Traces F ∧ Complete.Duality F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → EndomorphismsOver ε rec F ∧
    Complete.Motives ε rec F ∧ Complete.Twists ε rec F ∧ Complete.TateTwistSubquotients ε rec F ∧ Complete.GoodReduction ε rec F
```


**L35320–35321**  `MainClauses.ArithmeticGeometry.FiniteType.Whole`

```lean
def Whole : Prop := Result ∧ ∀ (F : Type) [Field F] [NumberField F], Geometric F ∧ Compactifications F ∧ EquivariantCompactifications F ∧ Traces F ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → IsotypicParts ε rec F
```


## Results.section_conjecture_theorem

**L37699–37723**  `Results.section_conjecture_theorem`

```lean
theorem section_conjecture_theorem : (SectionsAndComplements.SectionConjecture ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ X : CategoryTheory.Over (AlgebraicGeometry.Spec (.of K)),
      AlgebraicGeometry.SmoothOfRelativeDimension 1 X.hom ∧ AlgebraicGeometry.IsProper X.hom ∧ AlgebraicGeometry.GeometricallyConnected X.hom ∧ 2 ≤ SectionsAndComplements.genus X) ∧
    (SectionsAndComplements.OpenConjecture ∧ SectionsAndComplements.BirationalConjecture) ∧
    MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.ReciprocityLaw ∧ MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LawComplements ∧ MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LocalLaw ∧
    (MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LawWithoutRamification ∧ MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.OnePlaceCriterion ∧ MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.SmoothOrNodal ∧ MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.HodgeTateComplements) ∧
    MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.BothCasesOccur ∧ MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.EntirenessCriterion ∧
    MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectTheorem ∧ MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectArtinValues ∧ MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntirenessCriterion ∧
    MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.LGroupTheorem ∧ MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.CurvesAreParameters ∧
    MainClauses.AnabelianReciprocity.Forms.SpectralDecomposition ∧ MainClauses.AnabelianReciprocity.Forms.MultiplicityOne ∧
    MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.IharaIsomorphism ∧
    (MainClauses.AnabelianReciprocity.ProP.ProPLawAtEveryPrime ∧ MainClauses.AnabelianReciprocity.ProP.CurvesAreGeometric ∧
      ∀ (p g : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K], 2 ≤ g →
        (∃ X : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension K, MainClauses.AnabelianReciprocity.ProP.IsProSurfaceGroup p g X.Δ ∧ MainClauses.AnabelianReciprocity.ProP.IsGeometric p X) ∧
        ∃ X : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension K, MainClauses.AnabelianReciprocity.ProP.IsProSurfaceGroup p g X.Δ ∧ (∀ v, MainClauses.AnabelianReciprocity.ProP.IsUnramifiedAt X v) ∧ ¬ MainClauses.AnabelianReciprocity.ProP.IsGeometric p X) ∧
    (MainClauses.AnabelianReciprocity.ProP.ProPLawWithCuspsAtEveryPrime ∧ MainClauses.AnabelianReciprocity.ProP.PuncturedCurvesAreGeometric ∧
      MainClauses.AnabelianReciprocity.ProP.PuncturedCurveIsUnique ∧ MainClauses.AnabelianReciprocity.ProP.BothCasesOccurWithCusps) ∧
    (MainClauses.AnabelianReciprocity.Tower.MetabelianTheorem ∧ MainClauses.AnabelianReciprocity.Tower.LiftingTheorem ∧ MainClauses.AnabelianReciprocity.Tower.LimitTheorem ∧ MainClauses.AnabelianReciprocity.Tower.OuterActionTheorem ∧
      MainClauses.AnabelianReciprocity.Tower.ExampleTheorem ∧ MainClauses.AnabelianReciprocity.Tower.EigenformTheorem ∧ MainClauses.AnabelianReciprocity.Tower.AutomorphyTheorem ∧ MainClauses.AnabelianReciprocity.Tower.DeterminationTheorem ∧
      MainClauses.AnabelianReciprocity.Tower.TowerTheorem ∧ MainClauses.AnabelianReciprocity.Tower.CurveTheorem ∧ MainClauses.AnabelianReciprocity.Tower.DeRhamCriterion ∧ MainClauses.AnabelianReciprocity.Tower.FullCurveTheorem ∧
      MainClauses.AnabelianReciprocity.Tower.MultiplierTheorem ∧ MainClauses.AnabelianReciprocity.Tower.TowerExistenceTheorem ∧ MainClauses.AnabelianReciprocity.Tower.NormalisationTheorem ∧ MainClauses.AnabelianReciprocity.Tower.NormalisationExampleTheorem ∧
      MainClauses.AnabelianReciprocity.Tower.ExactMatchingTheorem ∧ MainClauses.AnabelianReciprocity.Tower.ExactTowerTheorem ∧ MainClauses.AnabelianReciprocity.Tower.ExactCurveTheorem ∧
      MainClauses.AnabelianReciprocity.Tower.AsymmetricCurveTheorem ∧ MainClauses.AnabelianReciprocity.Tower.AsymmetricTowerTheorem) ∧
    (MainClauses.AnabelianReciprocity.ProP.ClosedProPReciprocityAtEveryPrime ∧ MainClauses.AnabelianReciprocity.ProP.CurveIsUnique ∧
      MainClauses.AnabelianReciprocity.ProP.EigenformsAreCurves ∧ MainClauses.AnabelianReciprocity.ProP.AsymmetricEigenformsAreCurves ∧
      MainClauses.AnabelianReciprocity.ProP.ProPReciprocityAtEveryPrime ∧ MainClauses.AnabelianReciprocity.ProP.CurveIsUniqueUpToUniqueIso) := sorry
```


**L29437–29437**  `SectionsAndComplements.genus`

```lean
def genus : Cardinal := Module.rank K (forms X)
```


**L29499–29501**  `SectionsAndComplements.SectionConjecture`

```lean
def SectionConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom], 2 ≤ genus X → Conclusion X
```


**L29527–29527**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Place`

```lean
abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
```


**L29580–29591**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension`

```lean
structure Extension (K : Type) [Field K] where
  E : Type
  [group : Group E]
  [topology : TopologicalSpace E]
  [isTopologicalGroup : IsTopologicalGroup E]
  [compact : CompactSpace E]
  [t2 : T2Space E]
  [totallyDisconnected : TotallyDisconnectedSpace E]
  proj : E →* GaloisGroup K
  continuous : Continuous proj
  surjective : Function.Surjective proj
  cuspGroups : Set (Subgroup E)
```


**L29581–29581**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension.E`

```lean
  E : Type
```


**L29582–29582**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension.group`

```lean
  [group : Group E]
```


**L29583–29583**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension.topology`

```lean
  [topology : TopologicalSpace E]
```


**L29599–29599**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension.Δ`

```lean
abbrev Δ : Subgroup X.E := X.proj.ker
```


**L29796–29797**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.ReciprocityLaw`

```lean
def ReciprocityLaw : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.Reciprocity
```


**L29799–29801**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.BothCasesOccur`

```lean
def BothCasesOccur : Prop :=
  ∀ g n : ℕ, 2 < 2 * g + n → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (X X' : Extension K),
    X.IsHyperbolic ∧ X.HasType g n ∧ X.IsCurve ∧ X'.IsHyperbolic ∧ X'.HasType g n ∧ ¬ X'.IsCurve
```


**L29930–29931**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.EntirenessCriterion`

```lean
def EntirenessCriterion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic → X.Entireness
```


**L30131–30133**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectTheorem`

```lean
def LObjectTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ, X.HasLObject ε
```


**L30184–30194**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectArtinValues`

```lean
def LObjectArtinValues : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] [LinearOrder (Place K)] (e : Place K → X.E) x,
    X.IsLObject (ℓ := ℓ) (X.proj ∘ e) x →
  ∀ (k : Type) [NormedField k] [NormedAlgebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k] [Algebra ℤ_[ℓ] k]
    [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] k] (N : OpenNormalSubgroup X.E) (d : ℕ)
    (η : X.E ⧸ N.toSubgroup →* Matrix (Fin d) (Fin d) k),
  ∃ Q : Place K → Fin 3 → k[X],
    (∀ v (i : Fin 3), X.HasCohomologyPolynomial (η.comp (QuotientGroup.mk' _)) i (e v) (Q v i)) ∧
    HasValue x (MonoidAlgebra.lift ℤ_[ℓ] _ _ η ∘ CompletedGroupRing.component ℓ N)
      (eulerProduct fun v => (Q v 1 : k⟦X⟧) * ((Q v 0 : k⟦X⟧) * (Q v 2 : k⟦X⟧))⁻¹)
```


**L30455–30461**  `MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.LGroupTheorem`

```lean
structure LGroupTheorem : Prop where
  drinfeld : ∀ m f φ m' f' φ', IsDrinfeldPair m f φ → IsDrinfeldPair m' f' φ' →
    outer φ = outer φ' → m = m' ∧ f = f'
  tripod : admissible 0 3 = grothendieckTeichmuller ∧ ∀ s ∈ admissible 0 3, TripodValue s s
  group : ∀ g n, 2 < 2 * g + n → GroupTheory g n
  galois : ∀ (K : Type) [Field K] [CharZero K], Nonempty (algebraicClosure ℚ ℂ →+* AlgebraicClosure K) ∧
    ∀ g n (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure K), 2 < 2 * g + n → GaloisTheory g n θ
```


**L30478–30485**  `MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.IharaIsomorphism`

```lean
structure IharaIsomorphism : Prop where
  nonempty : Nonempty (algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ)
  galoisGroup : ∀ θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ,
    ∃ (GT : Subgroup (Out Tripod)) (ι : AnabelianReciprocityLaw.GaloisGroup ℚ ≃ₜ* GT),
      GT = grothendieckTeichmuller ∧ ∀ σ t, IharaValue θ σ t ↔ ι σ = t
  projection : ∀ (g n : ℕ) (θ : algebraicClosure ℚ ℂ →+* AlgebraicClosure ℚ), 2 < 2 * g + n →
    ∃ (L : Subgroup (Out (ProSurface g n) × AnabelianReciprocityLaw.GaloisGroup ℚ)) (𝒢 : Subgroup (Out (ProSurface g n)))
      (p : L ≃ₜ* 𝒢), L = lGroup g n θ ∧ 𝒢 = admissible g n ∧ ∀ x, (p x).val = x.val.fst
```


**L30738–30740**  `MainClauses.AnabelianReciprocity.Forms.SpectralDecomposition`

```lean
def SpectralDecomposition : Prop :=
  ∀ g p : ℕ, 2 ≤ g → p.Prime → Nonempty (Curve g) ∧ (∃ P, IsProSurfaceGroup p g P) ∧
    ∀ P, IsProSurfaceGroup p g P → ∀ᶠ k in Filter.atTop, Decomposition g P k
```


**L31565–31565**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LawComplements`

```lean
def LawComplements : Prop := ∀ (K : Type) [Field K] [NumberField K], ComplementsOver K
```


**L31624–31628**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntirenessCriterion`

```lean
def LObjectEntirenessCriterion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
  ∀ (p : ℕ) [Fact p.Prime] (ε : GaloisGroup K →ₜ* ℤ_[p]ˣ), X.HasLObject ε →
  ∀ [LinearOrder (Place K)] φ, (∀ v, IsFrobenius v (φ v)) →
  ∀ x, X.IsLObject φ x → X.LObjectEntireness ε x
```


**L35081–35083**  `SectionsAndComplements.OpenConjecture`

```lean
def OpenConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (U X : Over (Spec (.of K))) (j : U ⟶ X) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] [IsOpenImmersion j.left] [IsIntegral U.left], 2 < 2 * genus X + cuspDegree j → OpenConclusion j
```


**L35102–35104**  `SectionsAndComplements.BirationalConjecture`

```lean
def BirationalConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] [IsIntegral X.left] (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (Fld X)), BirationalConclusion ι
```


**L35431–35433**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LocalLaw`

```lean
def LocalLaw : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (g : ℕ),
    p ≠ 2 → 2 ≤ g → LocalLawOver p K g
```


**L35587–35591**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LawWithoutRamification`

```lean
def LawWithoutRamification : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    [X.IsCurve, ∀ᶠ v : Place K in cofinite, X.IsCurveOver (v.adicCompletion K),
      (∀ᶠ v in cofinite, X.WeightsAt v) ∧
        ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), ∀ (Y : X.Level) (V : Y.Layer ℓ), ¬ HasCoinvariants V.ρ].TFAE
```


**L35593–35596**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.OnePlaceCriterion`

```lean
def OnePlaceCriterion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (g n : ℕ) (a b : Fin g → X.Δ)
    (c : Fin n → X.Δ), 2 < 2 * g + n → IsSurfacePresentation a b c →
    ((∃ C, (X.withCusps C).IsCurve) ↔ X.IsHodgeTate ∧ ∃ C, (X.withCusps C).IsCurveAtOnePlace)
```


**L35598–35601**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.SmoothOrNodal`

```lean
def SmoothOrNodal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime], X.IsHyperbolic →
    X.IsHodgeTate → p ≠ 2 → X.HodgeTateAt p → X.HasWeightOneAt p →
    (X.IsCurve ↔ ¬ X.IsNodalCurve) ∧ (X.IsCurve ↔ ¬ X.HasFiniteOrbit)
```


**L35603–35607**  `MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.HodgeTateComplements`

```lean
def HodgeTateComplements : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (g n : ℕ), 2 < 2 * g + n → X.HasType g n →
    (∀ R : OpenSubgroup X.E, ∃ Y : (X.withCusps ∅).Level, Y.R = R ∧
      ∀ (p : ℕ) [Fact p.Prime], Nonempty (Y.Layer p)) ∧
    (X.IsCurve → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → X.HodgeTateAt p ∧ X.HasWeightOneAt p)
```


**L35655–35656**  `MainClauses.AnabelianReciprocity.Forms.MultiplicityOne`

```lean
def MultiplicityOne : Prop :=
  ∀ g p : ℕ, 2 ≤ g → p.Prime → ∀ P, IsProSurfaceGroup p g P → ∀ᶠ k in Filter.atTop, EachOnce g P k
```


**L35706–35706**  `MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.CurvesAreParameters`

```lean
def CurvesAreParameters : Prop := ∀ (K : Type) [Field K] [CharZero K] (C : SmoothCurve K), GivenCurve C
```


**L36080–36084**  `MainClauses.AnabelianReciprocity.ProP.IsProSurfaceGroup`

```lean
def IsProSurfaceGroup (g : ℕ) (P : Type) [Group P] [TopologicalSpace P] : Prop :=
  (∀ N : OpenNormalSubgroup P, IsPGroup p (P ⧸ N.toSubgroup)) ∧
    ∃ a b : Fin g → P, surfaceWord a b ![] = 1 ∧
      ∀ (Q : Type) [Group Q] [Finite Q] (a' b' : Fin g → Q), IsPGroup p Q →
        surfaceWord a' b' ![] = 1 → ∃! f : P →* Q, IsLocallyConstant f ∧ f ∘ a = a' ∧ f ∘ b = b'
```


**L36101–36102**  `MainClauses.AnabelianReciprocity.ProP.IsUnramifiedAt`

```lean
def IsUnramifiedAt (v : Place K) : Prop :=
  ∀ e : X.E, IsInertia v (X.proj e) → ∃ d ∈ X.Δ, ∀ x ∈ X.Δ, e * x * e⁻¹ = d * x * d⁻¹
```


**L36104–36106**  `MainClauses.AnabelianReciprocity.ProP.IsGeometric`

```lean
def IsGeometric : Prop :=
  (∀ᶠ v in cofinite, IsUnramifiedAt X v) ∧ ∀ v : Place K, (p : 𝓞 K) ∈ v.asIdeal →
    ∃ θ : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K), IsCurveAlong p X θ
```


**L36108–36110**  `MainClauses.AnabelianReciprocity.ProP.CurvesAreGeometric`

```lean
def CurvesAreGeometric : Prop :=
  ∀ (p g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), p.Prime → 2 ≤ g →
    IsProSurfaceGroup p g X.Δ → IsCurve p X → IsGeometric p X
```


**L36304–36311**  `MainClauses.AnabelianReciprocity.Tower.MetabelianTheorem`

```lean
def MetabelianTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G) (X : Level p g 1 G),
    2 ≤ g → 4 * g - 1 ≤ p → X.LiesOver ρ →
    (∀ L : Lift X, IsIntegralFamily ρ X L.family) ∧
    ∀ V, IsIntegralFamily ρ X V → IsUnimodular ρ X V →
      (∃ L : Lift X, Agree X V L.family ∧ ∀ L' : Lift X, Agree X V L'.family → L.Isomorphic L') ∧
      ∀ χ : X.kernel →* PadicAlgCl p, IsOpen (χ.ker : Set X.kernel) → χ ≠ 1 →
        IsIrreducibleCharacter (characterStabilizer χ) (2 * g - 2) (V.member χ)
```


**L36313–36321**  `MainClauses.AnabelianReciprocity.Tower.LiftingTheorem`

```lean
def LiftingTheorem : Prop :=
  ∀ (p g k : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G)
    (X : Level p g k G), 2 ≤ g → 4 * g - 1 ≤ p → 2 ≤ k → X.LiesOver ρ →
    (∀ L : Lift X, IsIntegralFamily ρ X L.family) ∧
    ∀ V, IsIntegralFamily ρ X V →
      (∃ L : Lift X, IsGenericTwist X V L.family ∧
        ∀ L' : Lift X, IsGenericTwist X V L'.family → L.Isomorphic L') ∧
      ∀ U : Cover X, Generically U.subgroup fun χ => IsIrreducibleCharacter (characterStabilizer χ)
        ((2 * g - 2) * U.subgroup.relIndex X.kernel) (V.member χ)
```


**L36332–36337**  `MainClauses.AnabelianReciprocity.Tower.LimitTheorem`

```lean
def LimitTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}),
    (∀ Φ : Extension (SurfaceGroup p g) G, ∃ C : Chain p g G, Nonempty (C.Cone Φ)) ∧
    ∀ C : Chain p g G, ∃ (Φ : Extension (SurfaceGroup p g) G) (c : C.Cone Φ),
      ∀ (Φ' : Extension (SurfaceGroup p g) G) (c' : C.Cone Φ'),
        ∃ f : Φ.group ≃ₜ* Φ'.group, ∀ k y, (c'.toLevel k).hom (f y) = (c.toLevel k).hom y
```


**L36446–36448**  `MainClauses.AnabelianReciprocity.ProP.PuncturedCurvesAreGeometric`

```lean
def PuncturedCurvesAreGeometric : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), p.Prime →
    IsProHyperbolic p X → IsPuncturedCurve p X → IsGeometricWithCusps p X
```


**L36450–36452**  `MainClauses.AnabelianReciprocity.ProP.PuncturedCurveIsUnique`

```lean
def PuncturedCurveIsUnique : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K) (C C' : Over (Spec (.of K))), p.Prime →
    IsProHyperbolic p X → IsGroupOfCurve p X (.id K _) C → IsGroupOfCurve p X (.id K _) C' → Nonempty (C ≅ C')
```


**L36454–36457**  `MainClauses.AnabelianReciprocity.ProP.BothCasesOccurWithCusps`

```lean
def BothCasesOccurWithCusps : Prop :=
  ∀ p g n : ℕ, p.Prime → 2 < 2 * g + n → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (X X' : Extension K),
    IsProHyperbolic p X ∧ HasProType p X g n ∧ IsPuncturedCurve p X ∧
    IsProHyperbolic p X' ∧ HasProType p X' g n ∧ (∀ v, IsUnramifiedAt X' v) ∧ ¬ IsPuncturedCurve p X'
```


**L36529–36532**  `MainClauses.AnabelianReciprocity.Tower.OuterActionTheorem`

```lean
def OuterActionTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}), 2 ≤ g →
    ExtensionsAreOuterActions (SurfaceGroup p g) G ∧ ∀ k, 2 ≤ k →
      ExtensionsAreOuterActions (SurfaceGroup p g ⧸ derived (⊤ : Subgroup (SurfaceGroup p g)) k) G
```


**L36534–36537**  `MainClauses.AnabelianReciprocity.Tower.ExampleTheorem`

```lean
def ExampleTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime], 2 ≤ g → ∃ (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G),
    (∃ Φ : Extension (SurfaceGroup p g) G, Φ.LiesOver ρ) ∧
      ∀ k, 1 ≤ k → ∃ X : Level p g k G, X.LiesOver ρ ∧ Nonempty (Lift X)
```


**L36563–36565**  `MainClauses.AnabelianReciprocity.Tower.DeRhamCriterion`

```lean
def DeRhamCriterion : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p n : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : AnabelianReciprocityLaw.GaloisGroup L →ₜ* GL (Fin n) ℚ_[p]), AnabelianReciprocityLaw.HasWeilNumbers ρ ↔ HasDeRhamConstituents ι ρ
```


**L36776–36784**  `MainClauses.AnabelianReciprocity.Tower.EigenformTheorem`

```lean
def EigenformTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g k : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)) (X : Level p g k (galoisGroup K)) (π : Form X),
    2 ≤ g → 4 * g - 1 ≤ p → 1 ≤ k → ρ.IsCyclotomic → X.LiesOver ρ → π.IsEigenform ι ρ →
    (∃ L : Lift X, π.MatchesUpToTwist ι ρ L.family ∧
      ∀ L' : Lift X, π.MatchesUpToTwist ι ρ L'.family → L.Isomorphic L') ∧
    (∀ U : Cover X, Generically U.subgroup fun χ =>
      ∀ i, (π.system.type i).Contains χ → (π.component i).length = 1) ∧
    (k = 1 → ∀ i, ¬ (π.system.type i).IsTrivialOn X.kernel → (π.component i).length = 1)
```


**L36786–36793**  `MainClauses.AnabelianReciprocity.Tower.AutomorphyTheorem`

```lean
def AutomorphyTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)), 2 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∀ (X : Level p g 1 (galoisGroup K)) (L : Lift X), X.LiesOver ρ →
      ((∃ π : Form X, π.IsEigenform ι ρ ∧ π.Matches ι L.family) ↔
        IsUnimodular ρ X L.family ∧ L.HasWeilLayers)) ∧
    ∀ (k : ℕ) (X : Level p g k (galoisGroup K)) (L : Lift X), 2 ≤ k → X.LiesOver ρ →
      ((∃ π : Form X, π.IsEigenform ι ρ ∧ π.Matches ι L.family) ↔ L.HasWeilLayers)
```


**L36795–36803**  `MainClauses.AnabelianReciprocity.Tower.DeterminationTheorem`

```lean
def DeterminationTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)) (T T' : FormTower ι ρ),
    2 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∃ f : (T'.chain.level 0).Surjection (T.chain.level 0), Function.Injective f.hom) ∧
    ∀ (k : ℕ) (f : (T'.chain.level k).Surjection (T.chain.level k)), Function.Injective f.hom →
      (T.form k).IsExtendedBy ι (T'.form k) f →
      ∃ f' : (T'.chain.level (k + 1)).Surjection (T.chain.level (k + 1)), Function.Injective f'.hom ∧
        ∀ y, (T.chain.down k).hom (f'.hom y) = f.hom ((T'.chain.down k).hom y)
```


**L36805–36813**  `MainClauses.AnabelianReciprocity.Tower.TowerTheorem`

```lean
def TowerTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)), 2 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∀ T : FormTower ι ρ, ∃ (Φ : GaloisAction K p g) (c : T.chain.Cone Φ), Φ.LiesOver ρ ∧
      ∀ k, (T.form k).MatchesUpToTwist ι ρ ((c.toLevel k).family p)) ∧
    (∀ Φ : GaloisAction K p g, (∃ T : FormTower ι ρ, T.IsNormalised ∧ Φ.IsLimit T) ↔
      Φ.LiesOver ρ ∧ Φ.HasUnimodularFamily ρ ∧ Φ.HasWeilLayers) ∧
    ∀ (T T' : FormTower ι ρ) (Φ Φ' : GaloisAction K p g), T.IsNormalised → T'.IsNormalised →
      Φ.IsLimit T → Φ'.IsLimit T' → (T.Isomorphic T' ↔ Φ.Isomorphic Φ')
```


**L36815–36821**  `MainClauses.AnabelianReciprocity.Tower.CurveTheorem`

```lean
def CurveTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (Y : AnabelianReciprocityLaw.Extension K),
    2 ≤ g → 4 * g - 1 ≤ p → Y.HasType g 0 → Y.IsCurve →
    (∃ Φ : GaloisAction K p g, Φ.IsQuotient Y) ∧
    ∀ (Φ : GaloisAction K p g) (ι : PadicAlgCl p ≃+* ℂ) (ρ : FullRepresentation p g (galoisGroup K)),
      Φ.IsQuotient Y → ρ.IsCyclotomic → Φ.LiesOver ρ →
      ∃ T : FormTower ι ρ, T.IsNormalised ∧ Φ.IsLimit T
```


**L36839–36842**  `MainClauses.AnabelianReciprocity.Tower.FullCurveTheorem`

```lean
def FullCurveTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime], 2 ≤ g → 5 ≤ p →
    ∃ (Y : AnabelianReciprocityLaw.Extension K) (Φ : GaloisAction K p g) (ρ : FullRepresentation p g (galoisGroup K)),
      Y.HasType g 0 ∧ Y.IsCurve ∧ Φ.IsQuotient Y ∧ Φ.LiesOver ρ
```


**L36844–36847**  `MainClauses.AnabelianReciprocity.Tower.MultiplierTheorem`

```lean
def MultiplierTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (Y : AnabelianReciprocityLaw.Extension K)
    (Φ : GaloisAction K p g) (ρ : FullRepresentation p g (galoisGroup K)),
    2 ≤ g → Y.HasType g 0 → Y.IsCurve → Φ.IsQuotient Y → Φ.LiesOver ρ → ρ.IsCyclotomic
```


**L36849–36852**  `MainClauses.AnabelianReciprocity.Tower.TowerExistenceTheorem`

```lean
def TowerExistenceTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime], 2 ≤ g → 4 * g - 1 ≤ p →
    Nonempty (PadicAlgCl p ≃+* ℂ) ∧ ∃ ρ : FullRepresentation p g (galoisGroup K), ρ.IsCyclotomic ∧
      ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ T : FormTower ι ρ, T.IsNormalised
```


**L36885–36893**  `MainClauses.AnabelianReciprocity.Tower.NormalisationTheorem`

```lean
def NormalisationTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G) (C : Chain p g G)
    (V : ∀ k, Family p (C.level k).group), 3 ≤ g → 4 * g - 1 ≤ p →
    (∃ γ, ¬ IsOfFinOrder (ρ.multiplier γ)) → (C.level 0).LiesOver ρ → (C.level 1).IsAsymmetric ρ →
    (∀ k, IsIntegralFamily ρ (C.level k) (V k) ∧ HasNonzeroWeights (C.level k) (V k) ∧
      IsGenericTwist (C.level k) (V k) ((C.down k).family p)) →
    (∀ k (N : Subgroup (C.level k).group) [N.Normal], IsOpenIn N (C.level k).kernel →
      ∀ e, V (k + 1) (N.comap (C.down k).hom.toMonoidHom) e = V k N ((C.down k).hom e)) →
    ∀ k, Agree (C.level k) (V k) ((C.down k).family p)
```


**L36915–36923**  `MainClauses.AnabelianReciprocity.Tower.ExactMatchingTheorem`

```lean
def ExactMatchingTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)) (T : FormTower ι ρ),
    3 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic → T.IsAsymmetric →
    T.IsNormalised ∧ ∀ (Φ : GaloisAction K p g) (c : T.chain.Cone Φ),
      (∀ k, (T.form k).Matches ι ((c.toLevel k).family p)) ∧
      ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel →
        ∃ (k : ℕ) (M : Subgroup (T.chain.level k).group), M.Normal ∧
          IsOpenIn M (T.chain.level k).kernel ∧ M.comap (c.toLevel k).hom.toMonoidHom = N
```


**L36925–36933**  `MainClauses.AnabelianReciprocity.Tower.ExactTowerTheorem`

```lean
def ExactTowerTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)), 3 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∀ T : FormTower ι ρ, (∃ Φ : GaloisAction K p g, Φ.IsLimit T) ∧
      ∀ Φ : GaloisAction K p g, Φ.IsLimit T → (Φ.IsAsymmetric ρ ↔ T.IsAsymmetric)) ∧
    (∀ Φ : GaloisAction K p g, (∃ T : FormTower ι ρ, T.IsAsymmetric ∧ Φ.IsLimit T) ↔
      Φ.IsAsymmetric ρ ∧ Φ.LiesOver ρ ∧ Φ.HasUnimodularFamily ρ ∧ Φ.HasWeilLayers) ∧
    ∀ (T T' : FormTower ι ρ) (Φ Φ' : GaloisAction K p g), T.IsAsymmetric → T'.IsAsymmetric →
      Φ.IsLimit T → Φ'.IsLimit T' → (T.Isomorphic T' ↔ Φ.Isomorphic Φ')
```


**L36935–36941**  `MainClauses.AnabelianReciprocity.Tower.ExactCurveTheorem`

```lean
def ExactCurveTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)) (Y : AnabelianReciprocityLaw.Extension K) (Φ : GaloisAction K p g),
    3 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic → Y.HasType g 0 → Y.IsCurve → Φ.IsQuotient Y →
    Φ.LiesOver ρ → Φ.IsAsymmetric ρ →
    ∃ T : FormTower ι ρ, Φ.IsLimit T ∧ ∀ (T' : FormTower ι ρ) (Φ' : GaloisAction K p g),
      Φ'.IsQuotient Y → Φ'.IsLimit T' → T.Isomorphic T'
```


**L36954–36964**  `MainClauses.AnabelianReciprocity.Tower.NormalisationExampleTheorem`

```lean
def NormalisationExampleTheorem : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime], 3 ≤ g → 4 * g - 1 ≤ p →
    ∃ (G : ProfiniteGrp.{0}) (ρ : FullRepresentation p g G), (∃ γ, ¬ IsOfFinOrder (ρ.multiplier γ)) ∧
      (∃ Φ : Extension (SurfaceGroup p g) G,
        Φ.LiesOver ρ ∧ Φ.IsAsymmetric ρ ∧ HasNonzeroWeights Φ (homologyTrace p)) ∧
      ∃ (C : Chain p g G) (V : ∀ k, Family p (C.level k).group),
        (C.level 0).LiesOver ρ ∧ (C.level 1).IsAsymmetric ρ ∧
        (∀ k, IsIntegralFamily ρ (C.level k) (V k) ∧ HasNonzeroWeights (C.level k) (V k) ∧
          IsGenericTwist (C.level k) (V k) ((C.down k).family p)) ∧
        ∀ k (N : Subgroup (C.level k).group) [N.Normal], IsOpenIn N (C.level k).kernel →
          ∀ e, V (k + 1) (N.comap (C.down k).hom.toMonoidHom) e = V k N ((C.down k).hom e)
```


**L36981–36985**  `MainClauses.AnabelianReciprocity.Tower.AsymmetricCurveTheorem`

```lean
def AsymmetricCurveTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime], 3 ≤ g → 4 * g - 1 ≤ p →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (Y : AnabelianReciprocityLaw.Extension L)
      (Φ : GaloisAction L p g) (ρ : FullRepresentation p g (galoisGroup L)),
      ρ.IsCyclotomic ∧ Y.HasType g 0 ∧ Y.IsCurve ∧ Φ.IsQuotient Y ∧ Φ.LiesOver ρ ∧ Φ.IsAsymmetric ρ
```


**L36987–36991**  `MainClauses.AnabelianReciprocity.Tower.AsymmetricTowerTheorem`

```lean
def AsymmetricTowerTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime], 3 ≤ g → 4 * g - 1 ≤ p →
    Nonempty (PadicAlgCl p ≃+* ℂ) ∧ ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (ρ : FullRepresentation p g (galoisGroup L)), ρ.IsCyclotomic ∧
      ∀ ι : PadicAlgCl p ≃+* ℂ, ∃ T : FormTower ι ρ, T.IsAsymmetric
```


**L37026–37029**  `MainClauses.AnabelianReciprocity.ProP.CurveIsUnique`

```lean
def CurveIsUnique : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K)
    (C C' : Over (Spec (.of K))), p ≠ 2 → 2 ≤ g → IsProSurfaceGroup p g X.Δ →
    IsGroupOf p X C → IsGroupOf p X C' → Nonempty (C ≅ C')
```


**L37059–37065**  `MainClauses.AnabelianReciprocity.ProP.EigenformsAreCurves`

```lean
def EigenformsAreCurves : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)), 2 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∀ T : FormTower ι ρ, T.IsNormalised → ∃ C, HasTateModule C ρ ∧ Produces T C) ∧
    (∀ C, HasTateModule C ρ → ∃ T : FormTower ι ρ, T.IsNormalised ∧ Produces T C) ∧
    ∀ (T T' : FormTower ι ρ) C C', T.IsNormalised → T'.IsNormalised → Produces T C → Produces T' C' →
      (T.Isomorphic T' ↔ Nonempty (C ≅ C'))
```


**L37089–37095**  `MainClauses.AnabelianReciprocity.ProP.AsymmetricEigenformsAreCurves`

```lean
def AsymmetricEigenformsAreCurves : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p g : ℕ) [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : FullRepresentation p g (galoisGroup K)), 3 ≤ g → 4 * g - 1 ≤ p → ρ.IsCyclotomic →
    (∀ T : FormTower ι ρ, T.IsAsymmetric → ∃ C, IsAsymmetricCurve C ρ ∧ Produces T C) ∧
    (∀ C, IsAsymmetricCurve C ρ → ∃ T : FormTower ι ρ, T.IsAsymmetric ∧ Produces T C) ∧
    ∀ (T T' : FormTower ι ρ) C C', T.IsAsymmetric → T'.IsAsymmetric → Produces T C → Produces T' C' →
      (T.Isomorphic T' ↔ Nonempty (C ≅ C'))
```


**L37110–37112**  `MainClauses.AnabelianReciprocity.ProP.ProPLawAtEveryPrime`

```lean
def ProPLawAtEveryPrime : Prop :=
  ∀ (p g : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), p.Prime → 2 ≤ g →
    IsProSurfaceGroup p g X.Δ → IsGeometric p X → IsCurve p X
```


**L37127–37130**  `MainClauses.AnabelianReciprocity.ProP.ProPReciprocityAtEveryPrime`

```lean
def ProPReciprocityAtEveryPrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K), IsProHyperbolic p X →
    (IsPuncturedCurve p X ↔ HasWeilLayers p X) ∧ (IsPuncturedCurve p X ↔ HasAutomorphicLayers p X) ∧
      ∀ C C', IsGroupOfCurve p X (.id K _) C → IsGroupOfCurve p X (.id K _) C' → Nonempty (C ≅ C')
```


**L37132–37136**  `MainClauses.AnabelianReciprocity.ProP.ClosedProPReciprocityAtEveryPrime`

```lean
def ClosedProPReciprocityAtEveryPrime : Prop :=
  ∀ (p g : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K), 2 ≤ g →
    IsProSurfaceGroup p g X.Δ → X.cuspGroups = ∅ →
    (IsCurve p X ↔ HasWeilLayers p X) ∧ (IsCurve p X ↔ HasAutomorphicLayers p X) ∧
      ∀ C C', IsGroupOf p X C → IsGroupOf p X C' → Nonempty (C ≅ C')
```


**L37186–37189**  `MainClauses.AnabelianReciprocity.ProP.CurveIsUniqueUpToUniqueIso`

```lean
def CurveIsUniqueUpToUniqueIso : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (X : Extension K), IsProHyperbolic p X →
    ∀ (C C' : Over (Spec (.of K))) (ξ : GeomPoint C) (ξ' : GeomPoint C') (f : EtaleFundamentalGroup ξ →ₜ* X.E) (f' : EtaleFundamentalGroup ξ' →ₜ* X.E),
      IsProIdentification p X f → IsProIdentification p X f' → ∃! u : C ≅ C', RespectsIdentifications f f' u
```


**L37205–37207**  `MainClauses.AnabelianReciprocity.ProP.ProPLawWithCuspsAtEveryPrime`

```lean
def ProPLawWithCuspsAtEveryPrime : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [NumberField K] (X : Extension K), p.Prime →
    IsProHyperbolic p X → IsGeometricWithCusps p X → IsPuncturedCurve p X
```


## Results.p_curvature_theorem

**L37725–37728**  `Results.p_curvature_theorem`

```lean
theorem p_curvature_theorem : GrothendieckKatz.GrothendieckConjecture ∧ GrothendieckKatz.KatzConjecture ∧
    (GrothendieckKatz.FunctionField ∧ GrothendieckKatz.InCoordinates) ∧ GrothendieckKatz.GrothendieckOnLine ∧
    (PCurvatureTheory.Grothendieck ∧ PCurvatureTheory.FieldForm ∧ PCurvatureTheory.ReductionForm ∧ PCurvatureTheory.ScalarForm) ∧
    GrothendieckKatz.IndependenceOnVarieties ∧ GrothendieckKatz.IndependenceOverFunctionFields ∧ GrothendieckKatz.LieAlgebraIsSubspace := sorry
```


**L35742–35747**  `PCurvatureTheory.Grothendieck`

```lean
def Grothendieck : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X]) (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p) →
    ∀ (L : Type) [Field L] [Algebra K L] (a : L) (y : Fin r → L⟦X⟧),
      let expand (f : (𝓞 K)[X]) : L⟦X⟧ := (taylor a (f.map (algebraMap (𝓞 K) L)) : L[X])
      (∀ i, expand q * PowerSeries.derivative (R := L) (y i) = ∑ j, expand (A i j) * y j) → ∀ i, IsAlgebraic L[X] (y i)
```


**L35767–35773**  `PCurvatureTheory.FieldForm`

```lean
def FieldForm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X]) (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra (RatFunc K) F) (_ : IsScalarTower K (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F)
      (D : Derivation K F F) (Y : Matrix (Fin r) (Fin r) F),
      let x := algebraMap (RatFunc K) F RatFunc.X
      D x = 1 ∧ IsUnit Y ∧ aeval x q • Y.map D = A.map (aeval x) * Y
```


**L35775–35782**  `PCurvatureTheory.ReductionForm`

```lean
def ReductionForm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X]) (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∀ᶠ P : Ideal (𝓞 K) in .cofinite, P.IsMaximal → ∃ Y : Matrix (Fin r) (Fin r) (𝓞 K ⧸ P)[X], Y.det ≠ 0 ∧
      q.map (Ideal.Quotient.mk P) • Y.map derivative = A.map (map (Ideal.Quotient.mk P)) * Y) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra (RatFunc K) F) (_ : IsScalarTower K (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F)
      (D : Derivation K F F) (Y : Matrix (Fin r) (Fin r) F),
      let x := algebraMap (RatFunc K) F RatFunc.X
      D x = 1 ∧ IsUnit Y ∧ aeval x q • Y.map D = A.map (aeval x) * Y
```


**L35784–35790**  `PCurvatureTheory.ScalarForm`

```lean
def ScalarForm : Prop :=
  ∀ (r : ℕ) (a : ℕ → ℤ[X]), a r ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(X : (ZMod p)[X]) ^ p}) y ∨ (Matrix.of fun i j : Fin r => derivative^[i] (y j)).det ≠ 0) ∧
        ∀ j, ∑ i ∈ .range (r + 1), (a i).map (Int.castRingHom (ZMod p)) * derivative^[i] (y j) = 0) →
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ .range (r + 1), (taylor s ((a i).map (Int.castRingHom L)) : L[X]) * PowerSeries.derivative^[i] y = 0 → IsAlgebraic L[X] y
```


**L35887–35892**  `GrothendieckKatz.GrothendieckConjecture`

```lean
def GrothendieckConjecture : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) [X.Over (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [IsIntegral X] (E : X.Modules)
    [SheafOfModules.IsLocallyFree E] [SheafOfModules.IsFiniteType E] (C : BundleConnection k E),
    C.ZeroPCurvatures ↔
      ∃ (Y : Scheme.{0}) (π : Y ⟶ X), IsFinite π ∧ Etale π ∧ Surjective π ∧ C.IsTrivialOn π
```


**L35962–35966**  `GrothendieckKatz.KatzConjecture`

```lean
def KatzConjecture : Prop :=
  ∀ (k L V : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    [AddCommGroup V] [Module L V] (n : ℕ) (e : Basis (Fin n) L V) (C : Connection k L V),
    ∃ G : AlgebraicGroup L n, C.IsGenericGaloisGroup e G ∧ C.PCurvaturesIn e G.lieAlgebra ∧
      ∀ H : AlgebraicGroup L n, C.PCurvaturesIn e H.lieAlgebra → G.lieAlgebra ⊆ H.lieAlgebra
```


**L36015–36018**  `GrothendieckKatz.FunctionField`

```lean
def FunctionField : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    (n m : ℕ) (F : Fin m → Matrix (Fin n) (Fin n) L) (g : Fin m → L),
    IsIntegrable k F g → (ZeroCurvature k F g ↔ Isotrivial k F g)
```


**L36020–36028**  `GrothendieckKatz.InCoordinates`

```lean
def InCoordinates : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    (n d : ℕ) (x : Fin d → L) (D : Fin d → Derivation k L L)
    (A : Fin d → Matrix (Fin n) (Fin n) L),
    IsTranscendenceBasis k x → (∀ i j, D i (x j) = if i = j then 1 else 0) →
    (∀ i j, (A j).map (D i) + A i * A j = (A i).map (D j) + A j * A i) →
    (∀ i a b, ZeroModP fun p =>
      (fun (v : Fin n → L) c => D i (v c) + (A i *ᵥ v) c)^[p] (Pi.single b 1) a) →
    Isotrivial k A x
```


**L36051–36058**  `GrothendieckKatz.GrothendieckOnLine`

```lean
def GrothendieckOnLine : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (q : k[X]) (A : Matrix (Fin n) (Fin n) k[X]), q ≠ 0 →
    (∃ (R : Subalgebra ℤ k) (p₀ : ℕ), R.FG ∧
      ∀ p ≥ p₀, p.Prime → ∀ i j m, ∃ r ∈ R, (higherMatrix q A p i j).coeff m = p * r) →
    ∀ (K : Type) [Field K] [Algebra k K] (a : K) (y : Fin n → PowerSeries K),
      let expand (f : k[X]) : PowerSeries K := (taylor a (f.map (algebraMap k K)) : K[X])
      (∀ i, expand q * PowerSeries.derivative (R := K) (y i) = ∑ j, expand (A i j) * y j) →
      ∀ i, IsAlgebraic K[X] (y i)
```


**L36372–36378**  `GrothendieckKatz.IndependenceOnVarieties`

```lean
def IndependenceOnVarieties : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) [X.Over (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [IsIntegral X] (E : X.Modules)
    [SheafOfModules.IsLocallyFree E] [SheafOfModules.IsFiniteType E] (C : BundleConnection k E)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (n : ℕ) (e : Basis (Fin n) Γ(X, U) Γ(E, U)),
    (∃ 𝓜, (C.onAffine U hU).IsDefinedOver e 𝓜) ∧ ∀ 𝓜, (C.onAffine U hU).IsDefinedOver e 𝓜 →
      (C.ZeroPCurvatures ↔ (C.onAffine U hU).ModelPCurvaturesIn e 𝓜 {0})
```


**L36380–36386**  `GrothendieckKatz.IndependenceOverFunctionFields`

```lean
def IndependenceOverFunctionFields : Prop :=
  ∀ (k L V : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    [AddCommGroup V] [Module L V] (n : ℕ) (e e' : Basis (Fin n) L V) (C : Connection k L V)
    (𝔥 : Submodule L (Matrix (Fin n) (Fin n) L)),
    (∃ 𝓜, C.IsDefinedOver e' 𝓜) ∧ ∀ 𝓜, C.IsDefinedOver e' 𝓜 →
      (C.PCurvaturesIn e 𝔥 ↔
        C.ModelPCurvaturesIn e' 𝓜 {e'.toMatrix e * N * e.toMatrix e' | N ∈ 𝔥})
```


**L36388–36390**  `GrothendieckKatz.LieAlgebraIsSubspace`

```lean
def LieAlgebraIsSubspace : Prop :=
  ∀ (L : Type) [Field L] (n : ℕ) (G : AlgebraicGroup L n),
    ∃ 𝔥 : Submodule L (Matrix (Fin n) (Fin n) L), G.lieAlgebra = 𝔥
```


## Results.ramanujan

**L37730–37730**  `Results.ramanujan`

```lean
theorem ramanujan : type_of% @ramanujan_selberg := sorry
```


**L1002–1002**  `CharactersWithLocalConditions.Qb`

```lean
abbrev Qb : Type := AlgebraicClosure ℚ
```


**L1008–1008**  `CharactersWithLocalConditions.Fld`

```lean
abbrev Fld : Type := IntermediateField ℚ Qb
```


**L4274–4275**  `GeneralLinearForms.Main.Laplace`

```lean
def Laplace : Prop := ∀ (n N : ℕ) (φ : GL (Fin n) ℝ → ℂ), (∀ l, ClassicalForms.MaassFn N l φ → ∀ z ∈ l, z.re = 0) ∧
  ∀ c, ClassicalForms.LapFn N c φ → ∃ x : ℝ, c = x ∧ ((n : ℝ) ^ 3 - n) / 24 ≤ x
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L22882–22889**  `MainClauses.ArithmeticGeometry.Eigen.OverField`

```lean
structure OverField : Prop where
  forms : Forms k n pos
  tempered (σ : AutomorphicRepresentationsGL.Cusp k (Fin n)) (u) : Tempered pos σ u
  spectrum : Spectrum k n
  hecke : Hecke k n
  selberg : GeneralLinearForms.Main.SelbergConj k
  senses : Local k n
  artin : Artin k n
```


**L23632–23632**  `MainClauses.ArithmeticGeometry.Model.Ramanujan`

```lean
def Ramanujan : Prop := ∀ n (π : Rep F n), π.Cuspidal → π.Unitary → π.Tempered ∧ (∀ φ, π.Rec rec φ → φ.Tempered) ∧ ∀ v a, π.HasSatakeParameters v a → ∀ z ∈ a, ‖z‖ = 1
```


**L31131–31132**  `MainClauses.ArithmeticGeometry.Congruence.SelbergBoundClassicalForms`

```lean
def SelbergBoundClassicalForms : Prop := (∀ (F : Type) [Field F] [NumberField F], (∀ n > 0, Selberg F n) ∧ Hyperbolic F ∧ Hecke F ∧
  ∀ k, ∃ (𝔫 : Ideal (𝓞 F)), ∃ χ μ f b, IsEigenform 𝔫 χ k μ f b) ∧ ∀ N > 0, Rational N
```


**L31430–31436**  `MainClauses.ArithmeticGeometry.Infinity.Result`

```lean
def Result : Prop := ∀ (n : ℕ) (τ : F →+* ℂ), 0 < n → (∃ π : Rep F n, π.Cuspidal ∧ π.Unitary) ∧
  (ComplexEmbedding.IsReal τ → Local (n := n) (τ := τ) ArchimedeanLanglandsParameter.IsRealParameterOf ∧ Nonempty ((InfinitePlace.mk τ).Completion ≃+* ℝ) ∧
    ∀ (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) (π : Rep F n), π.Cuspidal → π.Unitary → ∃ σ, Component (τ := τ) ArchimedeanLanglandsParameter.IsRealParameterOf π (infinitePlaceEmbedding _ e) σ) ∧
  (¬ ComplexEmbedding.IsReal τ → Local (n := n) (τ := τ) ArchimedeanLanglandsParameter.IsComplexParameterOf ∧
    (∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ ∀ y : F, e (algebraMap F _ y) = τ y) ∧
    ∀ (e : (InfinitePlace.mk τ).Completion ≃+* ℂ) (π : Rep F n), Continuous e → (∀ y : F, e (algebraMap F _ y) = τ y) → π.Cuspidal → π.Unitary →
      ∃ σ, Component (τ := τ) ArchimedeanLanglandsParameter.IsComplexParameterOf π (infinitePlaceEmbedding _ e) σ)
```


**L32048–32049**  `SectionsAndComplements.Close.SpecialLinearHaarMeasure.Result`

```lean
def Result : Prop := ∀ n : ℕ,
  (∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), Has n (v.adicCompletion F)) ∧ Has n ℝ ∧ Has n ℂ
```


## Results.riemannForMotives

**L37732–37732**  `Results.riemannForMotives`

```lean
theorem riemannForMotives : (type_of% @purity_and_riemann_hypothesis) ∧ (type_of% @galois_to_automorphic) ∧ type_of% @hasse_weil_smooth_proper := sorry
```


**L1002–1002**  `CharactersWithLocalConditions.Qb`

```lean
abbrev Qb : Type := AlgebraicClosure ℚ
```


**L1008–1008**  `CharactersWithLocalConditions.Fld`

```lean
abbrev Fld : Type := IntermediateField ℚ Qb
```


**L6346–6346**  `UnitarySimilitudeShimura.Sp`

```lean
abbrev Sp (R : Type) [CommRing R] : SmallScheme₃ := Spec (CommRingCat.of R)
```


**L6348–6349**  `UnitarySimilitudeShimura.spectrumMap₂`

```lean
abbrev spectrumMap₂ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) : Sp S ⟶ Sp R :=
  Spec.map (CommRingCat.ofHom φ)
```


**L7688–7723**  `FontaineMazurTheory.HasseWeilWithTrueFactors`

```lean
def HasseWeilWithTrueFactors : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (ι : PadicAlgCl ℓ →+* ℂ) (w r : ℕ)
    (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    Continuous ρ →
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), ρ σ = 1) ∧
      ∀ σ : Gal(AlgebraicClosure F/F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = (P 𝔭).map j) →
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) →
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) →
    ∃ (Q : HeightOneSpectrum (𝓞 F) → (PadicAlgCl ℓ)[X]) (β : Multiset ℂ) (μ : Multiset ℕ) (N m : ℕ) (ε : ℂ) (ξ : ℂ → ℂ),
      (∀ (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) (σ : Gal(AlgebraicClosure F/F)),
        𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        HasCharpolyOn (ρ σ⁻¹).val (fixedVectors ρ (𝔓.inertia Gal(AlgebraicClosure F/F))) (Q 𝔭)) ∧
      (β.card ≤ r * Module.finrank ℚ F ∧ ∀ α ∈ β, ‖α‖ ≤ 1) ∧
      (μ.card = r * Module.finrank ℚ F ∧ ∀ k ∈ μ, k ≤ w + 2 ∧ k % 2 = w % 2) ∧ 0 < N ∧ ‖ε‖ = 1 ∧
      Differentiable ℂ ξ ∧
      (∀ s : ℂ, 1 < s.re → ∃ L : ℂ, HasProd
        (fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 F) // (ℓ : 𝓞 F) ∉ 𝔭.asIdeal} => (((Q 𝔭.1).map ι).roots.map fun α =>
          (1 - α * (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (-((w : ℂ) / 2) - s))⁻¹).prod) L ∧
        ξ s = (s * (s - 1)) ^ m * (N : ℂ) ^ (s / 2) * (μ.map fun k : ℕ => Complex.Gammaℝ (s + (k : ℂ) / 2)).prod *
          (β.map fun α => (1 - α * (ℓ : ℂ) ^ (-s))⁻¹).prod * L) ∧
      (∀ s : ℂ, ξ s = ε * conj (ξ (1 - conj s))) ∧
      (∀ s : ℂ, ξ s = 0 → s.re = 1 / 2) ∧
      (Odd w → m = 0) ∧
      ∀ (k n : ℕ) (W : ℕ → Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ)),
        w = 2 * k → W 0 = ⊥ → W n = ⊤ →
        (∀ i < n, Minimal (fun U => W i < U ∧ ∀ σ, ∀ v ∈ U, (ρ σ).val *ᵥ v ∈ U) (W (i + 1))) →
        m = Set.ncard {i | i < n ∧ ∀ σ, ∀ v ∈ W (i + 1), (ρ σ).val *ᵥ v -
          algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
            (cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv) ^ (-(k : ℤ)) • v ∈ W i}
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L9620–9622**  `ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety`

```lean
def IsVariety (d : ℕ) {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) : Prop :=
  SmoothOfRelativeDimension d f ∧ ∃ (n : ℕ) (e : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
    IsClosedImmersion e ∧ e ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = f
```


**L18678–18678**  `MainClauses.IntegralRep.Main`

```lean
def Main : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], Theorems K ℓ
```


**L22436–22439**  `MainClauses.ArithmeticGeometry.FunctionalEquation`

```lean
def FunctionalEquation : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ LocalConstantsAreDeligne ∧
  (∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (π : AutomorphicTensorProduct.CF F),
    (∀ v, π.f.IsLoc v (π.f.loc v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.f.1 (π.f.parR v)) ∧ ∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.f.1 (π.f.parC v)) ∧ NormPowers ∧
  PureFunctionalEquation ∧ SemisimpleFunctionalEquation
```


**L22607–22609**  `MainClauses.ArithmeticGeometry.Dict.AdicRepresentations`

```lean
def AdicRepresentations : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ) (r : GaloisRep k (PadicAlgCl ℓ) d), (Semisimple fun g => (r g).val) →
  (Arithmetic r ↔ IsGeometric r.toMonoidHom) ∧ ∀ (j : PadicAlgCl ℓ ≃+* ℂ) (P : Shifted k) (A : Isob k), SameSatakeAsShifted P A → IsLAlgebraic₂ P →
    (GeneralLinearForms.MainStatements₂.Matches j r P ↔ Matches j (dual r.toMonoidHom) A)
```


**L24284–24285**  `MainClauses.ArithmeticGeometry.Field.PureRepresentations`

```lean
def PureRepresentations : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ),
  Geometric ρ → IsPure ι ρ w → (∃ ψ D m, IsLFunction ε rec w ψ D m ∧ IsGaloisSide rec w ψ D m ι ρ) ∧ Geometric (dual ρ) ∧ IsPure ι (dual ρ) (-w)
```


**L24287–24288**  `MainClauses.ArithmeticGeometry.Field.GeometricRepresentations`

```lean
def GeometricRepresentations : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Geometric ρ →
  (∃ ψ : Fam F r, Isobaric rec ψ .univ ∧ Algebraic ψ ∧ ∀ ψ', Isobaric rec ψ' .univ → (Matching ι ρ ψ' ↔ ψ.Iso ψ')) ∧ (IsIrreducible ρ → ∃ w, IsPure ι ρ w)
```


**L24290–24291**  `MainClauses.ArithmeticGeometry.Field.HasseWeilSerre`

```lean
def HasseWeilSerre : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∃ b P, IsWeilSystem d f b P ∧
  ∀ i, ∃ (ψ : Fam F (b i)) (D : Factors F) (m : ℕ), IsLFunctionOfCohomology ε rec ψ D m d f (P i) i
```


**L24293–24295**  `MainClauses.ArithmeticGeometry.Field.TateTwistSubquotients`

```lean
def TateTwistSubquotients : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ (ℓ i r : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (m : ℤ),
  IsCohomology f i ρ → (∃ ρ', IsTwist ρ m ρ') ∧ ∀ ρ', IsTwist ρ m ρ' → ∀ (n : ℕ) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsSubquotient τ ρ' →
    Geometric τ ∧ ∀ ι, IsPure ι τ (i + 2 * m)
```


**L24450–24453**  `MainClauses.ArithmeticGeometry.Projector.Result`

```lean
def Result : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ LocalConstantsAreDeligne ∧
  (∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (π : AutomorphicTensorProduct.CF F),
    (∀ v, π.f.IsLoc v (π.f.loc v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.f.1 (π.f.parR v)) ∧ ∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.f.1 (π.f.parC v)) ∧
  (∀ (ℓ : ℕ) [Fact ℓ.Prime], UnitarySimilitudeShimura.WeilCoh (EtaleCohomologyTheory.W ℓ)) ∧ Endomorphisms ∧ Correspondences ∧ Traces
```


**L26068–26068**  `MainClauses.ArithmeticGeometry.Chow.MotiveResult`

```lean
def MotiveResult : Prop := RingResult ∧ Laws ∧ Pushforward ∧ Roofs ∧ HomologicalMotiveRealisations ∧ Automorphy
```


**L26430–26433**  `MainClauses.ArithmeticGeometry.Chow.TensorResult`

```lean
def TensorResult : Prop := Kunneth ∧ ∀ (k : CharactersWithLocalConditions.Fld) (E : Type) [Field E] [CharZero E],
  ∃ (_ : Category.{0} (Motive k E)) (_ : Preadditive (Motive k E)) (_ : Linear E (Motive k E)) (_ : MonoidalCategory (Motive k E)) (_ : HasBinaryBiproducts (Motive k E))
    (_ : SymmetricCategory (Motive k E)) (φ : _) (Q : _), IsTensorCategory (k := k) (E := E) φ Q ∧
      ∀ [NumberField k], (∃ h c, IsMotiveOf φ Q h c) ∧ ∀ [NumberField E] (τ : E →+* ℂ), ∃! A, IsReciprocity (k := k) τ A
```


**L26765–26767**  `MainClauses.ArithmeticGeometry.Proper.GoodReduction`

```lean
def GoodReduction : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ i, ∃ b, HasBettiNumber CharactersWithLocalConditions.Qb f i b ∧ (2 * d < i → b = 0) ∧
    ∃ A U D m, IsLFunctionOutside (HasGoodReduction d f) f (b := b) i A U D m
```


**L26884–26885**  `MainClauses.ArithmeticGeometry.Complete.Result`

```lean
def Result : Prop := Endomorphisms ∧ Traces ∧ ∀ (F : Type) [Field F] [NumberField F], Rest.Proj.Traces F ∧ Duality F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  Rest.Proj.Endomorphisms ε rec F ∧ EndomorphismsOver ε rec F ∧ Motives ε rec F ∧ Twists ε rec F ∧ TateTwistSubquotients ε rec F ∧ GoodReduction ε rec F
```


**L26957–26959**  `MainClauses.ArithmeticGeometry.ProperChow.Result`

```lean
def Result : Prop := Duality ∧ Examples ∧ Motive ∧ Roofs ∧ Traces ∧ Motives ∧ Endomorphisms ∧
  ∀ (F : Type) [Field F] [NumberField F], Rest.Proj.Traces F ∧ Complete.Duality F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → EndomorphismsOver ε rec F ∧
    Complete.Motives ε rec F ∧ Complete.Twists ε rec F ∧ Complete.TateTwistSubquotients ε rec F ∧ Complete.GoodReduction ε rec F
```


**L31748–31749**  `MainClauses.ArithmeticGeometry.Purity.Result`

```lean
def Result : Prop := (∀ (F : Type) [Field F] [NumberField F], Criterion F ∧ Unramified F) ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], PureSystems ε rec F ∧ Systems ε rec F ∧ Pieces ε rec F
```


**L32017–32018**  `MainClauses.ArithmeticGeometry.Place.Compatibility`

```lean
def Compatibility : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r),
  Geometric ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → IsCompatible rec ι ρ ψ
```


**L33803–33804**  `SectionsAndComplements.Close.Gs.Automorphy`

```lean
def Automorphy : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r),
  Geometric ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → IsAutomorphic rec ι ρ ψ
```


**L35320–35321**  `MainClauses.ArithmeticGeometry.FiniteType.Whole`

```lean
def Whole : Prop := Result ∧ ∀ (F : Type) [Field F] [NumberField F], Geometric F ∧ Compactifications F ∧ EquivariantCompactifications F ∧ Traces F ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → IsotypicParts ε rec F
```


## Results.automorphyOfMotives

**L37734–37734**  `Results.automorphyOfMotives`

```lean
theorem automorphyOfMotives : (type_of% @galois_to_automorphic) ∧ type_of% @hasse_weil_smooth_proper := sorry
```


**L1002–1002**  `CharactersWithLocalConditions.Qb`

```lean
abbrev Qb : Type := AlgebraicClosure ℚ
```


**L1008–1008**  `CharactersWithLocalConditions.Fld`

```lean
abbrev Fld : Type := IntermediateField ℚ Qb
```


**L6346–6346**  `UnitarySimilitudeShimura.Sp`

```lean
abbrev Sp (R : Type) [CommRing R] : SmallScheme₃ := Spec (CommRingCat.of R)
```


**L6348–6349**  `UnitarySimilitudeShimura.spectrumMap₂`

```lean
abbrev spectrumMap₂ {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) : Sp S ⟶ Sp R :=
  Spec.map (CommRingCat.ofHom φ)
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L9620–9622**  `ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety`

```lean
def IsVariety (d : ℕ) {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) : Prop :=
  SmoothOfRelativeDimension d f ∧ ∃ (n : ℕ) (e : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
    IsClosedImmersion e ∧ e ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = f
```


**L24284–24285**  `MainClauses.ArithmeticGeometry.Field.PureRepresentations`

```lean
def PureRepresentations : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℤ),
  Geometric ρ → IsPure ι ρ w → (∃ ψ D m, IsLFunction ε rec w ψ D m ∧ IsGaloisSide rec w ψ D m ι ρ) ∧ Geometric (dual ρ) ∧ IsPure ι (dual ρ) (-w)
```


**L24287–24288**  `MainClauses.ArithmeticGeometry.Field.GeometricRepresentations`

```lean
def GeometricRepresentations : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), Geometric ρ →
  (∃ ψ : Fam F r, Isobaric rec ψ .univ ∧ Algebraic ψ ∧ ∀ ψ', Isobaric rec ψ' .univ → (Matching ι ρ ψ' ↔ ψ.Iso ψ')) ∧ (IsIrreducible ρ → ∃ w, IsPure ι ρ w)
```


**L24290–24291**  `MainClauses.ArithmeticGeometry.Field.HasseWeilSerre`

```lean
def HasseWeilSerre : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∃ b P, IsWeilSystem d f b P ∧
  ∀ i, ∃ (ψ : Fam F (b i)) (D : Factors F) (m : ℕ), IsLFunctionOfCohomology ε rec ψ D m d f (P i) i
```


**L24293–24295**  `MainClauses.ArithmeticGeometry.Field.TateTwistSubquotients`

```lean
def TateTwistSubquotients : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ), IsVariety d f → ∀ (ℓ i r : ℕ) [Fact ℓ.Prime] (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (m : ℤ),
  IsCohomology f i ρ → (∃ ρ', IsTwist ρ m ρ') ∧ ∀ ρ', IsTwist ρ m ρ' → ∀ (n : ℕ) (τ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), IsSubquotient τ ρ' →
    Geometric τ ∧ ∀ ι, IsPure ι τ (i + 2 * m)
```


**L24450–24453**  `MainClauses.ArithmeticGeometry.Projector.Result`

```lean
def Result : Prop := AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧ LocalConstantsAreDeligne ∧
  (∀ (F : CharactersWithLocalConditions.Fld) [NumberField F] (π : AutomorphicTensorProduct.CF F),
    (∀ v, π.f.IsLoc v (π.f.loc v)) ∧ (∀ v, AutomorphicRepresentationsGL.HasRealParameter (AutomorphicRepresentationsGL.jR v) π.f.1 (π.f.parR v)) ∧ ∀ v, AutomorphicRepresentationsGL.HasComplexParameter (AutomorphicRepresentationsGL.jC v) π.f.1 (π.f.parC v)) ∧
  (∀ (ℓ : ℕ) [Fact ℓ.Prime], UnitarySimilitudeShimura.WeilCoh (EtaleCohomologyTheory.W ℓ)) ∧ Endomorphisms ∧ Correspondences ∧ Traces
```


**L26068–26068**  `MainClauses.ArithmeticGeometry.Chow.MotiveResult`

```lean
def MotiveResult : Prop := RingResult ∧ Laws ∧ Pushforward ∧ Roofs ∧ HomologicalMotiveRealisations ∧ Automorphy
```


**L26430–26433**  `MainClauses.ArithmeticGeometry.Chow.TensorResult`

```lean
def TensorResult : Prop := Kunneth ∧ ∀ (k : CharactersWithLocalConditions.Fld) (E : Type) [Field E] [CharZero E],
  ∃ (_ : Category.{0} (Motive k E)) (_ : Preadditive (Motive k E)) (_ : Linear E (Motive k E)) (_ : MonoidalCategory (Motive k E)) (_ : HasBinaryBiproducts (Motive k E))
    (_ : SymmetricCategory (Motive k E)) (φ : _) (Q : _), IsTensorCategory (k := k) (E := E) φ Q ∧
      ∀ [NumberField k], (∃ h c, IsMotiveOf φ Q h c) ∧ ∀ [NumberField E] (τ : E →+* ℂ), ∃! A, IsReciprocity (k := k) τ A
```


**L26765–26767**  `MainClauses.ArithmeticGeometry.Proper.GoodReduction`

```lean
def GoodReduction : Prop :=
  ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), IsSmoothProper d f → ∀ i, ∃ b, HasBettiNumber CharactersWithLocalConditions.Qb f i b ∧ (2 * d < i → b = 0) ∧
    ∃ A U D m, IsLFunctionOutside (HasGoodReduction d f) f (b := b) i A U D m
```


**L26884–26885**  `MainClauses.ArithmeticGeometry.Complete.Result`

```lean
def Result : Prop := Endomorphisms ∧ Traces ∧ ∀ (F : Type) [Field F] [NumberField F], Rest.Proj.Traces F ∧ Duality F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec →
  Rest.Proj.Endomorphisms ε rec F ∧ EndomorphismsOver ε rec F ∧ Motives ε rec F ∧ Twists ε rec F ∧ TateTwistSubquotients ε rec F ∧ GoodReduction ε rec F
```


**L26957–26959**  `MainClauses.ArithmeticGeometry.ProperChow.Result`

```lean
def Result : Prop := Duality ∧ Examples ∧ Motive ∧ Roofs ∧ Traces ∧ Motives ∧ Endomorphisms ∧
  ∀ (F : Type) [Field F] [NumberField F], Rest.Proj.Traces F ∧ Complete.Duality F ∧ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → EndomorphismsOver ε rec F ∧
    Complete.Motives ε rec F ∧ Complete.Twists ε rec F ∧ Complete.TateTwistSubquotients ε rec F ∧ Complete.GoodReduction ε rec F
```


**L32017–32018**  `MainClauses.ArithmeticGeometry.Place.Compatibility`

```lean
def Compatibility : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r),
  Geometric ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → IsCompatible rec ι ρ ψ
```


**L33803–33804**  `SectionsAndComplements.Close.Gs.Automorphy`

```lean
def Automorphy : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)) (ψ : Fam F r),
  Geometric ρ → Isobaric rec ψ .univ → Matching ι ρ ψ → IsAutomorphic rec ι ρ ψ
```


**L35320–35321**  `MainClauses.ArithmeticGeometry.FiniteType.Whole`

```lean
def Whole : Prop := Result ∧ ∀ (F : Type) [Field F] [NumberField F], Geometric F ∧ Compactifications F ∧ EquivariantCompactifications F ∧ Traces F ∧
  ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → IsotypicParts ε rec F
```


## Results.grandRiemann

**L37736–37736**  `Results.grandRiemann`

```lean
theorem grandRiemann : (type_of% @riemann_hypothesis_standard_and_pairs) ∧ type_of% @riemann_hypothesis_automorphic_and_sato_tate := sorry
```


**L1002–1002**  `CharactersWithLocalConditions.Qb`

```lean
abbrev Qb : Type := AlgebraicClosure ℚ
```


**L1008–1008**  `CharactersWithLocalConditions.Fld`

```lean
abbrev Fld : Type := IntermediateField ℚ Qb
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L9804–9829**  `LocalLanglandsTheory.Datum`

```lean
structure Datum : Type 1 where
  Z : Type
  [grp : Group Z]
  [top : TopologicalSpace Z]
  [tg : IsTopologicalGroup Z]
  gal : Z →* GQ
  onto : Function.Surjective gal
  isOpen : ∀ a, IsOpen {z | gal z a = a}
  P : Nat.Primes → Ideal (𝓞 Qb)
  max : ∀ p, (P p).IsMaximal ∧ ((p : ℕ) : 𝓞 Qb) ∈ P p
  w : Nat.Primes → GQ → Z
  w_mul : ∀ p σ τ m n, Deg (P p) p σ m → Deg (P p) p τ n → w p (σ * τ) = w p σ * w p τ
  w_gal : ∀ p σ n, Deg (P p) p σ n → gal (w p σ) = σ
  w_cont : ∀ p, ∀ U ∈ 𝓝 (1 : Z), ∃ A : Finset Qb, ∀ σ, Deg (P p) p σ 0 → (∀ a ∈ A, σ a = a) → w p σ ∈ U
  s : Nat.Primes → SU2 →* Z
  s_cont : ∀ p, Continuous (s p)
  s_gal : ∀ p c, gal (s p c) = 1
  comm : ∀ p σ n c, Deg (P p) p σ n → w p σ * s p c = s p c * w p σ
  e : Qb →+* ℂ
  ι : ℂˣ →* Z
  ι_cont : Continuous ι
  ι_gal : ∀ u, gal (ι u) = 1
  j : Z
  j_sq : j * j = ι (-1)
  j_conj : ∀ u u' : ℂˣ, (u' : ℂ) = conj (u : ℂ) → j * ι u = ι u' * j
  j_gal : ∀ a, e (gal j a) = conj (e a)
```


**L9890–9890**  `LocalLanglandsTheory.Datum.IsLanglands`

```lean
def IsLanglands : Prop := ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qb), D.Laws ε
```


**L21884–21887**  `MainClauses.ArithmeticGeometry.RankinSelbergFactors`

```lean
def RankinSelbergFactors : Prop := ∀ (k : Fld) [NumberField k] (π π' : CF k) (v : AutomorphicTensorProduct.Pl k), GoodPsi (ptV k v) (AutomorphicTensorProduct.ψv v) ∧ ∀ ψ, GoodPsi (ptV k v) ψ →
  (∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) (π'.f.loc v) ψ P Pd ε) ∧ ∀ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) (π'.f.loc v) ψ P Pd ε → ∀ s : ℂ,
    P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (tensorParameterFinite {π} {π'} v) s ∧ Pd.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (tensorParameterFinite {π} {π'} v)) s ∧
    ε s = epsPsi (ptV k v) ψ (tensorParameterFinite {π} {π'} v) s
```


**L22006–22015**  `MainClauses.ArithmeticGeometry.Lift.GrandRiemann`

```lean
def GrandRiemann : Prop := IsRecs rec' ∧ ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) →
  LocalParameters k f ∧ Nonempty (Parameters k f) ∧
  ∀ (m : ℕ) (r : L k f →* U m), (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) →
  ∃ (F : Constituents k) (Y : Isob k) (μ : Multiset ℂ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ), (∀ (l : Parameters k f) (F' : Constituents k), F'.ListsConstituents r l ↔ F' = F) ∧
    Completes (fun v => euler (RamanujanSelberg.q v) (F.artin v)) μ (poles Y) C η Λ ∧ (∀ z, (μ.map fun x => (Gammaℝ (z + x))⁻¹).prod = F.archimedeanLFactorInv z) ∧
    (∀ z, Λ z = 0 → z.re = 1 / 2) ∧
    (∀ᶠ v in cofinite, F.deligneLanglandsEpsilonFactor v = 1) ∧ (∀ z, η * (C : ℂ) ^ (1 / 2 - z) = F.epsInf * ∏ᶠ v, F.deligneLanglandsEpsilonFactor v z) ∧
    (∀ v z, euler (RamanujanSelberg.q v) (F.artin v) z = ParameterLFactorInv (F.fin v) z) ∧
    AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = m ∧ (∀ v, finiteParameter (ptV k v) Y = F.fin v) ∧ realParameter Y = F.real ∧ complexParameter Y = F.complex ∧
    ∀ Y' : Isob k, AutomorphicTensorProduct.Unit Y' → (∀ᶠ v in cofinite, finiteParameter (ptV k v) Y' = F.fin v) → Y' = Y
```


**L22064–22065**  `MainClauses.ArithmeticGeometry.GrandRiemannIsobaric`

```lean
def GrandRiemannIsobaric : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k), AutomorphicTensorProduct.Unit A →
  Riemann A 0 (poles A) ∧ AutomorphicTensorProduct.Unit (dualI A) ∧ poles (dualI A) = (poles A).map Neg.neg ∧ ∀ x : ℝ, Riemann (A.map (normTwist x)) x (poles A)
```


**L22067–22067**  `MainClauses.ArithmeticGeometry.GrandRiemannCuspidal`

```lean
def GrandRiemannCuspidal : Prop := ∀ (k : Fld) [NumberField k] (π : CF k), ∃ (x : ℝ) (π₀ : CF k), π₀.f.Unitary ∧ π = normTwist x π₀ ∧ Riemann {π} x (poles {π₀})
```


**L22069–22073**  `MainClauses.ArithmeticGeometry.GrandRiemannPairs`

```lean
def GrandRiemannPairs : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit B → ∃ Y : Isob k, AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = AutomorphicTensorProduct.rank A * AutomorphicTensorProduct.rank B ∧
  (∀ v, finiteParameter (ptV k v) Y = tensorParameterFinite A B v ∧ finiteParameter (ptV k v) (dualI Y) = tensorParameterFinite (dualI A) (dualI B) v) ∧
  (∀ w, realParameter Y w = tensorParameterReal A B w ∧ realParameter (dualI Y) w = tensorParameterReal (dualI A) (dualI B) w) ∧
  (∀ w, complexParameter Y w = tensorParameterComplex A B w ∧ complexParameter (dualI Y) w = tensorParameterComplex (dualI A) (dualI B) w) ∧
  (∀ t, (poles Y).count t = (A ×ˢ B).countP fun p => RankinSelbergTheory.Du p.1.f p.2.f t) ∧ Riemann Y 0 (poles Y)
```


**L22075–22079**  `MainClauses.ArithmeticGeometry.GrandRiemannLifts`

```lean
def GrandRiemannLifts : Prop := ∀ (k : Fld) [NumberField k] (s : ℕ) (E : Fin s → Fld) [∀ i, NumberField (E i)] (f : ∀ i, Isob (E i)), (∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) →
  Lift.LocalParameters k f ∧ Nonempty (Lift.Parameters k f) ∧
  ∀ (m : ℕ) (r : Lift.L k f →* Lift.U m), (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) →
  ∃ (F : Lift.Constituents k) (Y : Isob k), (∀ (l : Lift.Parameters k f) (F' : Lift.Constituents k), F'.ListsConstituents r l ↔ F' = F) ∧
    AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = m ∧ (∀ v, finiteParameter (ptV k v) Y = F.fin v) ∧ realParameter Y = F.real ∧ complexParameter Y = F.complex ∧ Riemann Y 0 (poles Y)
```


**L23636–23639**  `MainClauses.ArithmeticGeometry.Model.GrandRiemann`

```lean
def GrandRiemann : Prop := ∀ n r (m : Fin r → ℕ) (π : ∀ i, Rep F (m i)) (ψ : Fam F n), 0 < r → ψ.IsIsobaricSum rec π 0 →
  (∃ T, Riemann ε ψ T ∧ ∀ t, T.count t = {i | CompletedLFunctionResults.IsAbs (π i) t}.ncard) ∧
  ∀ n' r' (m' : Fin r' → ℕ) (π' : ∀ i, Rep F (m' i)) (ψ' : Fam F n') χ, 0 < r' → ψ'.IsIsobaricSum rec π' 0 → ψ.IsTensorFamily ψ' χ →
    Isobaric rec χ {0} ∧ ∃ T, Riemann ε χ T ∧ ∀ t, T.count t = {p : Fin r × Fin r' | CompletedLFunctionResults.Contra (π p.1) (π' p.2) t}.ncard
```


**L24063–24065**  `MainClauses.ArithmeticGeometry.Growth.Exponents`

```lean
def Exponents : Prop := ∀ (k : Fld) [NumberField k], (∀ π : CF k, ∃ x, exponents {π} = {x}) ∧ ∀ A : Isob k, (exponents A).Finite ∧
  (∀ v, exponents A = {x | ∃ a ∈ finiteParameter (ptV k v) A, a.2 = x}) ∧ (AutomorphicTensorProduct.Unit A ↔ exponents A ⊆ {0}) ∧ exponents (dualI A) = -exponents A ∧
  (∀ z, (allPoles A).count z = A.count (normPower k (-z))) ∧ allPoles (dualI A) = (allPoles A).map Neg.neg
```


**L24067–24069**  `MainClauses.ArithmeticGeometry.Growth.AllSums`

```lean
def AllSums : Prop := ∀ (k : Fld) [NumberField k] (A : Isob k),
  (∃ Ξ f Ξ' f', IsContinuation A Ξ f ∧ IsContinuation (dualI A) Ξ' f' ∧ ∀ s, Ξ s = epsilon A s * Ξ' (1 - s)) ∧ (∀ᶠ v in cofinite, localEpsilonFactor A v = 1) ∧
  (∀ s, epsilon A s = (A.map fun π => epsilon {π} s).prod) ∧ ∃ (C : ℝ) (η : ℂ), IsConductor A C ∧ η ≠ 0 ∧ ∀ s, epsilon A s = η * (C : ℂ) ^ (1 / 2 - s)
```


**L24071–24073**  `MainClauses.ArithmeticGeometry.Growth.AllPairs`

```lean
def AllPairs : Prop := ∀ (k : Fld) [NumberField k] (A B : Isob k), ∃ Y : Isob k, IsProduct A B Y ∧ IsProduct (dualI A) (dualI B) (dualI Y) ∧
  (∀ Y', (∀ᶠ v in cofinite, finiteParameter (ptV k v) Y' = tensorParameterFinite A B v) → Y' = Y) ∧ AutomorphicTensorProduct.rank Y = AutomorphicTensorProduct.rank A * AutomorphicTensorProduct.rank B ∧ exponents Y = exponents A + exponents B ∧
  ∀ z, (allPoles Y).count z = (A ×ˢ B).countP fun p => normTwist z p.2 = contragredient p.1
```


**L24297–24301**  `MainClauses.ArithmeticGeometry.Field.SatoTate`

```lean
def SatoTate : Prop :=
  (∀ (ℓ r : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), (Geometric ρ → FontaineMazurTheory.SatoTate.Law ι ρ) ∧
    ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d i : ℕ), IsVariety d f → IsCohomology f i ρ → HasWeight ρ i ∧ FontaineMazurTheory.SatoTate.Law ι ρ) ∧
  ∀ (r : ℕ) (ψ : Fam F r), Isobaric rec ψ .univ → Algebraic ψ → ∃ K : Subgroup (Matrix.unitaryGroup (Fin r) ℂ), IsClosed (K : Set (Matrix.unitaryGroup (Fin r) ℂ)) ∧
    ∃ (x : HeightOneSpectrum (𝓞 F) → K) (b : _), FontaineMazurTheory.SatoTate.IsEquidistributed x ∧ CompletedLFunctionResults.HasFrobeniusEigenvalues ψ b ∧ ∀ᶠ v in cofinite, (x v).val.val.charpoly.roots = (b v).map fun α : ℂ => α / ‖α‖
```


**L25430–25431**  `MainClauses.ArithmeticGeometry.Joint.Twists`

```lean
def Twists : Prop := ∀ π : CF k, (IsNormalised {π} → π.f.Unitary) ∧ (π.f.Unitary → (∃! t : ℝ, IsNormalised {normTwist (t * I) π}) ∧
  (∀ t : ℝ, satI {normTwist (t * I) π} =ᶠ[cofinite] twist (satI {π}) t) ∧ ((FiniteDet (satI {π}) ∨ ∀ᶠ v in cofinite, ∀ z ∈ satI {π} v, IsAlgebraic ℚ z) → IsNormalised {π}))
```


**L25457–25464**  `MainClauses.ArithmeticGeometry.Joint.Groups`

```lean
structure Groups : Prop where
  named (n) (π : CF k) (ρ : Rep D k n) : IsParameter {π} ρ → Untwisted ρ → SatoTateGroupClassification (satI {π}) (image ρ)
  projection (J : Type) [Fintype J] (n : J → ℕ) (A : J → Isob k) (ρ : ∀ i, Rep D k (n i)) (i) : (∀ i, IsParameter (A i) (ρ i)) → Untwisted (family ρ) → (A i).card = 1 →
    Projection (fun i => satI (A i)) (image (family ρ)) i
  two (π : CF k) (ρ : Rep D k 2) : IsParameter {π} ρ → Untwisted ρ → (HasNonscalarInfChar π → (¬Dihedral π → Full (image ρ)) ∧ (Dihedral π → Monomial (image ρ))) ∧
    (¬HasNonscalarInfChar π → ∃ p r, Klein (image ρ ⧸ Subgroup.center (image ρ)) p r)
  product (J : Type) [Fintype J] (π : J → CF k) (ρ : J → Rep D k 2) : (∀ i, IsParameter {π i} (ρ i) ∧ HasNonscalarInfChar (π i) ∧ ¬Dihedral (π i)) → Untwisted (family ρ) →
    (Pairwise fun i j => ¬∃ χ, IsTwist (π i) (π j) χ) → ∀ s : J → U 2, (∀ i, (s i).val.det = 1) → s ∈ image (family ρ)
```


**L25471–25474**  `MainClauses.ArithmeticGeometry.Joint.Cohomology`

```lean
def Cohomology : Prop := ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ), ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f → ∃ b P, Etale.IsWeilSystem d f b P ∧ Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) ∧
  ∀ i, ∃ B, IsUnitaryPart (fun v => (P i v).aroots ℂ) B ∧ IsNormalised B ∧ AutomorphicTensorProduct.rank B = b i ∧
    ∀ (ρ : Rep D k (b i)) (ℓ : ℕ) [Fact ℓ.Prime] (c : Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) R, IsParameter B ρ → ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsCohomology f i R →
      Governs ρ σ (R.comp c.autCongr.symm.toMonoidHom)
```


**L25541–25545**  `MainClauses.ArithmeticGeometry.Name.OverField`

```lean
def OverField : Prop := Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) ∧ Sums D k ∧ Algebraic D k ∧ ∀ n : ℕ,
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (R : Gal(AlgebraicClosure k/k) →* GL (Fin n) (PadicAlgCl ℓ)), IsGeometric R →
    FontaineMazurTheory.SatoTate.Law σ.toRingHom R ∧ ∃ (A B : Isob k) (ρ : Rep D k n), IsLAlgebraic A ∧ MainClauses.ArithmeticGeometry.Matches σ R A ∧ IsUnitaryPart (satI A) B ∧ IsParameter B ρ) ∧
  ∀ ρ : Rep D k n, ∃ L q, IsField ρ L q ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) R A B c K, IsGeometric R → MainClauses.ArithmeticGeometry.Matches σ R A → IsUnitaryPart (satI A) B → IsParameter B ρ →
    IsMaximalCompact (algebraicGroup σ.toRingHom R) K → ∃ (p : K →* Gal(L/k)) (e : _), Agree σ R q c p e ∧ Aligned p q e
```


**L25577–25578**  `MainClauses.ArithmeticGeometry.Name.Cases`

```lean
def Cases : Prop := ∀ (n : ℕ) B (ρ : Rep D k n), IsParameter B ρ →
  ((∀ π ∈ B, Squarefree π.rk) ∨ (B.card = 1 ∧ LowRank n) ∨ ∀ x ∈ connectedComponent (1 : image ρ), ∀ y ∈ connectedComponent (1 : image ρ), Commute x y) → IsRigid (image ρ)
```


**L25580–25582**  `MainClauses.ArithmeticGeometry.Name.Conjugate`

```lean
def Conjugate : Prop := ∀ (n : ℕ) (ρ : Rep D k n) L q, IsField ρ L q → IsRigid (image ρ) → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) R A B c K,
  IsGeometric R → MainClauses.ArithmeticGeometry.Matches σ R A → IsUnitaryPart (satI A) B → IsParameter B ρ → IsMaximalCompact (algebraicGroup σ.toRingHom R) K →
    ∃ (p : K →* Gal(L/k)) (e : _) (b : _), Agree σ R q c p e ∧ Carries p q e b ⊤
```


**L32217–32224**  `SectionsAndComplements.Close.WeilForm.GrandRiemann`

```lean
def GrandRiemann : Prop := ForFamilies fun F k _ _ _ _ f => LocalParameters F k f ∧ Nonempty (Parameters F k f) ∧
  (∀ (m : ℕ) (r : L F k f →* U m), IsContinuous r → ∃ (c : Constituents k) (Y : Isob k) (μ : Multiset ℂ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ),
    (∀ (l : Parameters F k f) (c' : Constituents k), Lists c' r l ↔ c' = c) ∧
    Completes (fun v => euler (RamanujanSelberg.q v) (c.artin v)) μ (poles Y) C η Λ ∧ (∀ z, (μ.map fun x => (Gammaℝ (z + x))⁻¹).prod = c.archimedeanLFactorInv z) ∧ (∀ z, Λ z = 0 → z.re = 1 / 2) ∧
    (∀ᶠ v in cofinite, c.deligneLanglandsEpsilonFactor v = 1) ∧ (∀ z, η * (C : ℂ) ^ (1 / 2 - z) = c.epsInf * ∏ᶠ v, c.deligneLanglandsEpsilonFactor v z) ∧ (∀ v z, euler (RamanujanSelberg.q v) (c.artin v) z = ParameterLFactorInv (c.fin v) z) ∧
    AutomorphicTensorProduct.Unit Y ∧ AutomorphicTensorProduct.rank Y = m ∧ (∀ v, finiteParameter (ptV k v) Y = c.fin v) ∧ realParameter Y = c.real ∧ complexParameter Y = c.complex ∧ Riemann Y 0 (poles Y) ∧
    (∀ Y' : Isob k, AutomorphicTensorProduct.Unit Y' → (∀ᶠ v in cofinite, finiteParameter (ptV k v) Y' = c.fin v) → Y' = Y) ∧ ∀ Y', IsLift (fun a => (r a).val) Y' ↔ Y' = Y) ∧
  ∀ (m : ℕ) (r : Lift.L k f →* U m), IsContinuous r → IsContinuous (fun a : L F k f => r (galois a)) ∧ ∀ Y, IsLift (fun a : L F k f => (r (galois a)).val) Y ↔ Transfer.IsLift r Y
```


**L32941–32946**  `SectionsAndComplements.Close.NonUnitaryPairs.GrandRiemann`

```lean
def GrandRiemann : Prop := ∀ n r (m : Fin r → ℕ) (π : ∀ i, Rep F (m i)) (ψ : Fam F n) x (φ : ∀ i, Fam F (m i)), ψ.IsIsobaricSum rec π x → (∀ i, (π i).Rec rec (φ i)) →
  (∀ u, Isobaric rec ψ u ↔ Set.range x ⊆ u) ∧ (∃ P, Mixed ε ψ φ x P ∧ ∀ i z, (P i).count z = if IsAbs (π i) z then 1 else 0) ∧
  ∀ n' r' (m' : Fin r' → ℕ) (π' : ∀ j, Rep F (m' j)) (ψ' : Fam F n') x' (φ' : ∀ j, Fam F (m' j)) χ (τ : ∀ p : Fin r × Fin r', Fam F (m p.1 * m' p.2)),
    ψ'.IsIsobaricSum rec π' x' → (∀ j, (π' j).Rec rec (φ' j)) → ψ.IsTensorFamily ψ' χ → (∀ p, (φ p.1).IsTensorFamily (φ' p.2) (τ p)) →
    (∀ u, Isobaric rec χ u ↔ Set.range x + Set.range x' ⊆ u) ∧ (∀ p, Isobaric rec (τ p) {x p.1 + x' p.2}) ∧
      ∃ P, Mixed ε χ τ (fun p => x p.1 + x' p.2) P ∧ ∀ p z, (P p).count z = if Contra (π p.1) (π' p.2) z then 1 else 0
```


**L32948–32953**  `SectionsAndComplements.Close.NonUnitaryPairs.Exist`

```lean
structure Exist : Prop where
  exponent (n) (π : Rep F n) : π.Cuspidal → ∃! x, π.HasCentralExponent₃ x
  sums (r) (m : Fin r → ℕ) (π : ∀ i, Rep F (m i)) : (∀ i, (π i).Cuspidal) →
    ∃ (ψ : Fam F (∑ i, m i)) (x : _) (φ : ∀ i, Fam F (m i)), ψ.IsIsobaricSum rec π x ∧ ∀ i, (π i).Rec rec (φ i)
  abs (z : ℂ) : ∃ π : Rep F 1, π.Cuspidal ∧ π.HasCentralExponent₃ (-z.re) ∧ IsAbs π z
  contra (n) (π : Rep F n) (x) (z : ℂ) : π.Cuspidal → π.HasCentralExponent₃ x → ∃ π' : Rep F n, π'.Cuspidal ∧ π'.HasCentralExponent₃ (-x - z.re) ∧ Contra π π' z
```


**L32955–32957**  `SectionsAndComplements.Close.NonUnitaryPairs.AutomorphicFormDictionary`

```lean
def AutomorphicFormDictionary : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* F) n (ψ : Fam F n) A, Has σ ψ A →
  (∀ X, globalEpsilon ε X ψ = epsilon A) ∧ IsConductor A (globalConductorNorm ψ) ∧ (∀ u, Isobaric rec ψ u ↔ Growth.exponents A ⊆ u) ∧
    Riemann ε ψ (Growth.exponents A) (Growth.allPoles A) ‖epsilon A (1 / 2)‖
```


**L32998–33002**  `SectionsAndComplements.Close.Gb.GrandRiemann`

```lean
def GrandRiemann : Prop := (∀ n (ψ : Fam F n), Isobaric rec ψ .univ → ∃ ξ, HasExponents rec ψ ξ) ∧
  ∀ (s : ℕ) (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] (n : Fin s → ℕ) (ψ : ∀ i, Fam (E i) (n i)), (∀ i, Isobaric rec (ψ i) .univ) →
    (∀ v : RamanujanSelberg.Pl F, (∃ ι, IsOver v ι) ∧ ∀ ι, IsOver v ι → ∃ l N, IsFin ψ v ι l N) ∧ (∀ θ : AlgebraicClosure F →+* ℂ, ∃ l, IsInf ψ θ l) ∧
    ∀ (m : ℕ) (r : LGroup ℂ F E n →* GL (Fin m) ℂ), IsHolomorphic r → IsHolomorphic (dual r) ∧ (IsIrreducible r → ∀ x, ∃ y : ℝ, ∀ z, (r (central x z)).val = exp (z * y) • 1) ∧
      One (IsFunctorialLift r ψ) ∧ ∀ χ, IsFunctorialLift r ψ χ → IsLFunction ε rec r ψ χ
```


**L33099–33099**  `SectionsAndComplements.Close.Gr.Result`

```lean
def Result : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], OverField a ε rec F
```


**L33271–33272**  `SectionsAndComplements.Close.Gb.SatoTate`

```lean
def SatoTate : Prop := LanglandsGroup ∧ Field.Choices F ∧ Twists rec F ∧ ∀ D : Datum, D.IsLanglands → ∀ (k : Fld) [NumberField k] (σ : k ≃+* F),
  Parameters rec D σ ∧ Sums ε rec D σ ∧ Groups rec D σ ∧ Algebraic rec D σ ∧ Cohomology rec D σ ∧ Components rec D σ
```


**L33372–33375**  `SectionsAndComplements.Close.Gr.TwoGroups`

```lean
def TwoGroups : Prop := ∀ D D' : Datum, D.IsLanglands → D'.IsLanglands → ∀ (k k' : Fld) [NumberField k] [NumberField k'] (σ : k ≃+* F) (σ' : k' ≃+* F) θ θ', Field.IsChart σ θ → Field.IsChart σ' θ' →
  (∀ n (ψ : Fam F n) (ρ : Param.Rep D k n) (ρ' : Param.Rep D' k' n), Gb.IsParameter σ ψ ρ → Gb.IsParameter σ' ψ ρ' → ∃ L q q' e, Agree σ σ' θ θ' ρ ρ' (IsRigid (image ρ)) L q q' e) ∧
  ∀ (I : Type) [Fintype I] (n : I → ℕ) (ψ : ∀ i, Fam F (n i)) (ρ : ∀ i, Param.Rep D k (n i)) (ρ' : ∀ i, Param.Rep D' k' (n i)), (∀ i, Gb.IsParameter σ (ψ i) (ρ i) ∧ Gb.IsParameter σ' (ψ i) (ρ' i)) →
    ∃ L q q' e, Agree σ σ' θ θ' (family ρ) (family ρ') (CentralIsogenyKernel (image (family ρ)) = ⊥) L q q' e
```


**L33538–33538**  `SectionsAndComplements.Close.Gu.Products`

```lean
def Products : Prop := ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → ∀ (F : Type) [Field F] [NumberField F], Sums rec F ∧ ∃ ord, IsOrder (F := F) rec ord
```


**L33594–33596**  `MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.Orders`

```lean
def Orders : Prop := ∀ (k : Fld) [NumberField k], (∃! ord : Isob k → ℂ → ℤ, IsOrder ord) ∧ ∀ (A : Isob k) Ξ f, IsContinuation A Ξ f →
  IsComplete A (fun s => Ξ s / ((allPoles A).map fun z => (s - z) * (s - 1 - z)).prod) ∧ (A ≠ 0 → ¬OrderLtOne Ξ) ∧ (∀ Ξ' f', IsContinuation A Ξ' f' → Ξ' = Ξ ∧ f' = f) ∧
  ∀ B Ξ' f', IsContinuation B Ξ' f' → IsContinuation (A + B) (Ξ * Ξ') (f * f')
```


**L33602–33610**  `MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.Lifts`

```lean
def Lifts : Prop := ForParameters fun {D k} _ _ {E} _ {f} φ => ∀ (m : ℕ) (r : Lift.L k f →* Lift.U m) (l : Lift.Parameters k f) (F : Lift.Constituents k),
  (Continuous fun a : Dual k E (fun i => AutomorphicTensorProduct.rank (f i)) × Gal k => r ⟨a.1, a.2⟩) → F.ListsConstituents r l → let C := Continues (fun v => euler (RamanujanSelberg.q v) (F.artin v)) F.archimedeanLFactorInv {s | 1 < s.re}
  let a (v : AutomorphicTensorProduct.Pl k) (Φ : WW k (ptV k v).P) := (r (l.fin v (Φ, 1))).val.trace
  ∃ T : Multiset ℝ, (∀ (τ : ℝ) ν, IsNorm D k (-(τ * I)) ν → T.count τ = Transfer.multiplicity (r.comp φ) ν) ∧ T.count 0 = Transfer.multiplicity (r.comp φ) 1 ∧
    (1 < m → Irred ((Submonoid.subtype _).comp (r.comp φ)) → T = 0) ∧
    ((∃ Λ, C Λ) ∧ ∀ Λ, C Λ → (∀ τ : ℝ, meromorphicOrderAt Λ (1 + τ * I) = (-T.count τ : ℤ) ∧ meromorphicOrderAt Λ (τ * I) = (-T.count τ : ℤ)) ∧
      (∀ s, (meromorphicOrderAt Λ s < 0 → s.re = 0 ∨ s.re = 1) ∧ (0 < meromorphicOrderAt Λ s → s.re = 1 / 2)) ∧ (0 < m → {s | 0 < meromorphicOrderAt Λ s}.Infinite)) ∧
    ∀ Φ : ∀ v, WW k (ptV k v).P, (∀ v, deg k (ptV k v).P (Φ v) = -1) →
      GeneralLinearForms.MainStatements₂.PrimeSum (fun v => a v (Φ v)) (Joint.primeNumberMainTerm T) ∧ Joint.HasLogarithmicMean (fun v => a v (Φ v)) (T.count 0)
```


**L33613–33616**  `MainClauses.ArithmeticGeometry.Rest.ZerosAndPoles.ComplexLifts`

```lean
def ComplexLifts : Prop := ForParameters fun {D k} _ _ _ _ {f} φ => ∀ x m (r : _ →* GL (Fin m) ℂ) Y (y : ℝ), IsHolomorphic r → IsComplexLift f x r Y →
  let V : Submodule ℂ (Fin m → ℂ) := ⨅ z, LinearMap.ker ((r (central x z)).val - exp (z * y) • 1).mulVecLin
  AutomorphicTensorProduct.rank (part Y y) = Module.finrank ℂ V ∧ ∀ (τ : ℝ) ν, IsNorm D k (-(τ * I)) ν →
    Y.count (normPower k (y - τ * I)) = Module.finrank ℂ (V ⊓ ⨅ g, LinearMap.ker ((r (compact (φ g))).val - ν g • 1).mulVecLin : Submodule ℂ (Fin m → ℂ))
```


## Results.eigenvalueOneQuarter

**L37738–37738**  `Results.eigenvalueOneQuarter`

```lean
theorem eigenvalueOneQuarter : (type_of% @eigenvalue_one_quarter_implies_artin) ∧ type_of% @artin_type_implies_artin := sorry
```


**L6536–6544**  `FontaineMazurTheory.WeightZeroImpliesFiniteImage`

```lean
def WeightZeroImpliesFiniteImage : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ →
    {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ σ ≠ 1}.Finite →
    (∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal → (ℓ : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 →
      (ρ '' 𝔓.inertia Gal(AlgebraicClosure K/K)).Finite) →
    (Set.range ρ).Finite
```


**L8117–8117**  `LocalCorrespondence.EpsilonFactorFunction`

```lean
abbrev EpsilonFactorFunction := ∀ x : LF, AddChar x.K Circle → (x.W → ℂ) → ℂ
```


**L8122–8122**  `LocalCorrespondence.ArtinMapFamily`

```lean
abbrev ArtinMapFamily := ∀ x : LF, x.W →* x.Kˣ
```


**L8242–8242**  `LocalCorrespondence.Rec`

```lean
abbrev Rec := ∀ x n, Irr x n → WD x n
```


**L8273–8273**  `LocalCorrespondence.IsLocalLanglandsData`

```lean
def IsLocalLanglandsData (a : ArtinMapFamily) (ε : EpsilonFactorFunction) (r : Rec) : Prop := IsArt a ∧ IsEps a ε ∧ IsLocalLanglandsCorrespondence a ε r
```


**L18033–18035**  `FiniteCoverTheory.Statement.ArtinAtEveryPrime`

```lean
def ArtinAtEveryPrime : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : Eigenform F), IsAlgebraic f 0 →
  ∃ r : GaloisGroup F →ₜ* GL (Fin 2) ℂ, (Set.range r).Finite ∧ IsIrreducible r ∧
    ∀ v : HeightOneSpectrum (𝓞 F), ¬v.asIdeal ∣ f.level → HasPolynomial r v (polynomial (satake f) 0 v)
```


**L22724–22724**  `MainClauses.ArithmeticGeometry.Artin.Correspondence`

```lean
def Correspondence : Prop := IsRecs rec' ∧ LocalConstantsAreDeligne ∧ Components ∧ Bijection ∧ Unramified ∧ ArtinConjectureAndRiemannHypothesis ∧ RootsOfUnity ∧ RankTwo
```


**L24360–24363**  `MainClauses.ArithmeticGeometry.Newform.LocalGlobal`

```lean
def LocalGlobal : Prop := (∃ (k : Fld) (_ : NumberField k), Nonempty (k ≃+* ℚ)) ∧
  (∀ (κ N) (χ : DirichletCharacter ℂ N) (f a), IsNew κ χ f a → ∃ (x : ℂ), ∃ b e η, Normal κ χ (x • f) b e η) ∧ ∀ (k : Fld) [NumberField k], Nonempty (k ≃+* ℚ) →
  ∀ (κ N) (χ : DirichletCharacter ℂ N) (f b e η), Normal κ χ f b e η →
    ∃ π : CF k, (∀ A : Isob k, HasEigenvalues χ b A ↔ A = {π}) ∧ IsLocalGlobal κ χ b e η π
```


**L24864–24866**  `MainClauses.ArithmeticGeometry.Formal.ArtinAdicComplexComparison`

```lean
def ArtinAdicComplexComparison : Prop := ∀ (k : Fld) [NumberField k] (i : Qb ≃ₐ[k] AlgebraicClosure k) (ℓ n : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (A : Isob k),
  (∀ ρ : Rep k n, Continuous ρ → (Corresponds ρ A ↔ FunctorialOperations.Corresponds i σ (adicRepOfComplex ρ σ) A)) ∧ ∀ τ : FunctorialOperations.Rep k ℓ n, FunctorialOperations.Corresponds i σ τ A →
    [AutomorphicTensorProduct.Unit A ∧ Artin.IsArtinType A, ∃ ρ, τ = adicRepOfComplex ρ σ ∧ Corresponds ρ A, (Set.range τ).Finite, ∀ e, FunctorialOperations.Weights i τ e (Multiset.replicate n 0)].TFAE
```


**L24896–24898**  `Quarter.EigenvaluesAreAlgebraic`

```lean
def EigenvaluesAreAlgebraic : Prop :=
  ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ), 0 < N → IsMaassForm N χ f →
    f ≠ 0 → (∀ n, 0 < n → maassHecke χ n f = a n • f) → ∀ n, 0 < n → IsAlgebraic ℚ (a n)
```


**L25007–25015**  `MainClauses.ArithmeticGeometry.MaassFormsAdelic.Result`

```lean
structure Result : Prop where
  correspondence : AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec'
  forms : ∀ N > 0, ∀ χ : DirichletCharacter ℂ N, DefinitionsAgree χ ∧ Eigenvalues χ
  systems : Systems
  coefficients (t N) (χ : DirichletCharacter ℂ N) (f b e η) : Normal (.maass t) χ f b e η → Coefficients χ t f b e
  oldforms (κ N) (χ : DirichletCharacter ℂ N) (f a) : IsEigenform κ χ f a → ∃ M, ∃ ψ : DirichletCharacter ℂ M, ∃ g b e η, IsSource χ κ f a ψ g b e η
  converse : Converse
  nonempty : (∃ N, ∃ χ : DirichletCharacter ℂ N, ∃ f b e η, Normal (.maass 0) χ f b e η) ∧
    (∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k), Nonempty (k ≃+* ℚ)) ∧ ∃ σ, IsConjugation σ
```


**L30765–30765**  `SectionsAndComplements.Close.Two.RankTwoAndConverse`

```lean
def RankTwoAndConverse : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], MainClauses.ArithmeticGeometry.Eigen.RankTwo k ∧ Converse k
```


**L30767–30767**  `SectionsAndComplements.Close.Two.Existence`

```lean
def Existence : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], ∃ f : Eigenform k, IsAlgebraic f 0
```


**L31134–31134**  `MainClauses.ArithmeticGeometry.Congruence.EigenvalueOneQuarterClassicalForms`

```lean
def EigenvalueOneQuarterClassicalForms : Prop := (∀ (F : Type) [Field F] [NumberField F], Quarter F ∧ Tie F ∧ Hyperbolic F ∧ Hecke F) ∧ ∀ N > 0, Rational N
```


**L31312–31323**  `MainClauses.ArithmeticGeometry.DescentOverNumberFields.ArtinType`

```lean
structure ArtinType : Prop where
  unramified (n : ℕ) (r : Galois F ℂ n) (A : Sum F) (v : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 (AlgebraicClosure F))) : IsArtin rec A r → 𝔓.IsMaximal → 𝔓.LiesOver v.asIdeal →
    ((∀ π ∈ A, ∃ a, π.1.2.HasSatakeParameters v a) ↔ ∀ g ∈ 𝔓.inertia Gal(AlgebraicClosure F/F), r g = 1) ∧
    ∀ (a : CuspidalRepresentation F → Multiset ℂ) g, (∀ π ∈ A, π.1.2.HasSatakeParameters v (a π)) → IsFrobenius v 𝔓 g → (r g⁻¹).val.charpoly.roots = A.bind a
  roots (n : ℕ) (ψ : Fam F n) (A : Sum F) : IsFamily rec A ψ → IsUnitary A → IsArtinType ψ → ∃ M : ℕ, 0 < M ∧ ∀ v,
    (∀ a : CuspidalRepresentation F → Multiset ℂ, (∀ π ∈ A, π.1.2.HasSatakeParameters v (a π)) → ∀ α ∈ A.bind a, α ^ M = 1) ∧
    ∃ b : Multiset ℂ, (∀ α ∈ b, α ^ M = 1) ∧ ∀ (X : CompletedLFunctionResults.Aux F) s, CompletedLFunctionResults.InverseLocalLFactor₂ X ψ (.inl v) s = (b.map fun α => 1 - α * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod
  adic (ℓ n : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) :
    let a (r : Galois F ℂ n) : Galois F (PadicAlgCl ℓ) n := (GeneralLinearGroup.map ι.symm.toRingHom).comp r
    (∀ r : Galois F ℂ n, Continuous r → Geometric (a r) ∧ IsSemisimple (a r) ∧ ∀ ψ, Isobaric rec ψ .univ → (ψ.Gal r ↔ Matching ι (a r) ψ)) ∧
    ∀ (τ : Galois F (PadicAlgCl ℓ) n) ψ, Geometric τ → IsSemisimple τ → Isobaric rec ψ .univ → Matching ι τ ψ →
      [Isobaric rec ψ {0} ∧ IsArtinType ψ, ∃ r, τ = a r ∧ Continuous r ∧ ψ.Gal r, (Set.range τ).Finite, ∀ e, Field.HasWeights τ e (Multiset.replicate n 0)].TFAE
```


**L31462–31467**  `MainClauses.ArithmeticGeometry.Congruence.Conductor`

```lean
def Conductor : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : GaloisRep F ℂ 2), FiniteCoverTheory.Statement.IsIrreducible r → ∃ a β, HasFactors r a β ∧ ∀ k,
  (∀ 𝔫 χ f b, IsEigenform 𝔫 χ k quarter f b → IsArtinOf 𝔫 χ k f b r →
    ∀ v, a v ≤ multiplicity v.asIdeal 𝔫 ∧ (a v = multiplicity v.asIdeal 𝔫 → hecke χ f v = (β v).sum • f)) ∧
  ((∀ w c, IsConjugation w c → (r c).val.det = (-1) ^ k w) →
    ∃ 𝔫 χ f b, IsEigenform 𝔫 χ k quarter f b ∧ IsArtinOf 𝔫 χ k f b r ∧ (∀ v, a v = multiplicity v.asIdeal 𝔫) ∧
      ∀ χ' f' b', IsEigenform 𝔫 χ' k quarter f' b' → IsArtinOf 𝔫 χ' k f' b' r → ∃ c : ℂ, f' = c • f)
```


**L31872–31879**  `SectionsAndComplements.Close.SenTheory.EveryField`

```lean
def EveryField : Prop := ∀ (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)), Continuous ρ →
  Nonempty (AlgebraicClosure F →+* PadicAlgCl ℓ) ∧ (∀ e, ∃ K r, IsLocal ρ e K r) ∧
  [FiniteInertia ρ,
    ∀ e, FontaineMazurTheory.HasSignedWeights ρ e (Multiset.replicate n 0),
    ∀ e K r, IsLocal ρ e K r → ∀ τ, PadicHodge.HasHT K.fixingSubgroup r τ (Multiset.replicate n 0),
    FontaineMazurTheory.IsDeRham ρ ∧ ∀ e K r, IsLocal ρ e K r → ∀ a, gradedPieceDim (deRhamEmbeddingPart K r 1) a = (Multiset.replicate n 0).count a].TFAE ∧
  ((Set.range ρ).Finite ↔ FinitelyRamified ρ ∧ ∀ e, FontaineMazurTheory.HasSignedWeights ρ e (Multiset.replicate n 0)) ∧
  ((Set.range ρ).Finite → IsSemisimple ρ)
```


**L31881–31887**  `SectionsAndComplements.Close.SenTheory.ContinuousRepresentationEquivalences`

```lean
def ContinuousRepresentationEquivalences : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (ℓ n : ℕ) [Fact ℓ.Prime],
  Nonempty (CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) ∧ Nonempty (PadicAlgCl ℓ ≃+* ℂ) ∧ Nonempty (CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) ∧
  ∀ (i : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k) (σ : PadicAlgCl ℓ ≃+* ℂ) (τ : FunctorialOperations.Rep k ℓ n), Continuous τ →
    [∃ A, FunctorialOperations.Corresponds i σ τ A ∧ AutomorphicTensorProduct.Unit A ∧ Artin.IsArtinType A,
      ∃ ρ A, τ = Formal.adicRepOfComplex ρ σ ∧ Formal.Corresponds ρ A,
      (Set.range τ).Finite,
      FinitelyRamified τ ∧ ∀ e, FunctorialOperations.Weights i τ e (Multiset.replicate n 0)].TFAE
```


## Results.points_are_zeros_definition

**L37753–37753**  `Results.points_are_zeros_definition`

```lean
theorem points_are_zeros_definition : GaussianFoundations.Points.PointsAreZeros ∧ GaussianFoundations.Points.ZerosArePoints ∧ GaussianFoundations.Points.HardExampleExists ∧ MainClauses.ArithmeticGeometry.Zeros.PresentationsExist := sorry
```


**L19018–19021**  `GaussianFoundations.Points.PointsAreZeros`

```lean
def PointsAreZeros : Prop := ScalarsExist ∧
  ∀ (k : Type) [Field k] [Ground k] (L : Lin) [World L] [Sheaves L] [Places L] [Integers.Large L] [Module k L.M] [Scalars k L]
    (Θ : Integers.Theta L) (Z : Flow) (N : Cover Θ Z), Z.Lie → RationalPointsTheorem k N ∧
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H), h.PairsSpan ∧ h.TheoremB ∧ h.RationalPointsDuality
```


**L19023–19026**  `GaussianFoundations.Points.ZerosArePoints`

```lean
def ZerosArePoints : Prop :=
  ∀ (k : Type) [Field k] [Ground k] [CharZero k] (L : Lin) [World L] [Sheaves L] [Places L] [Integers.Large L] [Module k L.M] [Scalars k L]
    (Θ : Integers.Theta L) (Z : Flow) (N : Cover Θ Z), Z.Lie → Hard L →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H), h.ZerosArePoints₂
```


**L19042–19042**  `GaussianFoundations.Points.HardExampleExists`

```lean
def HardExampleExists : Prop := ∃ (L : Lin) (_ : World L), IsExample L ∧ Hard L
```


**L37238–37242**  `MainClauses.ArithmeticGeometry.Zeros.PresentationsExist`

```lean
def PresentationsExist : Prop := ∀ (k : Type) [Field k] [Ground k],
  ((∀ (μ : Type) [Finite μ] (E : M k → Submodule k (μ → k)), IsBundle E → Nonempty (Presentation E)) ∧ Nonempty (Presentation (line (k := k)))) ∧
  ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Large L] [Module k L.M] [Scalars k L] (Θ : Integers.Theta L) (Z : Flow) (N : Cover Θ Z), Z.Lie →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (h : H1 k N H) (C : CurveOf k N), ∃ (S : Set Site) (g : Equiv.Perm Site),
      S.Countable ∧ C.c.σ.sites ⊆ S ∧ Disjoint S (g '' S) ∧ ∀ (n : ℕ) (u : Fin n → H), ∃ P, h.SharpOn (S \ C.c.σ.sites) P u
```


## Results.shtukas_definition

**L37755–37755**  `Results.shtukas_definition`

```lean
theorem shtukas_definition : AbelianMotives.Shtukas ∧ ∀ B : AbelianMotives.Base, (type_of% (GaussianFoundations.Crossings.κ_spec B.R.curve)) ∧ B.R.curve.square.thin.NeBot := sorry
```


**L10685–10685**  `GaussianFoundations.Flow.carrier`

```lean
  carrier : Type
```


**L10686–10686**  `GaussianFoundations.Flow.group`

```lean
  [group : Group carrier]
```


**L10757–10757**  `GaussianFoundations.Flow.instMeasurableSpaceCarrier`

```lean
instance instMeasurableSpaceCarrier : MeasurableSpace Z := borel Z
```


**L11039–11039**  `GaussianFoundations.Lin.Place`

```lean
abbrev _root_.GaussianFoundations.Lin.Place (L : Lin) [World L] [Sheaves L] [Orders L] : Type := Orders.Place L
```


**L11045–11045**  `GaussianFoundations.Places.instMeasureSpacePlace`

```lean
instance instMeasureSpacePlace : MeasureSpace L.Place := Orders.measure
```


**L11061–11081**  `GaussianFoundations.Places.Smith.toOrders`

```lean
class Smith (L : Lin) [World L] [Sheaves L] extends Orders L where
  law_move {ι : Type} [Finite ι] (g) (F : L.Sheaf ι) (v : L.Place) : law (move g F) v = law F v
  continuous_law {ι : Type} [Finite ι] (F : L.Sheaf ι) {g : ℝ≥0∞ → ℝ} : Continuous g → Continuous fun v : L.Place => ∫ e, g e ∂law F v
  measurable_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) : Measurable fun p : L.Place × ℝ => tail F p.1 p.2
  corank_le_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) (v a) : sheafCorank F ≤ tail F v a
  tail_sheaf {ι : Type} [Finite ι] (X : L.Sub ι) (v a) : tail (sheaf X) v a = sheafCorank (sheaf X)
  tail_anti {ι : Type} [Finite ι] {F G : L.Sheaf ι} (h : F ≤ G) (v a) : tail G v a ≤ tail F v a
  tail_prod {ι κ : Type} [Finite ι] [Finite κ] (F : L.Sheaf ι) (G : L.Sheaf κ) (v a) : tail (F.prod G) v a = tail F v a + tail G v a
  tail_le_of_injective {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : L.Sheaf ι} {G : L.Sheaf κ}
    (h : sheaf (sat F) ⊓ G.comap f = F) (v a) : tail F v a - sheafCorank F ≤ tail G v a - sheafCorank G
  tail_le_of_surjective {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : L.Sheaf ι} {G : L.Sheaf κ} (h : F.map f ≤ G)
    (h' : sheaf (sat G) ≤ (sheaf (sat F)).map f ⊔ G) (v a) : tail G v a - sheafCorank G ≤ tail F v a - sheafCorank F
  tail_map_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y : L.Sub ι} (hX : Bdl X) (hY : Bdl Y) (v a) :
    tail ((sheaf X).map f) v a ≤ tail ((sheaf Y).map f) v a + exc Y X
  lenTo_map_le {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F G : L.Sheaf ι} (h : F ≤ G) (v a) :
    lenTo (G.map f) v a - lenTo (F.map f) v a ≤ lenTo G v a - lenTo F v a
  ae_integrableOn_tail {ι : Type} [Finite ι] (F : L.Sheaf ι) : ∀ᵐ v : L.Place, IntegrableOn (fun a => tail F v a - sheafCorank F) (Ioi 0)
  integrable_locLen {ι : Type} [Finite ι] (F : L.Sheaf ι) : Integrable (locLen F)
  hiddenLength_anti {ι : Type} [Finite ι] {F G : L.Sheaf ι} : F ≤ G → sat G ≤ sat F → hid G ≤ hid F
  locLen_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F G : L.Sheaf ι} : F ≤ G → sat G ≤ sat F → ∀ᵐ v : L.Place,
    locLen F v - locLen G v = (locLen (F ⊓ ker f) v - locLen (G ⊓ ker f) v) + (locLen (F.map f) v - locLen (G.map f) v)
```


**L11103–11132**  `GaussianFoundations.Places.toSmith`

```lean
class Places (L : Lin) [World L] [Sheaves L] extends Smith L where
  law_product {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} (h : Sheaf.Apart F G) (v : L.Place) :
    law (F ⊠ G) v = law F v ∗ law G v
  tail_left_sup_right {ι κ : Type} [Finite ι] [Finite κ] {F : L.Sheaf ι} {G : L.Sheaf κ} (h : Sheaf.Apart F G) (v a) :
    tail (F.left κ ⊔ G.right ι) v a = tail F v a * tail G v a
  tail_sup_inf {ι : Type} [Finite ι] {S} {I : L.Sheaf Unit} {F G : L.Sheaf ι} (hI : Lies S I) (hF : Lies Sᶜ F) (hG : Lies Sᶜ G)
    (h : F ≤ G) (v a) : tail (F ⊔ G ⊓ I.pow ι) v a = tail G v a + (tail F v a - tail G v a) * tail I v a
  tail_sorted {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) {v a s} (hs : ∀ i < m, tail (I i) v a = s) (k) :
    tail (sorted I m k) v a = 1 - binTail (1 - s) m k
  law_words {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) (k) (v : L.Place) :
    law (words I m k) v = (Measure.pi fun i : Fin m => law (I i) v).map (wordOrder k)
  hiddenLength_sup_pow {ι : Type} [Finite ι] {I : L.Sheaf Unit} {F : L.Sheaf ι} : Sheaf.Apart I F → hid (F ⊔ I.pow ι) = sheafCorank I * hid F + sheafCorank F * hid I
  hiddenLength_sorted_le {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) {r d} (hr : ∀ i < m, rk (sat (I i)) = r) (hd : ∀ i < m, hid (I i) = d) (k) :
    hid (sorted I m k) ≤ m * (1 - binTail r (m - 1) k) * d
  hiddenLength_words {I : ℕ → L.Sheaf Unit} {m : ℕ} (h : Separate I m) (k) : hid (words I m k) = hid (sorted I m k)
  order : L.Div → L.Place → ℝ
  order_nonneg (V v) : 0 ≤ order V v
  measurable_order (V) : Measurable (order V)
  integrable_order (V) : Integrable (order V)
  integral_order {V : L.Div} : 0 ≤ V → ∫ v, order V v = ddeg V
  order_add {V V' : L.Div} : 0 ≤ V → 0 ≤ V' → ∀ᵐ v : L.Place, order (V + V') v = order V v + order V' v
  order_inf {V V' : L.Div} : 0 ≤ V → 0 ≤ V' → ∀ᵐ v : L.Place, order (V ⊓ V') v = min (order V v) (order V' v)
  order_smul {V : L.Div} {c : ℝ} : 0 ≤ V → 0 ≤ c → ∀ᵐ v : L.Place, order (c • V) v = c * order V v
  law_ideal {V : L.Div} : 0 ≤ V → ∀ᵐ v : L.Place, law (ideal V) v = .dirac (ENNReal.ofReal (order V v))
  lenMod_order {ι : Type} [Finite ι] {V : L.Div} (h : 0 ≤ V) (F : L.Sheaf ι) : lenMod (order V) F = len F ((ideal V).pow ι)
  fibre : L.Place → Fibre L
  continuous_rk_image {ι : Type} [Finite ι] (F : L.Sheaf ι) : Continuous fun v : L.Place => letI := (fibre v).tensor; rk ((fibre v).image F)
  ae_rk_image {ι : Type} [Finite ι] (F : L.Sheaf ι) : ∀ᵐ v : L.Place, letI := (fibre v).tensor; rk ((fibre v).image F) = Nat.card ι - tail F v 0
  tail_inf_comap {ι : Type} [Finite ι] (f : Mat ι Unit) {Y : L.Sub ι} {I : L.Sheaf Unit} : Bdl Y → Sheaf.Apart I (sheaf Y) → ∀ᵐ v : L.Place,
    tail (sheaf Y ⊓ I.comap f) v 0 = Nat.card ι - rk Y + ((law ((sheaf Y).map f) v).prod (law I v)).real {e | e.1 < e.2}
```


**L15137–15137**  `GaussianFoundations.Integers.Realisation.curve`

```lean
  curve : Curve L' Z
```


**L16293–16293**  `GaussianFoundations.Rules.Square.thin`

```lean
def thin : Filter (Z → ℝ) := ⨅ δ > 0, 𝓟 {α | C.Diagonal δ α}
```


**L16432–16432**  `GaussianFoundations.instRegularDivisors`

```lean
instance instRegularDivisors (L : Lin) [World L] [Sheaves L] [Places L] : RegularDivisors L := sorry
```


**L16468–16468**  `GaussianFoundations.Curve.instMovingDivisors`

```lean
instance instMovingDivisors : MovingDivisors c := (Build.nonempty c).some
```


**L16470–16470**  `GaussianFoundations.Curve.instPurePlaces`

```lean
instance instPurePlaces [MovingDivisors c] : PurePlaces c := sorry
```


**L16494–16494**  `GaussianFoundations.Fibres.inst`

```lean
instance inst : Fibres c := have := ‹RegularDivisors L›; have := ‹PurePlaces c›; sorry
```


**L16530–16530**  `GaussianFoundations.Boxes.instGraphBoxes`

```lean
instance instGraphBoxes : GraphBoxes c := (exists_boxes c).some
```


**L16548–16548**  `GaussianFoundations.instGraphsOfPurePlacesOfFibres`

```lean
instance instGraphsOfPurePlacesOfFibres [PurePlaces c] [Fibres c] : Graphs c := (Graphs.nonempty c).some
```


**L16608–16654**  `GaussianFoundations.Curve.square`

```lean
def square : Square L Z where
  Const := c.C.toClass
  Alg := c.Alg
  Reg := c.Reg
  const_neutral _ _ _ := c.C.neutral
  const_alg _ _ _ := c.alg_of_const
  alg_reg _ _ _ := c.reg_of_alg
  ample := c.C.ample
  copious_alg := Constants.ample_algebraic.1
  copious_reg := Constants.ample_regular.1
  reg_step y' y s := Constants.regular_step s y' y
  reg_le h := Class.stepClosure_le le_rfl c.closed_alg
    (c.C.ample.hasSteps (fun _ _ _ => c.C.neutral) (fun _ _ _ => c.alg_of_const) Constants.ample_algebraic.1 h)
  prices := (hasManyDisjointDivisors_sheaves c).prices
  reg_smoothing r := HasManyDisjointDivisors.smoothing (hasManyDisjointDivisors_sheaves c) Constants.ample_regular.1 (Class.hasSteps_stepClosure _) fun _ => Constants.exists_regular_subbundle_near c.bdl r
  tr := c.tr
  alg_tr := c.alg_tr
  tr_one _ := c.tr_one _
  tr_tr _ _ _ := c.tr_tr ..
  tr_const _ := c.tr_const
  tr_perm _ _ _ := c.tr_perm ..
  continuous_tr _ := c.continuous_tr _
  Point := {y : c.Point // y.Fine}
  generic := Filter.comap Subtype.val c.generic
  neBot := NeBot.comap_of_range_mem inferInstance (fine.mono fun y f => ⟨⟨y, f⟩, rfl⟩)
  dom y := y.1.Dom
  val y := y.1.emb
  eventually_dom a := (c.eventually_dom a).comap _
  dom_tr {y} _ u := y.1.dom_tr u
  const_val {y} _ _ := y.1.const _
  val_const h := .of_forall fun y => y.1.map_const h
  on_val _ o := .of_forall fun y => y.1.on o
  distant h := (Rules.distant c h).comap _
  Div := c.regulars
  degree := ⟨⟨fun J => ∫ v, J.1 v, by simp⟩, fun J J' => integral_add (Constants.Regular.integrable J.2) (Constants.Regular.integrable J'.2)⟩
  degree_nonneg J := integral_nonneg_of_ae (Constants.Regular.nonneg J.2)
  len J := excMod J.1
  graph y φ := if h : IsProfile φ then ⟨_, y.2.regular h⟩ else 0
  degree_graph y φ p := by simpa [p, mass] using y.2.integral_graph p.2.1
  graph_add y φ ψ p q := by simp [p, q, p.add q, y.1.graph_add]; rfl
  Bump ψ := ∃ t, c.S.t₁ < t ∧ t < c.S.γ ∧ ψ = c.S.bump t
  genus := 450 * c.S.C₀ ^ 2
  exists_bump p := (c.S.exists_bump (Metric.closedBall_mem_nhds 1 p)).elim fun t ⟨l, l', s⟩ =>
    ⟨_, ⟨t, l, l', rfl⟩, c.S.isProfile_bump l, c.S.continuous_bump l, GraphBoxes.adj_bump l, c.S.bump_one_pos l l', fun _ z => s (subset_tsupport _ z)⟩
  box := GraphBoxes.ℓ c
  isEven := GraphBoxes.isEven
  box_eq_zero := Rules.box_eq_zero c _
```


**L16693–16696**  `GaussianFoundations.Zeros.RadonOn`

```lean
structure RadonOn (U : Set Z) (μ : Measure Z) : Prop where
  null : μ Uᶜ = 0
  finite {K} : IsCompact K → K ⊆ U → μ K < ⊤
  sfinite : SFinite μ
```


**L16971–16976**  `GaussianFoundations.Curve.IsLocal`

```lean
structure IsLocal (v : L.Place) (κ : Measure Z) : Prop extends c.IsLimit v κ where
  len {B C} : Zeros.Within univ B → Zeros.Within (tsupport B)ᶜ C → c.crossLen B C v = ∫ z, (∫ σ, Z.exp σ * B σ * C (σ * z)) ∂κ
  support {z} : z ≠ 1 → (z ∈ κ.support ↔ z ∈ c.stab v)
  inv : κ.map (·⁻¹) = κ.withDensity fun z => .ofReal (Z.exp z)⁻¹
  vanishes {B P C} : Zeros.Within univ B → Zeros.Within {1}ᶜ P → IsOpenProfile C →
    (∀ x ∈ tsupport B, ∀ y ∈ tsupport P, c.Below (C (x * y)) (B x) (P y / Z.exp x)) → c.Vanishes C B v (∫ z, P z ∂κ)
```


**L16978–16978**  `GaussianFoundations.Curve.κ`

```lean
def κ : L.Place → Measure Z := Classical.epsilon fun κ => Measurable κ ∧ (∀ v, Zeros.RadonOn {1}ᶜ (κ v)) ∧ ∀ᵐ v, c.IsLocal v (κ v)
```


**L17567–17570**  `GaussianFoundations.SlidingFunctions.Extension.toCover`

```lean
structure Extension (Θ : Integers.Theta L) (F : Frobenii Θ.primes) (Z : Flow) extends Cover Θ Z, Frobenius Θ.primes Z where
  period (p) : ∀ᵐ v ∂placesOver Θ.primes p, θ (p, v) ∈ act.periods v
  galois_θ (p) : ∀ᵐ v ∂placesOver Θ.primes p, galois (θ (p, v)) = F (p, v)
  exists_div (p) {U} : MeasurableSet U → ∃ V : L.Div, 0 ≤ V ∧ ∀ᵐ v, Places.order V v = {v | θ (p, v) ∈ U}.indicator (Θ.primes.ord p) v
```


**L28909–28928**  `AbelianMotives.Base`

```lean
structure Base where
  L₀ : Lin
  [baseModelZero : World L₀]
  [sheaves₀ : Sheaves L₀]
  [places₀ : Places L₀]
  Θ : Integers.Theta L₀
  F : Motives.Frobenii Θ.primes
  ground : SlidingFunctions.Ground Θ F
  spread : Motives.GaloisCurveConstruction.Spread Θ Θ.primes
  Z : Flow
  E : SlidingFunctions.Extension Θ F Z
  packets : SlidingFunctions.HasPackets (ground.tower E)
  L : Lin
  [world : World L]
  [sheaves : Sheaves L]
  [places : Places L]
  R : Integers.Realisation E.toCover L
  zones : Zones L
  mx : Mx zones
  tied : Tied zones R.curve E.galois
```


**L28910–28910**  `AbelianMotives.Base.L₀`

```lean
  L₀ : Lin
```


**L28911–28911**  `AbelianMotives.Base.baseModelZero`

```lean
  [baseModelZero : World L₀]
```


**L28912–28912**  `AbelianMotives.Base.sheaves₀`

```lean
  [sheaves₀ : Sheaves L₀]
```


**L28913–28913**  `AbelianMotives.Base.places₀`

```lean
  [places₀ : Places L₀]
```


**L28914–28914**  `AbelianMotives.Base.Θ`

```lean
  Θ : Integers.Theta L₀
```


**L28915–28915**  `AbelianMotives.Base.F`

```lean
  F : Motives.Frobenii Θ.primes
```


**L28918–28918**  `AbelianMotives.Base.Z`

```lean
  Z : Flow
```


**L28919–28919**  `AbelianMotives.Base.E`

```lean
  E : SlidingFunctions.Extension Θ F Z
```


**L28921–28921**  `AbelianMotives.Base.L`

```lean
  L : Lin
```


**L28922–28922**  `AbelianMotives.Base.world`

```lean
  [world : World L]
```


**L28923–28923**  `AbelianMotives.Base.sheaves`

```lean
  [sheaves : Sheaves L]
```


**L28924–28924**  `AbelianMotives.Base.places`

```lean
  [places : Places L]
```


**L28925–28925**  `AbelianMotives.Base.R`

```lean
  R : Integers.Realisation E.toCover L
```


**L37222–37223**  `AbelianMotives.Shtukas`

```lean
def Shtukas : Prop := ∃ (_ : NoisesExist) (B : Base) (S : ModelOverPrimes.Sites B.zones.D) (W : HeightedPlaceSystem), Nonempty (W.In S) ∧
  Scaling.TheoremC W ∧ Statement.RepresentationHasShtuka W ∧ LangTheoremOverIntegers W ∧ ∀ m : Positive.Motive, m.IsPositive W
```


## Results.periodRings

**L37757–37757**  `Results.periodRings`

```lean
theorem periodRings : MainClauses.ArithmeticGeometry.Ring.Rings ∧ MainClauses.ArithmeticGeometry.Ring.Functors := sorry
```


**L27256–27256**  `MainClauses.ArithmeticGeometry.Ring.Rings`

```lean
def Rings : Prop := ∀ (p : ℕ) [Fact p.Prime], Envelope p ∧ Universal p ∧ Laws p ∧ Crystalline p ∧ Constants p ∧ Regular p
```


**L27258–27260**  `MainClauses.ArithmeticGeometry.Ring.Functors`

```lean
def Functors : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (K : PadicCoeffField p) (ρ : Γ p → GL (Fin n) (Qp p)), IsRep K ρ →
  Admissibility K ρ ∧ Coefficients K ρ ∧ WeilDeligne K ρ ∧ (IsDeRham K ρ → Filtration K ρ) ∧
    (IsSemistable K ρ → WeaklyAdmissible K ρ ∧ FullyFaithful K ρ)
```


## Results.arthurForm

**L37770–37773**  `Results.arthurForm`

```lean
theorem arthurForm : ArthurParameters.ArthurRamanujanSplitReductive ∧ SectionsAndComplements.Close.SplitReductiveGroups.Result ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : ArthurParameters.Cartan ι),
    (∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), Nonempty (ArthurParameters.Chevalley C n)) ∧ (type_of% (ArthurParameters.DualLieAlgebra.exists_dual C)) ∧
    ∀ (n E : Type) [Fintype n] [DecidableEq n] [Field E] [NumberField E] (G : ArthurParameters.Chevalley C n) (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E))
      (g : ι → ℂˣ), (∀ i, ‖(g i : ℂ)‖ = 1) → G.InSpectrum v g := sorry
```


**L37261–37263**  `ArthurParameters.Cartan`

```lean
structure Cartan (ι : Type) [Fintype ι] [DecidableEq ι] where
  A : Matrix ι ι ℤ
  finite : A.IsFiniteCartan
```


**L37262–37262**  `ArthurParameters.Cartan.A`

```lean
  A : Matrix ι ι ℤ
```


**L37267–37276**  `ArthurParameters.Chevalley`

```lean
structure Chevalley (C : Cartan ι) (n : Type) [Fintype n] [DecidableEq n] where
  wt : n → ι → ℤ
  span_wt : Submodule.span ℤ (Set.range wt) = ⊤
  (e f : ι → Matrix n n ℤ)
  wt_e (i a b) : e i a b ≠ 0 → wt a = wt b + C.A i
  wt_f (i a b) : f i a b ≠ 0 → wt a = wt b - C.A i
  lie (i j) : e i * f j - f j * e i = if i = j then diagonal (wt · i) else 0
  dvd_e (i k a b) : (k ! : ℤ) ∣ (e i ^ k) a b
  dvd_f (i k a b) : (k ! : ℤ) ∣ (f i ^ k) a b
  exists_form : ∃ B : Matrix n n ℤ, B.PosDef ∧ ∀ i, (e i)ᵀ * B = B * f i
```


**L37361–37365**  `ArthurParameters.Chevalley.InSpectrum`

```lean
def InSpectrum (g : ι → ℂˣ) : Prop :=
  ∃ (m : Measure (G.Space E)) (f : _), IsProbabilityMeasure m ∧ SMulInvariantMeasure (G.points 𝔸[E]) _ m ∧ G.IsPlaneWave v g f ∧
    ∀ S : Finset (G.points (v.adicCompletion E)), ∀ ε > 0, ∃ φ : G.Space E → ℂ,
      Measurable φ ∧ eLpNorm φ 2 m = 1 ∧ (∀ k ∈ G.integral v, ∀ ω, φ (G.place v k • ω) = φ ω) ∧
      ∀ x ∈ S, eLpNorm (fun ω => G.hecke v x (fun y => φ (G.place v y⁻¹ • ω)) - G.hecke v x f * φ ω) 2 m < ε
```


**L37477–37478**  `ArthurParameters.ArthurRamanujanSplitReductive`

```lean
def ArthurRamanujanSplitReductive : Prop := ∀ (ι n : Type) [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] (C : Cartan ι),
  (∀ G : Chevalley C n, G.Arthur) ∧ ∀ (κ : Type) [Fintype κ] (D : Datum C κ) (G : Split D n), G.Arthur
```


**L37608–37608**  `SectionsAndComplements.Close.SplitReductiveGroups.Result`

```lean
def Result : Prop := Groups ∧ GeneralLinear ∧ Measures ∧ Spectrum
```


## Results.genericTempered

**L37775–37775**  `Results.genericTempered`

```lean
theorem genericTempered : ArthurParameters.GenericIwahoriTemperedness := sorry
```


**L37570–37571**  `ArthurParameters.GenericIwahoriTemperedness`

```lean
def GenericIwahoriTemperedness : Prop := ∀ (ι n : Type) [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] (C : Cartan ι),
  (∀ G : Chevalley C n, G.Ramanujan) ∧ ∀ (κ : Type) [Fintype κ] (D : Datum C κ) (G : Split D n), G.Ramanujan
```

