/- Reading edition
States the propositions of a program on derivations, valuations, germ atlases, slopes and
heights, including cone alternatives, place extensions, zero estimates, Hilbert growth
bounds and integrality of local expansions.
-/

import P.Varieties.A.AdelicSlopesAndInvariants
import P.Varieties.L.LogTensorAndJetInterfaces
import P.AdditionalResults.I.IntegralSpecializationsAndDescent

noncomputable section

open Matrix IntermediateField Set UniformBounds2 DerivationHeights.Frame2.J
open Coordinates4 (Qbar)

namespace ProjectiveVarieties2.K

section Defs
variable (k : Type) {E : Type} [Field k] [Field E] [Algebra k E] {n m q : ℕ}

def IsAdmissibleRamification (y : Fin q → E) (μ : ValuationSubring E → ℕ) : Prop := adjoin k (range y) = ⊤ ∧
  (∀ O, (∀ i, y i ∈ O) → μ O = 1) ∧ {O | ¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0}.Finite

def AdmissibleSubspaceSequence (z : Fin n → E) (μ : ValuationSubring E → ℕ) (w : ∀ O : ValuationSubring E, O.ValueGroup)
    (π : (Fin m → Fin n) → E) : Prop := ∀ O (u : Fin n → E) i D, IsValuationAdaptedBasis k O u i → IsValuationUniformizer O (u i) → TranscendenceBasisWithDualDerivations (k := k) u D → ∀ I,
  O.valuation (multilinearContract π (fun s a => D (I s) (z a)) * u i ^ (wt I i - wt I i ⌈/⌉ μ O)) ≤ w O

variable {k}

def HasHeightControl (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (x : Fin q → E) : Prop :=
  ∃ M > 0, ∃ g ≠ 0, AdaptedHeightBound D μ M (fun O => (ht x O)⁻¹) g

def IsAdmissibleValuationSet (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (𝒜 : Set (ValuationSubring E)) : Prop :=
  (∀ O ∈ 𝒜, ∃ (u : Fin n → E) (i : Fin n), IsValuationAdaptedBasis k O u i ∧ IsValuationUniformizer O (u i)) ∧ (∀ f, {O ∈ 𝒜 | f ∉ O}.Finite) ∧
    {O ∈ 𝒜 | ¬ ∀ j, PreservesValuationRingOn (D j) O univ}.Finite ∧ ∀ M g, (∀ O ∈ 𝒜, ∀ π, IsValuationUniformizer O π → HasLogJacobianValuationBound D O M (g * π ^ (M - M ⌈/⌉ μ O)) 1) → AdaptedHeightBound D μ M (fun _ => 1) g

variable {L : Type} [Field L] [Algebra k L] [Algebra E L]

structure IsAnalyticGerm (O : ValuationSubring E) (μ : ℕ) (v : AbsoluteValue L ℝ) (F : Subfield L)
    (ξ : Fin n → Derivation k L L) : Prop where
  val : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b
  sub : ∀ a, algebraMap E L a ∈ F
  keep : ∀ j, ∀ a ∈ F, ξ j a ∈ F ∧ (v a ≤ 1 → v (ξ j a) ≤ 1)
  comm : ∀ i j a, ξ i (ξ j a) = ξ j (ξ i a)
  frame : ∃ (u : Fin n → E) (i : Fin n) (D : Fin n → Derivation k E E) (s : L), IsValuationAdaptedBasis k O u i ∧ IsValuationUniformizer O (u i) ∧ TranscendenceBasisWithDualDerivations u D ∧
    (∀ j a, ξ j (algebraMap E L a) = (if j = i then s else 1) * algebraMap E L (D j a)) ∧
    (∀ c : ℕ, v s ^ c ≤ v (algebraMap E L (u i)) ^ (c - c ⌈/⌉ μ)) ∧
      v s ^ max μ 1 = v (algebraMap E L (u i)) ^ (max μ 1 - max μ 1 ⌈/⌉ μ)

variable (k L) in
structure ValuationGermData (n : ℕ) (μ : ValuationSubring E → ℕ) where
  A : ProductFormulaStructure E L
  O : A.P → ValuationSubring E
  F : A.P → Subfield L
  ξ : A.P → Fin n → Derivation k L L
  emb : ∀ p, A.e p = algebraMap E L
  germ : ∀ p, IsAnalyticGerm (O p) (μ (O p)) (A.v p) (F p) (ξ p)

variable {μ : ValuationSubring E → ℕ}

def ValuationGermData.co (X : ValuationGermData k L n μ) (z : Fin n → E) (p : X.A.P) : Matrix (Fin n) (Fin n) L :=
  of fun j a => X.ξ p j (algebraMap E L (z a))

def ValuationGermData.absoluteLogHeight2 (X : ValuationGermData k L n μ) (x : Fin q → E) : ℝ :=
  ∑ᶠ p, Real.log (⨆ i, X.A.v p (algebraMap E L (SmoothHypersurfaces2.one2 x i)))

structure IsDestabilizingData (X : ValuationGermData k L n μ) {r : ℕ} (η : Fin r → Derivation k E E) (c : X.A.P → Matrix (Fin r) (Fin r) L)
    (ε : ℝ) : Prop where
  pos : 0 < ε
  ind : LinearIndependent E η
  tensorPower2 : IsAdmissibleFamily X.A c
  slope : SlopeBoundOn X.A c univ (-ε)
  lattice : ∀ p i, ∃ κ : Fin n → L, (∀ j, κ j ∈ X.F p ∧ X.A.v p (κ j) ≤ 1) ∧
    ∀ a, ∑ j, κ j * X.ξ p j (algebraMap E L a) = ∑ j, c p i j * algebraMap E L (η j a)
  closed : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a

def iteratedCorrection {r : ℕ} {J : Type} [Fintype J] (η : Fin r → Derivation k E E) (a b : J → E) (w : List (Fin r)) : E :=
  ∑ j, a j * w.foldr (fun i f => η i f) (b j)

def HasZeroEstimate2 {r : ℕ} (η : Fin r → Derivation k E E) (x : Fin q → E) : Prop := ∃ C : ℕ, ∀ (N : ℕ) (J : Type) [Fintype J]
  (a b : J → E), (∀ j, a j ∈ Submodule.span k (range (SmoothHypersurfaces2.one2 x)) ^ N ∧ b j ∈ Submodule.span k (range (SmoothHypersurfaces2.one2 x)) ^ N) →
    (∀ w : List (Fin r), w.length ≤ C * N → iteratedCorrection η a b w = 0) → ∀ w, iteratedCorrection η a b w = 0

end Defs

def ForAllDerivationFrames (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n q : ℕ) (_ : Fin n → E) (_ : Fin n → Derivation k E E)
    (_ : Fin q → E) (_ : ValuationSubring E → ℕ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E]
  [Algebra k E] (n q : ℕ) z D y μ, TranscendenceBasisWithDualDerivations z D → IsAdmissibleRamification k y μ → Q k E n q z D y μ

def AdmissibleSetExistence2 : Prop := ForAllDerivationFrames fun _ _ _ _ _ _ _ _ D _ μ => ∃ 𝒜, IsAdmissibleValuationSet D μ 𝒜

def RationalConeAlternative : Prop := ∀ (P : Type) (Γ : AddSubgroup (P →₀ ℚ)) (H K : P →₀ ℚ), 0 ≤ H →
  (∀ p, ∃ γ ∈ Γ, ∃ c : ℕ, Finsupp.single p 1 ≤ γ + c • H) → (∃ N > 0, ∃ γ ∈ Γ, H ≤ γ + (N : ℕ) • K) ∨
    ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧ (∀ γ ∈ Γ, (γ.sum fun p a => w p * a) = 0) ∧ (H.sum fun p a => w p * a) = 1 ∧
      (K.sum fun p a => w p * a) ≤ 0

def AbsoluteValueExtension : Prop := ∀ (E L : Type) [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L] (O : ValuationSubring E)
  (π : E) (w : ℝ), IsDiscreteValuationRing O → IsValuationUniformizer O π → 0 < w → ∃ v : AbsoluteValue L ℝ, IsNonarchimedean v ∧
    v (algebraMap E L π) = Real.exp (-w) ∧
      ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b

def Germ : Prop := ∀ (k E L : Type) [Field k] [CharZero k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [IsAlgClosure E L] (n μ : ℕ) (O : ValuationSubring E) (u : Fin n → E) (i : Fin n)
  (v : AbsoluteValue L ℝ), FinitelyGeneratedExtension k E → IsValuationAdaptedBasis k O u i → IsValuationUniformizer O (u i) → IsNonarchimedean v →
  (∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) →
    ∃ (F : Subfield L) (ξ : Fin n → Derivation k L L), IsAnalyticGerm O μ v F ξ

def ControlOrDestabilizingDichotomy : Prop := ForAllDerivationFrames fun k E _ _ _ n _ z D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → HasHeightControl D μ x ∨ ∃ X : ValuationGermData k (AlgebraicClosure E) n μ,
    IsAdmissibleFamily X.A (X.co z) ∧ X.absoluteLogHeight2 x = 1 ∧ indexWeight X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0

def ForAllGermAtlases (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n : ℕ) (_ : Fin n → E) (μ : ValuationSubring E → ℕ)
    (_ : ValuationGermData k (AlgebraicClosure E) n μ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E]
  (n : ℕ) (z : Fin n → E) D μ (X : ValuationGermData k (AlgebraicClosure E) n μ), TranscendenceBasisWithDualDerivations (k := k) z D → IsAdmissibleFamily X.A (X.co z) →
    Q k E n z μ X

def EnergyConditionOfTransversality : Prop := ForAllGermAtlases fun k E _ _ _ n z μ X => ∀ (l m : ℕ) (x : Fin l → E) (π : (Fin m → Fin n) → E), π ≠ 0 →
  AdmissibleSubspaceSequence k z μ (fun O => (ht x O)⁻¹) π → 0 < X.absoluteLogHeight2 x → ¬ SlopeBoundOn X.A (X.co z) univ 0

def DestabilizingSubfoliation2 : Prop := ForAllGermAtlases fun k E _ _ _ n z _ X => indexWeight X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0 →
  ¬ SlopeBoundOn X.A (X.co z) univ 0 → ∃ (r : ℕ) (η : Fin r → Derivation k E E) (c : _) (ε : ℝ), 0 < r ∧ r < n ∧ IsDestabilizingData X η c ε

def LocalAlgebraicityStatement : Prop := ForAllGermAtlases fun k E _ _ _ _ _ _ X => ∀ (r l : ℕ) (η : Fin r → Derivation k E E) c ε (x : Fin l → E),
  IsDestabilizingData X η c ε → HasZeroEstimate2 η x

def HilbertGrowthBound : Prop := ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n l : ℕ) (x : Fin l → E), Algebra.trdeg k E = n →
  ∃ C : ℕ, ∀ N, Module.finrank k ↥(Submodule.span k (range (SmoothHypersurfaces2.one2 x)) ^ N) ≤ C * (N + 1) ^ n

def ForAllInvolutiveFamilies (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n r : ℕ) (_ : Fin n → E)
    (_ : Fin r → Derivation k E E), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (n r : ℕ)
  (z : Fin n → E) D (η : Fin r → Derivation k E E), TranscendenceBasisWithDualDerivations (k := k) z D → LinearIndependent E η →
    (∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) → Q k E n r z η

def Flat {k E : Type} [Field k] [Field E] [Algebra k E] {r : ℕ} (η : Fin r → Derivation k E E) (u : Fin (r + 1) → E) :
    Prop := ∃ P : MvPolynomial (Fin (r + 1)) E, P ≠ 0 ∧
  ∀ w, iteratedCorrection η (fun α : P.support => P.coeff α) (fun α => ∏ i, u i ^ α.1 i) w = 0

def Count2 : Prop := ForAllInvolutiveFamilies fun _ _ _ _ _ n r z η => HasZeroEstimate2 η z → ∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)

def FlatFrameDescent : Prop := ForAllInvolutiveFamilies fun k E _ _ _ n r z η => (∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)) →
  ∃ (Ω : IntermediateField k E) (y : Fin r → E) (D : Fin r → Derivation Ω E E), (∀ a ∈ Ω, ∀ i, η i a = 0) ∧ FinitelyGeneratedExtension k Ω ∧
    FinitenessOverClosure Ω E ∧ TranscendenceBasisWithDualDerivations y D

def CoordinateTransferStatement : Prop := PrimeDefects fun k Ω E _ _ _ _ _ _ => ∀ (n r m : ℕ) (z : Fin n → E) D (y : Fin r → E) D' μ w
  (π : (Fin m → Fin n) → E), TranscendenceBasisWithDualDerivations (k := k) z D → TranscendenceBasisWithDualDerivations (k := Ω) y D' → π ≠ 0 → AdmissibleSubspaceSequence k z μ w π →
    ∃ (m' : ℕ) (π' : (Fin m' → Fin r) → E), π' ≠ 0 ∧ AdmissibleSubspaceSequence Ω y μ w π'

def ControlImpliesUniformization : Prop := ForAllDerivationFrames fun k E _ _ _ _ _ _ D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → HasHeightControl D μ x → HasAdaptedMultipliers D μ

def ForAllAlgebraicBaseSetups (Q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Qbar Ω] [Algebra Ω R] [Algebra Qbar R] (d r q : ℕ)
    (_ : Fin d → Ω) (_ : Fin r → R) (_ : Fin r → Derivation Ω R R) (_ : Fin q → R) (_ : ValuationSubring R → ℕ), Prop) :
    Prop := ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Qbar Ω] [Algebra Ω R] [Algebra Qbar R] [IsScalarTower Qbar Ω R]
  (d r q : ℕ) t z D y μ, FinitelyGeneratedExtension Qbar Ω → IsTranscendenceBasis Qbar t → TranscendenceBasisWithDualDerivations z D → FinitenessOverClosure Ω R → IsAdmissibleRamification Ω y μ → HasAdaptedMultipliers D μ →
    Q Ω R d r q t z D y μ

def ExistsCompatibleWeighting : Prop := ForAllAlgebraicBaseSetups fun Ω R _ _ _ _ _ _ _ _ t z D y μ => ∃ ν : MultiplicityFunction Ω R, Scheme2 Qbar ν t z D ∧
  (∀ O, IsDiscreteValuationRingOver Ω O → ν.one2 O = μ O) ∧ ∀ (I L : Type) [Field L] [Algebra Ω L] ι O, (∀ i j, ι i (y j) ∈ O) → ν I L ι O = 1

def UniformHeightControl (k : Type) {Ω R : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] {r : ℕ}
    (D : Fin r → Derivation Ω R R) (μ : ValuationSubring R → ℕ) : Prop := ∃ m > 0, ∃ (l : ℕ) (b : Fin l → R)
  (γ : ValuationSubring R → R), (∀ O, γ O ≠ 0 ∧ ((∀ i, b i ∈ O) → γ O = 1)) ∧ ∀ s : ℕ, ∃ G ≠ 0,
    AdaptedHeightBound D μ (m * (s + 1)) (fun _ => 1) G ∧ ∀ O (n : ℕ) (u : Fin n → R) i, IsValuationAdaptedBasis k O u i → ¬ BoundContext.Over Ω O →
      HasLogJacobianValuationBound D O (m * (s + 1)) G (O.valuation (γ O))

def SpecializationIntegrality : Prop := ForAllAlgebraicBaseSetups fun Ω R _ _ _ _ _ _ _ _ t z _ y _ => ∀ (l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R),
  ∃ (l' : ℕ) (b' : Fin l' → R), ∀ (m s : ℕ), ForAllIndependentEmbeddings Qbar Ω R (Fin (s + 1)) fun L _ _ _ _ ι => ∀ (a : (Fin (s + 1) → Fin r) → Ω) D,
    TranscendenceBasisWithDualDerivations (k := Qbar) (UniformBounds2.Z t z ι) D → (∀ O, IsDiscreteValuationRingOver Qbar O → (∀ i, algebraMap Ω L (b i) ∈ O) → (∀ i j, ι i (y j) ∈ O) →
      HasLogJacobianValuationBound D O m (∑ J, a J • ∏ i, ι i (ψ (J i))) 1) → ∀ O : ValuationSubring R, BoundContext.Over Qbar O → (∀ i, b' i ∈ O) →
        ∑ J, a J • ∏ i, ψ (J i) ∈ O

def ReductionIntegralityTransfer : Prop := ForAllCharZeroFields fun k _ => ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R]
  [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → R)
  (D : κ → Derivation Ω R R), FinitelyGeneratedExtension k Ω → IsTranscendenceBasis k t → TranscendenceBasisWithDualDerivations y D → FinitenessOverClosure Ω R → ∀ (O : ValuationSubring R) i₀,
    IsValuationAdaptedBasis k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) → ∀ n, ForAllIndependentEmbeddings k Ω R (Fin (n + 1)) fun L _ _ _ _ ι =>
      let T := {O' : ValuationSubring L | IsValuationAdaptedBasis k O' (UniformBounds2.Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
      (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
        (IsValuationUniformizer O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, TranscendenceBasisWithDualDerivations (k := k) (UniformBounds2.Z t y ι) D → ∀ a, PreservesValuationRingOn (D a) O' univ)

def ModelExistenceStatement : Prop := ForAllAlgebraicBaseSetups fun _ _ _ _ _ _ _ _ _ _ _ _ D _ μ => UniformHeightControl Qbar D μ

def NoBoundsOnInvariantSubfield : Prop := ForAllGermAtlases fun k E _ _ _ _ _ μ X => ∀ (r : ℕ) (η : Fin r → Derivation k E E) c ε (Ω : IntermediateField k E)
  (y : Fin r → E) (D : Fin r → Derivation Ω E E), 0 < r → IsDestabilizingData X η c ε → (∀ a ∈ Ω, ∀ i, η i a = 0) → TranscendenceBasisWithDualDerivations y D → ¬ UniformHeightControl k D μ

def ControlFromVanishingBounds : Prop := ForAllDerivationFrames fun k E _ _ _ n _ z D _ μ => ∀ [Algebra Qbar k] (l m : ℕ) (x : Fin l → E)
  (π : (Fin m → Fin n) → E), FinitelyGeneratedExtension Qbar k → Algebra.IsAlgebraic (adjoin k (range x)) E → π ≠ 0 →
    AdmissibleSubspaceSequence k z μ (fun O => (ht x O)⁻¹) π → HasHeightControl D μ x

def ForAllTowerExtensions (Q : ∀ (k E K : Type) [Field k] [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] (_p _r : ℕ),
    Prop) : Prop := PrimeDefects fun k E K _ _ _ _ _ _ => FinitelyGeneratedExtension k K → ∀ p r : ℕ, Algebra.trdeg k E = p → Algebra.trdeg E K = r →
      Q k E K p r

def CompatiblePlaceExtension : Prop := ForAllTowerExtensions fun k E K _ _ _ _ _ _ p r => ∀ (valSubring3 : ValuationSubring E) (u : Fin p → E) i, IsValuationAdaptedBasis k valSubring3 u i →
  (∃ (O : ValuationSubring K) (w : Fin r → K), O.comap (algebraMap E K) = valSubring3 ∧
    IsValuationAdaptedBasis k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)) ∧ ∀ (O : ValuationSubring K) (n : ℕ) (u' : Fin n → K) i',
      IsValuationAdaptedBasis k O u' i' → O.comap (algebraMap E K) = valSubring3 → ∃ w : Fin r → K, IsValuationAdaptedBasis k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)

def DerivationIntegrality5 : Prop := ForAllFinGenExtensions fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i D π, IsValuationAdaptedBasis k O u i → TranscendenceBasisWithDualDerivations (k := k) u D → IsValuationUniformizer O π → ∀ j a,
  (if j = i then u i else 1) * D j a / a ∈ O ∧ (a ∈ O → (if j = i then u i / π else 1) * D j a ∈ O)

def HasRamificationIndex2 {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K) (e : ℕ) : Prop := ∀ π₀ π,
  IsValuationUniformizer (O.comap (algebraMap E K)) π₀ → IsValuationUniformizer O π → O.valuation (algebraMap E K π₀) = O.valuation π ^ e

def RamificationWeightExistence : Prop := ForAllTowerExtensions fun k E K _ _ _ _ _ _ p _ => ∀ (m q : ℕ) (τ : Fin p → E) (π : (Fin m → Fin p) → E)
  (y : Fin q → E) (ℬ : Set (ValuationSubring K)), IsTranscendenceBasis k τ → adjoin k (range y) = ⊤ → range τ ⊆ range y →
  range π ⊆ range y → ℬ.Finite → (∀ O ∈ ℬ, (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), IsValuationAdaptedBasis k O u i) ∧
    ¬ ∀ i, algebraMap E K (y i) ∈ O) → (∀ O : ValuationSubring K, SmoothHypersurfaces2.Over k O →
      hasIntegralLogTensorExpansion k O {z | O ∈ ℬ → O.valuation z = 1} (algebraMap E K ∘ τ) (algebraMap E K ∘ π)) →
  ∃ μ, IsAdmissibleRamification k y μ ∧ AdmissibleSubspaceSequence k τ μ (fun O => (ht τ O)⁻¹) π ∧
    ∀ O ∈ ℬ, ∃ e, HasRamificationIndex2 (E := E) O e ∧ 0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e

def ChartEnergyDeterminantBound : Prop := ForAllTowerExtensions fun k E K _ _ _ _ _ _ p _ => ∀ (q : ℕ) (τ : Fin p → E) D (y : Fin q → E)
  (A : Subalgebra k K) [IsFractionRing A K], TranscendenceBasisWithDualDerivations (k := k) τ D → A.FG → ∃ ℬ : Set (ValuationSubring K), ℬ.Finite ∧
    (∀ O ∈ ℬ, (A : Set K) ⊆ O ∧ (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), IsValuationAdaptedBasis k O u i) ∧ ¬ ∀ i, algebraMap E K (y i) ∈ O) ∧
    ∀ μ M g (δ : Fin p → Derivation k K K), IsAdmissibleRamification k y μ → (∀ O ∈ ℬ, ∃ e, HasRamificationIndex2 (E := E) O e ∧
      0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e) → AdaptedHeightBound D μ M (fun _ => 1) g →
      (∀ i, ∀ a ∈ A, δ i a ∈ A) → IsIntegral A (algebraMap E K g * map_log_jacobian_det δ (algebraMap E K ∘ τ) ^ M)

def AlgebraicityFromLocalExpansions : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), FinitelyGeneratedExtension k K → AlgebraicIndependent k τ →
  (∀ O : ValuationSubring K, SmoothHypersurfaces2.Over k O → hasIntegralLogTensorExpansion k O univ τ π) → ∀ I, IsAlgebraic (adjoin k (range τ)) (π I)

def UniformIntegralityBound : Prop := ∀ (K : Type) [Field K] [Algebra Qbar K] (p m c : ℕ) (A : Fin c → Subalgebra Qbar K)
  [∀ ν, IsFractionRing (A ν) K] (τ : Fin p → K) (π : (Fin m → Fin p) → K), FinitelyGeneratedExtension Qbar K → (∀ ν, (A ν).FG) →
  AlgebraicIndependent Qbar τ → π ≠ 0 → (∀ O : ValuationSubring K, SmoothHypersurfaces2.Over Qbar O →
    hasIntegralLogTensorExpansion Qbar O {z | (∃ ν, (A ν : Set K) ⊆ O) → O.valuation z = 1} τ π) → ∃ (M : ℕ) (f : K), 0 < M ∧ f ≠ 0 ∧
    (∀ O : ValuationSubring K, SmoothHypersurfaces2.Over Qbar O → ∃ (h : Fin p → K) (N : Matrix (Fin p) (Fin p) K), (∀ b, h b ≠ 0 ∧
      ∀ D : Derivation Qbar K K, ∑ a, N b a * D (τ a) = D (h b) / h b) ∧
        ∀ i, O.valuation (f * SmoothHypersurfaces2.one2 τ i) ≤ O.valuation N.det ^ M) ∧
    ∀ ν (δ : Fin p → Derivation Qbar K K), (∀ i, ∀ a ∈ A ν, δ i a ∈ A ν) →
      ∀ i, IsIntegral (A ν) (f * SmoothHypersurfaces2.one2 τ i * map_log_jacobian_det δ τ ^ M)

def RationalFrameIntegrality : Prop := ∀ (K : Type) [Field K] [CharZero K] (p m : ℕ) (𝒯 : Set (Set K)) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), FinitelyGeneratedExtension ℚ K → 𝒯.Finite → (∀ T ∈ 𝒯, T.Finite ∧ adjoin ℚ T = ⊤) → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, SmoothHypersurfaces2.Over ℚ O → hasIntegralLogTensorExpansion ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π) →
    ∃ (M : ℕ) (f : K), f ≠ 0 ∧ ∀ O : ValuationSubring K, SmoothHypersurfaces2.Over ℚ O →
      ∃ ρ, SmoothHypersurfaces2.Frame ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * SmoothHypersurfaces2.one2 τ i * ρ ^ M ∈ O

end ProjectiveVarieties2.K
