/- Reading edition
Lists the axiomatic inputs about Hecke operators, Galois compatibility, étale charts and
their algebras, and combines them to derive the final statement for a scheme family.
-/

import P.PureShimura.M.ModularFieldChartData
import P.PureShimura.G.GradedFamilyFrobeniusStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.extendLie
open Matrix MvPolynomial NumberField PureShimura2.normProduct CompatibleTransport
open matrixSubring2 (EquivariantBasisChanges)
open Subring (inclusion)

def heckeOperatorAxioms : Prop := ∀ D : Datum2, (∀ M, ∀ γ ∈ D.level2 M, IsBoundedIsogeny D D 1 (queryKey γ.1) ∧ sameValueAt M γ.1 1 ∧ (∀ y, translateWitt (D := D) (D' := D) (queryKey γ.1) y = act2 γ y) ∧
    ∀ M', sameValueAt M' γ.1 1 → γ ∈ D.level2 M') ∧ (∀ d α, IsBoundedIsogeny D D d α → IsUnit α ∧ IsBoundedIsogeny D D d α⁻¹ ∧ (∀ d' β, IsBoundedIsogeny D D d' β → IsBoundedIsogeny D D (d * d') (α * β)) ∧
    ∀ M, ∀ γ ∈ D.level2 (M * d ^ 2), ∃ γ' ∈ D.level2 M, α * queryKey γ.1 = queryKey γ'.1 * α) ∧
  (∀ d M, IsPositiveMultipleOfThree M → ∃ A : Finset (SquareMatrix D.n ℚ), ∀ α, IsBoundedIsogeny D D d α → ∃ β ∈ A, ∃ γ ∈ D.level2 M, α = queryKey γ.1 * β) ∧
  ∀ d α, IsBoundedIsogeny D D d α → (∀ x, ∀ y ∈ D.X, LinearGroup.IsKilledByAd D y ((α - 1) *ᵥ x)) → (∀ a, (∀ y ∈ D.X, LinearGroup.IsKilledByAd D y a) → α *ᵥ a = a) → α = 1
def transferAcrossDomain : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) σ d α y y' u, IsBoundedIsogeny D D d α → C.GaloisCompatibleData σ y y' u →
  (∀ y'' u'', C.GaloisCompatibleData σ (translateWitt α y) y'' u'' → ∃ β, IsBoundedIsogeny D D d β ∧ IsRationallyIntertwined u u'' α β ∧ y'' = translateWitt β y') ∧
  (∀ y'' y₁ u'' β, C.GaloisCompatibleData σ y₁ y'' u'' → IsRationallyIntertwined u u'' α β → (∀ β', IsRationallyIntertwined u u'' α β' → β' = β) ∧
    (∀ a, (∀ x ∈ D.X, LinearGroup.IsKilledByAd D x a) → β *ᵥ a = α *ᵥ a) ∧ (∀ p j M : ℕ, d = p ^ j → M.Coprime p → 0 < M → sameValueAt M (u M) 1 → sameValueAt M (u'' M) 1 →
      Eqv p M β α) ∧ ∀ A B, queryKey A = (d : ℚ) • α → queryKey B = (d : ℚ) • β → ∀ M, 0 < M → sameValueAt M (u'' M * A) (B * u M)) ∧
  ∀ β A B w M, IsBoundedIsogeny D D d β → queryKey A = (d : ℚ) • α → queryKey B = (d : ℚ) • β → IsPositiveMultipleOfThree M → sameValueAt 3 w 1 → sameValueAt (M * d ^ 2) (w * A) (B * u (M * d ^ 2)) →
    ∃ u'', C.GaloisCompatibleData σ (translateWitt α y) (translateWitt β y') u'' ∧ IsRationallyIntertwined u u'' α β ∧ sameValueAt M (u'' M) w
def renamingAwayTransfer : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (p : ℕ) [Fact p.Prime] (v : Place2 p) σ d α β y y' x x' u u', fiberTranslationCentralizer p v.V → IsBoundedIsogeny D D d α →
  C.GaloisCompatibleData σ y y' u → C.GaloisCompatibleData σ x x' u' → IsRationallyIntertwined u u' α β → PreservesIntegralityOnKernel v D α → PreservesIntegralityOnKernel v D β

def ForAllBoundedTuples (Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} (_ : CompatibleTransport D C s K) {l : ℕ}, Transfer4.WeightedLieData s.N l → ℕ → Prop) : Prop :=
  ∀ D C s K W l H N, FieldOfDefinition W H N → @Q D C s K W l H N
def ForAllThetaCoordinateModels (Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} (_ : CompatibleTransport D C s K) {l : ℕ} (_ : Transfer4.WeightedLieData s.N l) (_ : ℕ) {p : ℕ} [Fact p.Prime],
    Place2 p → Prop) : Prop := ForAllBoundedTuples fun W _ H N => ∀ (p : ℕ) [Fact p.Prime] (v : Place2 p), W.GoodPrimeData N v → Q W H N v
def MixedArithmeticStatement : Prop := ForAllBoundedTuples fun {D _ _ K} W _ _ _ => ∀ j, (∀ O M (S : Subring W.F) (ε : S →+* ℂ), W.S j ≤ S → W.PolynomialAction O M (W.i j) S → ∃ (σ : ℂ ≃+* ℂ) (y : _),
    W.CoordinateFamily y (σ.symm.toRingHom.comp ε)) ∧ (∀ ε : W.S j →+* ℂ, ((∃ y, W.CoordinateFamily y ε) ↔ ∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → ε b = (a : K)) ∧
      ∀ y y', W.CoordinateFamily y ε → (W.CoordinateFamily y' ε ↔ ∃ γ ∈ D.level2 3, y' = act2 γ y)) ∧ ∀ V M (S : Subring W.F) (ε : S →+* ℂ), W.AdmissibleSubring V M j S →
    ((∀ (b : S) (c : AlgNumbers), b.1 = algebraMap _ _ c → ε b = c) → ∃ y, W.CoordinateFamily y ε) ∧ ∀ y y', W.CoordinateFamily y ε → (W.CoordinateFamily y' ε ↔ ∃ γ ∈ D.level2 M, y' = act2 γ y)
def GramDeterminantAndGenerationBounds : Prop := ForAllBoundedTuples fun {D _ _ _} W _ _ _ => ∀ j j', (∀ b, ∀ a ∈ W.normalization4 (W.S j ⊔ constantLift W.F ⊤), W.d j b a ∈ W.normalization4 (W.S j ⊔ constantLift W.F ⊤)) ∧
  (∀ γ ∈ D.level2 3, ∀ a b, (W.c j j' (queryKey γ.1))⁻¹ a b ∈ W.S j ⊔ W.S j' ∧ W.c j j' (queryKey γ.1) a b ∈ W.S j ⊔ W.S j') ∧
  ∀ d α, IsBoundedIsogeny D D d α → W.ZetaRatioIntegral ⊤ d ∧ ∀ O, W.ZetaRatioIntegral O d → let Q := W.logT (3 * d ^ 2) ⊓ W.normalization4 (W.S j ⊔ W.pS α (W.S j') ⊔ constantLift W.F O)
    (∀ a b, (W.c j j' α)⁻¹ a b ∈ Q ∧ W.c j j' α a b ∈ Q) ∧ W.h (W.i j) j' α ≠ 0 ∧ (W.h (W.i j) j' α)⁻¹ ∈ Q ∧ W.pS α (W.S j') ≤ Q ∧
      ∀ a ∈ Q, ∃ n, W.h (W.i j) j' α ^ (n + 1) * a ∈ W.S j ⊔ W.B O (3 * d ^ 2) (W.i j)
def galoisConjugationCompatibility : Prop := ForAllBoundedTuples fun {D C s K} W _ _ _ => ∀ j j' σ d α β y y' u u', Invariant2 K σ → IsBoundedIsogeny D D d α → C.GaloisCompatibleData σ y y' u →
  C.GaloisCompatibleData σ (translateWitt α y) (translateWitt β y') u' → IsRationallyIntertwined u u' α β → IsBoundedIsogeny D D d β ∧ (∀ a b z, W.consistentBlockSum y (W.c j j' α a b) z → W.consistentBlockSum y' (W.c j j' β a b) (σ z)) ∧
    (∀ i l z, W.consistentBlockSum y (W.ζ α l / W.ζ 1 i) z → W.consistentBlockSum y' (W.ζ β l / W.ζ 1 i) (σ z)) ∧ ∀ (g g' k : SquareMatrix s.N ℂ), W.S j ≤ W.L y →
      W.S j' ≤ W.L (translateWitt α y) → g' * W.E j' (translateWitt α y) * ratMatrixToComplex α = k * (g * W.E j y) →
        g'.map σ * W.E j' (translateWitt β y') * ratMatrixToComplex β = k.map σ * (g.map σ * W.E j y')
def projectiveValuationBound : Prop := ForAllThetaCoordinateModels fun {D C _ K} W _ _ _ _ _ v => ∀ j d α (Q : Subring W.F) (G : Fin (C.r 3) → Q) w, IsBoundedIsogeny D D d α → W.S j ≤ Q →
  (∀ l, (G l).1 = w * W.ζ α l) → ∀ (k : Type) [Field k] (O : ValuationSubring k) (z : Q →+* k), (∀ a : Q, a.1 ∈ W.S j → z a ∈ O) →
    (∀ (a : Q) (b : 𝓞 K), a.1 = W.κ b → v.V.valuation (b : K) = 1 → O.valuation (z a) = 1) → (∃ l, z (G l) ≠ 0) →
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, z (G l) ≠ 0 ∧ ∀ l', z (G l') / z (G l) ∈ O
def uniformGeneralTypeBound : Prop := ForAllThetaCoordinateModels fun W _ _ _ p _ v => ∀ M j (E : Finset W.F), IsPositiveMultipleOfThree M → M.Coprime p → (∀ a ∈ E, a ∈ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧
  ∀ σ, IsProductDecomp v.V σ → W.HasBoundedDuplicationModel σ M 1 a a) → ∃ S, W.AdmissibleSubring v.V M j S ∧ S ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) ∧ ∀ a ∈ E, a ∈ S
def smallCols {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} (W : CompatibleTransport D C s K) (j j' : Fin W.n) (α : SquareMatrix D.n ℚ) (S : Subring W.F) : Prop :=
  W.pS α (W.S j') ≤ S ∧ ∀ a b, (W.c j j' α)⁻¹ a b ∈ S ∧ W.c j j' α a b ∈ S
def lowRankChartStability : Prop := ForAllThetaCoordinateModels fun {D C _ _} W _ _ _ p _ v => ∀ j, W.AdmissibleSubring v.V 3 j (W.S j) ∧ (∀ M S, W.AdmissibleSubring v.V M j S →
    (∀ j', W.AdmissibleSubring v.V M j (S ⊔ W.S j')) ∧ (∀ γ ∈ D.level2 3, W.AdmissibleSubring v.V M j (W.pS (queryKey γ.1) S)) ∧
    ∀ σ y y' u Ψ, IsProductDecomp v.V σ → C.GaloisCompatibleData σ y y' u → W.GroupAction2 σ u Ψ → W.AdmissibleSubring v.V M j (S.map Ψ.toRingHom)) ∧
  ∀ j' d α M, IsBoundedIsogeny D D d α → M.Coprime p → (3 * d ^ 2 ∣ M → ∃ S, W.AdmissibleSubring v.V M j S ∧ smallCols W j j' α S ∧
      S ≤ W.normalization4 (W.S j ⊔ W.pS α (W.S j') ⊔ constantLift W.F v.V.toSubring)) ∧ ∀ S (h : smallCols W j j' α S), W.AdmissibleSubring v.V M j S → (inclusion h.1).Etale ∧
    ∀ M' S', M' * d ^ 2 ∣ M → W.AdmissibleSubring v.V M' j' S' → W.AdmissibleSubring v.V M j (S ⊔ W.pS α S')

def forAllPeriodPoints (Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} (W : CompatibleTransport D C s K) {p : ℕ} [Fact p.Prime] (v : Place2 p) {M : ℕ} {R : Type}
    [CommRing R], W.GaussianFiltrationData v M R → Prop) : Prop := ForAllThetaCoordinateModels fun W _ _ _ _ _ v => ∀ M (R : Type) [CommRing R] (δ : W.GaussianFiltrationData v M R), Q W v δ
def chartDataProperties : Prop := forAllPeriodPoints fun {_ C _ _} W p _ v M R _ δ => (∃ δ' : W.GaussianFiltrationData v 3 R, δ.Condition δ' (.id R) ∧ δ'.S = W.S δ.j ∧
    ∀ x y, δ'.FieldInequalityAt x y ↔ W.CoordinateFamily y ((flattenMatrix v x).comp δ.φ)) ∧ (∀ x, (M = 3 → ∃ y, δ.FieldInequalityAt x y) ∧ ∀ y, W.CoordinateFamily y ((flattenMatrix v x).comp δ.φ) →
      LocalAlgebraicChart v C (W.i δ.j) y ∧ ∃ δ' : W.GaussianFiltrationData v M R, δ.Condition δ' (.id R) ∧ δ'.FieldInequalityAt x y) ∧
  (∀ σ y₀ liftedPoint4 u₀, IsProductDecomp v.V σ → C.GaloisCompatibleData σ y₀ liftedPoint4 u₀ → ∃ δ' : W.GaussianFiltrationData v M R, δ.Condition δ' (.id R) ∧ ∀ (x x' : R →+* v.V) y y' u, δ.FieldInequalityAt x y →
    (∀ r, (x' r : ℂ) = σ (x r)) → C.GaloisCompatibleData σ y y' u → sameValueAt M (u M) (u₀ M) → δ'.FieldInequalityAt x' y') ∧
  ∀ (Q : Type) [CommRing Q] (η : R →+* Q), EtaleCoordsWithDomainQuotient p (η.comp δ.φ ∘ (W.P δ.j).t) → ∀ r, ¬ (p : Q) ∣ r → ∃ (x : Q →+* v.V) (y : _), δ.FieldInequalityAt (x.comp η) y ∧ IsUnit (x r)
def RelativeScaledBasisBound : Prop := forAllPeriodPoints fun {D _ _ _} W p _ v M R _ δ => ∀ M' (R' : Type) [CommRing R'] (δ' : W.GaussianFiltrationData v M' R'),
  (∀ (A : Type) [CommRing A] (I : Ideal A) (ξ : R →+* A) (baseHom2 : R' →+* A), I.IsPrime → (p : A) ∈ I → (∀ a ∈ I, IsUnit (1 + a)) →
    IsHausdorff (Ideal.span {(p : A)}) A → (∀ l l' (a b : W.S δ.j) (a' b' : W.S δ'.j), a.1 = W.f (W.i δ.j) l → b.1 = W.f (W.i δ.j) l' → a'.1 = W.f (W.i δ'.j) l →
      b'.1 = W.f (W.i δ'.j) l' → ξ (δ.φ a) * baseHom2 (δ'.φ b') = ξ (δ.φ b) * baseHom2 (δ'.φ a')) →
    ∃ (Q : Type) (_ : CommRing Q) (δ₁ : W.GaussianFiltrationData v M Q) (η : R →+* Q) (η' : R' →+* Q) (ζ : Q →+* A), δ₁.IsTransition δ 1 η ∧ δ₁.j = δ.j ∧
      δ₁.S = δ.S ⊔ W.S δ'.j ∧ (∀ (a : W.S δ'.j) (b : δ₁.S), a.1 = b.1 → η' (δ'.φ a) = δ₁.lam b) ∧ ζ.comp η = ξ ∧ ζ.comp η' = baseHom2) ∧
  ∀ d α (η' : R' →+* R) (x : R →+* v.V) y, IsBoundedIsogeny D D d α → M' * d ^ 2 ∣ M → smallCols W δ.j δ'.j α δ.S → (∀ (a : W.S δ'.j) (b : δ.S), W.π α a.1 = b.1 → η' (δ'.φ a) = δ.lam b) →
    δ.FieldInequalityAt x y → δ'.FieldInequalityAt (x.comp η') (translateWitt α y) → ∃ δ₁ : W.GaussianFiltrationData v M R, δ₁.IsTransition δ' α η' ∧ δ₁.FieldInequalityAt x y ∧
      ∀ M₀ (R₀ : Type) [CommRing R₀] (δ₀ : W.GaussianFiltrationData v M₀ R₀) β η, δ.IsTransition δ₀ β η → δ₁.IsTransition δ₀ β η
def exists_canonical_frobenius_evaluation : Prop := ForAllThetaCoordinateModels fun {_ C _ K} W _ _ N p _ v => (∀ y, inSomeLocalChart v C y → ∃ j, ∃ ε : W.S j →+* v.V, W.CoordinateFamily y (flattenMatrix v ε)) ∧
  (∀ M j S (h : W.AdmissibleSubring v.V M j S) (ε : S →+* v.V) y (R : Type) [CommRing R] (φ : W.S j →+* R) g (x : R →+* v.V), M.Coprime p → W.CoordinateFamily y (flattenMatrix v ε) →
    φ.Etale → EquivariantBasisChanges (W.P j) W.𝒬 φ g → x.comp φ = ε.comp (inclusion h.le) → ∃ (Q : Type) (_ : CommRing Q) (δ : W.GaussianFiltrationData v M Q) (η : R →+* Q)
      (x' : Q →+* v.V) (e : j = δ.j), δ.S = S ∧ δ.g = g.map η ∧ (∀ a, η (φ a) = δ.φ ⟨a.1, e ▸ a.2⟩) ∧ x'.comp η = x ∧ δ.FieldInequalityAt x' y ∧
        ∀ q, ∃ a ∈ η.range ⊔ δ.lam.range, (p : Q) ∣ q - a) ∧
  ∀ 𝒢, W.isFiniteChartCover N 𝒢 → ∀ M, IsPositiveMultipleOfThree M → M.Coprime p → ∃ (n : ℕ) (R : Fin n → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.GaussianFiltrationData v M (R a)),
    (∀ y, inSomeLocalChart v C y → ∃ a x, (δ a).FieldInequalityAt x y) ∧ ∀ j (k : Type) [Field k] [IsAlgClosed k] (ξ : W.S j →+* k),
      (∀ (b : W.S j) (a : 𝓞 K), b.1 = W.κ a → v.V.valuation (a : K) < 1 → ξ b = 0) →
        ∃ a, ∃ (e : j = (δ a).j) (x : R a →+* k), ∀ b, ξ b = x ((δ a).φ ⟨b.1, e ▸ b.2⟩)
def chartAlgebraExistence : Prop := forAllPeriodPoints fun {_ C s _} _ p _ v M R _ δ => ∀ (R' : Type) [CommRing R'] (ι : R →+* R'), tailComplementSum p ι →
  ∃ (a : GaussianRayAgreement v C s M) (e : R' ≃+* a.R), Has2 a δ (e.toRingHom.comp ι)
def forAllGenerators (Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} (W : CompatibleTransport D C s K) {p : ℕ} [Fact p.Prime] (v : Place2 p) {M : ℕ} {R : Type}
    [CommRing R] (_ : W.GaussianFiltrationData v M R) (a : GaussianRayAgreement v C s M), (R →+* a.R) → Prop) : Prop :=
  forAllPeriodPoints fun W _ _ v _ _ _ δ => ∀ a ι, Has2 a δ ι → Q W v δ a ι
def chartMorphismUniqueness : Prop := forAllGenerators fun W _ _ v _ R _ δ a ι => ∀ M' (R' : Type) [CommRing R'] (δ' : W.GaussianFiltrationData v M' R') (b : GaussianRayAgreement v _ _ M') ι' (baseHom3 : R' →+* R), Has2 b δ' ι' →
  (∃! η : b.R →+* a.R, η.comp ι' = ι.comp baseHom3) ∧ ∀ η : b.R →+* a.R, η.comp ι' = ι.comp baseHom3 → (∀ α, δ.IsTransition δ' α baseHom3 → ∃ c, Over a b η c α) ∧
    (δ.Condition δ' baseHom3 → (∀ x y, δ.FieldInequalityAt x y → δ'.FieldInequalityAt (x.comp baseHom3) y) → RestrictsAlong a b η)
def ChartAdmissibilityStatement : Prop := forAllGenerators fun W p _ v _ _ _ δ a ι => (∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.On2 x y E ∧ IsUnit (x r)) ∧
  (∀ r, (∀ x y E, a.On2 x y E → x r = 0) → r = 0) ∧ (∀ f₀ : _ → W.S δ.j, (∀ l, (f₀ l).1 = W.f (W.i δ.j) l) →
    ThetaRatioCoordinates a (W.i δ.j) (fun l => ι (δ.φ (f₀ l))) ∧ ∀ i f, ThetaRatioCoordinates a i f → ∀ l, f l * ι (δ.φ (f₀ i)) = ι (δ.φ (f₀ l))) ∧
  ∃ κ : ↥(W.S δ.j ⊔ constantLift W.F (decompositionFixedSubring v)) →+* Localization.Away (p : a.R), κ.comp (inclusion le_sup_left) = (algebraMap _ _).comp (ι.comp δ.φ) ∧
    ∀ x y E (z : Localization.Away (p : a.R) →+* ℂ), a.On2 x y E → z.comp (algebraMap _ _) = flattenMatrix v x → W.CoordinateFamily y (z.comp κ)
def stabilizerEtaleCover : Prop := ForAllThetaCoordinateModels fun {D C _ _} W _ _ _ _ _ v => ∀ j e 𝓗, Stab v C e 𝓗 → ∃ (Q : Subring (𝓗 → W.F))
  (μ : ↥(W.S j ⊔ constantLift W.F (decompositionFixedSubring v)) →+* Q) (G : Fin (C.r 3) → Q), (∀ a β, (μ a).1 β = a) ∧ μ.Etale ∧ μ.Finite ∧
    (∀ l β, (G l).1 β = W.ζ β l / W.ζ 1 (W.i j)) ∧ Ideal.span (Set.range G) = ⊤ ∧
    (∀ j', ∃ (n : ℕ) (c c' : SquareMatrix _ Q), ∀ β a b, (c a b).1 β = W.h (W.i j) j' β ^ n * W.c j j' β a b ∧
      (c' a b).1 β = W.h (W.i j) j' β ^ n * (W.c j j' β)⁻¹ a b) ∧
    (∀ I : Ideal Q, I.IsPrime → ∃ β, ∀ q : Q, q.1 β = 0 → q ∈ I) ∧ ∀ y ∈ D.X, W.S j ≤ W.L y → (∀ (q : Q) β, q.1 β ∈ W.L y) ∧
      ∀ z : Q →+* ℂ, W.CoordinateFamily y (z.comp μ) → ∃ β : 𝓗, ∀ β' : 𝓗, (∀ q : Q, W.consistentBlockSum y (q.1 β') (z q)) ↔ ∃ γ ∈ D.level2 3, β'.1 = queryKey γ.1 * β

def discLiftingCriterion : Prop := ForAllBoundedTuples fun {_ C s _} W _ _ N => W.isogenyIntegralAway N → ∃ 𝒢, W.isFiniteChartCover N 𝒢 ∧ FiniteIntegralCover C s 𝒢
abbrev ProjectionConclusion {A P : Prop} (_ : A → P) : Prop := P
def ForAllAdmissibleFamilies (Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {s : GradedPairingData} {K : TriBits} {N l p : ℕ} [Fact p.Prime] {v : Place2 p} (H : Transfer4.WeightedLieData s.N l)
    (𝒜 : ∀ M, Set (GaussianRayAgreement v C s M)) (𝒢 : Set (GlobalChartModel C s K N)), (BaseFamilyAxioms v C s H 𝒜 𝒢 0 0 0 ⊥ → BaseFamilyAxioms v C s H 𝒜 𝒢 0 0 0 ⊥) → Prop) : Prop :=
  ForAllThetaCoordinateModels fun W _ H N _ _ v => ∀ 𝒢, W.isFiniteChartCover N 𝒢 → Q H (W.chartAlgebraFamily v) 𝒢 id
def PointMorphisms : Prop := ForAllAdmissibleFamilies fun _ _ _ F => ProjectionConclusion (F · |>.all) ∧ ProjectionConclusion (F · |>.dom) ∧ ProjectionConclusion (F · |>.level2) ∧ ProjectionConclusion (F · |>.codeBit_zero_of_fixes_uniformizer) ∧ ProjectionConclusion (F · |>.inner_frame_apply_eq_matrix_sum) ∧ ProjectionConclusion (F · |>.sg) ∧
  ProjectionConclusion (F · |>.compat9)
def hTwoLeC : Prop := ForAllAdmissibleFamilies fun _ _ _ F => ProjectionConclusion (F · |>.loc) ∧ ProjectionConclusion (F · |>.hGlb) ∧ ProjectionConclusion (F · |>.hFrob3) ∧ ProjectionConclusion (F · |>.eta)
def FieldEmbeddingTransfer : Prop := ForAllAdmissibleFamilies fun _ _ _ F => ProjectionConclusion (F · |>.cover) ∧ ProjectionConclusion (F · |>.fin) ∧ ProjectionConclusion (F · |>.exists_lift_over) ∧ ProjectionConclusion (F · |>.up) ∧ ProjectionConclusion (F · |>.meet)
def DiagonalAbsoluteValueEstimates : Prop := ForAllAdmissibleFamilies fun _ _ _ F => ProjectionConclusion (F · |>.exists_finite_valuation_conditions) ∧ ProjectionConclusion (F · |>.exists_avoiding_lift_maximal) ∧ ProjectionConclusion (F · |>.arithmetic_action_preserves_curve)
def ValuativeCertificate : Prop := ForAllAdmissibleFamilies fun _ _ _ F => ProjectionConclusion (F · |>.fn)
def growthStatement : Prop := ForAllAdmissibleFamilies fun _ _ _ F => ProjectionConclusion (F · |>.tg)
def ConjugateSubvarietyExistence : Prop := ForAllThetaCoordinateModels fun {_ C _ _} W _ _ _ p _ v => ∀ r m c 𝔱, (∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ isAdaptedTripleBlock c 𝔱 U →
  commonUnitTranslate v C r m (3 * M) c U) → unitPreservingTranslation (W.chartAlgebraFamily v) r m c 𝔱
def ConjugateSubvarietyRigidity : Prop := ForAllThetaCoordinateModels fun W _ H N _ _ v => ∀ T o m e, W.shareChannel (T := T) o m e →
  ProjectionConclusion (StructuralData.existsLift (H := H) (𝒜 := W.chartAlgebraFamily v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def InertiaFiniteness : Prop := ForAllThetaCoordinateModels fun {_ C _ _} W _ H N _ _ v => ∀ T o m e r m₀ c, W.shareChannel (T := T) o m e → Function.Surjective e → ResidueProductClosure v C r m₀ c ⊤ →
  (∀ y I τ, ModPFrobenius.IsGoodPoint4 m v.V y I τ → ∀ i, ModPFrobenius.rescaleRange v.V (τ (m.z i))) →
  ProjectionConclusion (StructuralData.commutant_bound_of_pow_sub (H := H) (𝒜 := W.chartAlgebraFamily v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e)) ∧
  ProjectionConclusion (StructuralData.exp (H := H) (𝒜 := W.chartAlgebraFamily v) (K := ⊥) (N := N) (𝒢 := ∅) (r := 0) (m₀ := 0) (c := 0) (𝔱 := ⊥) (o := o) (m := m) (e₀ := e))
def firstStageValue (S : Scheme2) : Prop := normalizationMatrix.ForAllModels2 S fun D 𝔱 _ o m x => ∀ ε, normalizationMatrix.IsScaledLinearChange (S.C D) o m ε → ∀ (N : ℕ) (K₁ : TriBits), 0 < N → FiniteDimensional ℚ K₁ →
  ∃ (s : GradedPairingData) (l : ℕ) (H : Transfer4.WeightedLieData s.N l) (μ : Fin l → ℤ) (N₀ : ℕ) (K : TriBits) (W : CompatibleTransport D (S.C D) s K), normalizationMatrix.IsWeightLabelMatch s H μ ∧ N ∣ N₀ ∧ K₁ ≤ K ∧
    W.FieldOfDefinition H N₀ ∧ W.isogenyIntegralAway N₀ ∧ W.shareChannel o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : Place2 p) r m₀ δ,
      normalizationMatrix.GoodReductionPrimeData (S.C D) 𝔱 o m x v K r m₀ δ → W.GoodPrimeData N₀ v

theorem weightedColumnBlocks (S : Scheme2) (thetaPowerProducts : firstStageValue S) (shiftedCoordEval : discLiftingCriterion) (c1 : PointMorphisms) (c2 : hTwoLeC) (finiteness_branch_of_auxiliary_results : FieldEmbeddingTransfer) (slotLabels : DiagonalAbsoluteValueEstimates) (widthFactor : ValuativeCertificate) (hPowerLower2 : growthStatement) (hLowerBound6 : ConjugateSubvarietyExistence) (hC8Le : ConjugateSubvarietyRigidity)
    (inertia_of_inputs : InertiaFiniteness) (inj : ModPFrobenius.GoodPointStatement) : normalizationMatrix.GradedFamilyAuxiliaryData S := fun D 𝔱 T o m x b hm hx ε li N K₁ n0 fd => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, h1, h2, A, g, hg, h⟩ := thetaPowerProducts D 𝔱 T o m x b hm hx ε li N K₁ n0 fd
  obtain ⟨𝒢, ok, G⟩ := shiftedCoordEval _ _ _ _ W _ H _ A g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ hDelta => ⟨W.chartAlgebraFamily v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ hDelta
  obtain ⟨a1, a2, a3, hProp, hCond, hSpec, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨hScaledSizeBound, hTagCapacity, hFirstIndexCard, hConstructionCost⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, hRoutingBound, hRoutingCost⟩ := finiteness_branch_of_auxiliary_results _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, hOverflowBound⟩ := slotLabels _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := inertia_of_inputs _ _ _ _ W _ H _ A p v h T o m _ _ _ _ hg ε.symm.surjective hDelta.exists_iterated_contraction.dense.1 fun y I τ c i =>
    ((inj T m _ p hDelta.bigraded_power_criterion.hRelation3 y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { commutant_bound_of_pow_sub := f1, exp := f2, all := a1, dom := a2, level2 := a3, codeBit_zero_of_fixes_uniformizer := hProp, inner_frame_apply_eq_matrix_sum := hCond, sg := hSpec, compat9 := a7, loc := hScaledSizeBound, hGlb := hTagCapacity, hFrob3 := hFirstIndexCard, eta := hConstructionCost
          cover := d1, fin := d2, exists_lift_over := d3, up := hRoutingBound, meet := hRoutingCost, exists_finite_valuation_conditions := e1, exists_avoiding_lift_maximal := e2, arithmetic_action_preserves_curve := hOverflowBound
          fn := widthFactor _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := hPowerLower2 _ _ _ _ W _ H _ A p v h 𝒢 ok
          contraction2 := hLowerBound6 _ _ _ _ W _ H _ A p v h _ _ _ _ hDelta.exists_iterated_contraction.level2, existsLift := hC8Le _ _ _ _ W _ H _ A p v h T o m _ hg }

end PureShimura2.extendLie
