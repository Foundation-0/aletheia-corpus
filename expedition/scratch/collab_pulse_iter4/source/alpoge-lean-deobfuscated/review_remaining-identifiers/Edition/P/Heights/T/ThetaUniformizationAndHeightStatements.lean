/- Reading edition
Defines hypotheses relating lattices, theta coordinates and algebraic points, including
canonical height comparisons, Galois actions and bounded generation of period
endomorphisms.
-/

import P.Heights.C.CanonicalHeightModelsAndEffectiveBounds
import P.AdditionalResults.P.ProjectiveTorusTorsionDensity
import P.AdditionalResults.C.CompatibleThetaModelsForLinearFamilies
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2
open AbelianVarietyArithmetic ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module
open scoped ComplexOrder
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G]
structure Scheme2 (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
    (y : G → I → Q) : Prop where
  ex : ∃ ϑ, AuxIndex2 Λ H ϑ ∧ (∀ z, ϑ z ≠ 0) ∧ ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
structure Base (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) : Prop where
  localShiftPoint : IsFullLattice2 Λ
  consequence_of_common_and_shared : ∃ (n : ℕ) (Λ' : _) (f : _ → Fin n → ℂ), Λ ≤ Λ' ∧ IsProjectiveTorusParametrization (RingHom.id ℂ) Λ' f
  jet_block_map_eq_top : ∀ a, ∃ z, (z, a) ∈ u
  ker : (∀ z, (z, 0) ∈ u ↔ z ∈ Λ) ∧ ∀ a, (0, a) ∈ u → a = 0
  tor : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, (z, a) ∈ u
def weightedSimplex {I' : Type} (y : G → I → Q) (y' : G → I' → Q) : Prop := ∀ η ≠ 0, ∀ η' ≠ 0,
  (∀ P : MvPolynomial (I ⊕ I') Q, (∀ a (n : ℕ) (c c' : Q), n ≠ 0 → n • a = 0 → P.eval (Sum.elim (c • y a) (c' • y' a)) = 0) →
    P.eval (Sum.elim η η') = 0) ↔ ∃ a, NonzeroScalarProportional η (y a) ∧ NonzeroScalarProportional η' (y' a)
end
def ForAllLatticeBases (P : ∀ {g : ℕ} {G : Type} [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) → AddSubgroup ((Fin g → ℂ) × G) → Prop) :
    Prop := ∀ (g : ℕ) (G : Type) [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)), Base Λ u → P e Λ u

def PeriodReductionNumericalBounds : Prop := ∀ g, 0 < g → 9 * (1 + slotDegree 1 g) * (slotDegree 5 (ack 5 g) + ack 7 (8 * g)) ≤ ack 8 g ∧ 9 * ack 6 (g + 9) ^ 2 ≤ ack 7 g ∧
  ∀ d, 17 * ack 8 (ack 5 g + slotDegree 1 g * d) ≤ ack 11 (g + d)
def HolomorphicCoordinateHeightComparison : Prop := ∀ (E I I' J : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype I] [Fintype I']
  [Fintype J] (e : Q →+* ℂ) (α : E → I → ℂ) (β : E → I' → ℂ) (f : E → J → ℂ) (C : Set E), Differentiable ℂ α → Differentiable ℂ β →
  (∀ z, α z ≠ 0 ∧ β z ≠ 0) → Cone Set.univ f → IsCompact C →
  (∀ z, ∃ w ∈ C, ∃ c c' : ℂ, α z = c • α w ∧ β z = c • β w ∧ f z = c' • f w) →
    ∃ B : ℝ, ∀ z a b (s t : ℂ), α z = s • (e ∘ a) → β z = t • (e ∘ b) → |ht a - ht b| ≤ B
def ThetaCanonicalHeightApproximation : Prop := ForAllLatticeBases fun {_ G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q), Scheme2 e Λ u H y →
  HasCanonicalHeight (ht ∘ y) ∧ ∃ C, ∀ a, |ht (y a) + ht (y (-a)) - 2 * canonicalHeight3 (ht ∘ y) a| ≤ C
def CanonicalHeightComparisonOfForms : Prop := ForAllLatticeBases fun {_ G} _ e Λ u => ∀ (I₁ I₂ I : Type) [Fintype I₁] [Fintype I₂] [Fintype I] H₁ H₂ H (y₁ : G → I₁ → Q)
  (y₂ : G → I₂ → Q) (y : G → I → Q) (j k : ℕ), Scheme2 e Λ u H₁ y₁ → Scheme2 e Λ u H₂ y₂ → Scheme2 e Λ u H y → j • H₁ + H₂ = k • H →
    ∀ a, j * canonicalHeight3 (ht ∘ y₁) a ≤ k * canonicalHeight3 (ht ∘ y) a
def PairedCoordinatesCutOutByTorsion : Prop := ForAllLatticeBases fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' ϑ (y : G → I → Q) (y' : G → I' → Q),
  AuxIndex2 Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u) → Scheme2 e Λ u H' y' → weightedSimplex y y'
def ClosureAndGaloisTransferFromTorsion : Prop := ∀ (G I I' : Type) [AddCommGroup G] [Fintype I] [Fintype I'] (y : G → I → Q) (z : G → I' → Q) (s : Q ≃+* Q)
  (ρ : G ≃+ G), (∀ a, y a ≠ 0 ∧ z a ≠ 0) → (∀ a b, NonzeroScalarProportional (y a) (y b) → a = b) → weightedSimplex y z → (∀ a, NonzeroScalarProportional (y (ρ a)) (s ∘ y a)) →
    (∀ S, valClosure y S ⊆ valClosure z S ∧ valClosure y S ⊆ valClosure (fun a => toTensor2 (z (ρ a)) (s ∘ z a)) S) ∧
      ((∀ a, IsOfFinAddOrder a → NonzeroScalarProportional (z (ρ a)) (s ∘ z a)) → ∀ a, NonzeroScalarProportional (z (ρ a)) (s ∘ z a))
structure PointsOverEmbedding {h : ℕ} {T : Type} [AddCommGroup T] (e : Q →+* ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (x : T → LayeredIndex (Fin h) 4 → Q)
    (τ : RatCharSpace (Fin h) →+ T) (ρ : T →+ V (Fin h) ⧸ standardLattice2 h) : Prop where
  inj : Function.Injective ρ
  tor : ∀ a, ρ (τ a) = withTensor a
  val : ∀ t (v : V (Fin h)), ρ t = v → ∃ c : ℂ, scaledTranslatedThetaChar 4 W v = c • (e ∘ x t)
  all : ∀ (v : V (Fin h)) (c : ℂ) η, scaledTranslatedThetaChar 4 W v = c • (e ∘ η) → ∃ t, ρ t = v
def ForAllThetaData (P : ∀ {h : ℕ}, (Q →+* ℂ) → Matrix (Fin h) (Fin h) ℂ → (ℚ → Q) → (RatCharSpace (Fin h) → Q) → Prop) : Prop :=
  ∀ h e (W : Matrix (Fin h) (Fin h) ℂ) c ε θ, ArithmeticThetaValues e W c ε θ → P e W ε θ
def ForAllThetaCoordinateModels (P : ∀ {h : ℕ} {T : Type} [AddCommGroup T], (T → LayeredIndex (Fin h) 4 → Q) → (RatCharSpace (Fin h) → LayeredIndex (Fin h) 4 → Q) →
    (RatCharSpace (Fin h) →+ T) → Prop) : Prop := ForAllThetaData fun e W ε θ => ∀ (T : Type) [AddCommGroup T] x τ ρ, PointsOverEmbedding (T := T) e W x τ ρ → P x (levelThetaCoord 4 ε θ) τ
def MainStatement2 : Prop := ForAllThetaData fun e W ε θ => (∃ L, ExactAdditionLaw (levelThetaCoord 4 ε θ) L) ∧ ∃ (T : Type) (_ : AddCommGroup T) (x τ ρ : _), PointsOverEmbedding (T := T) e W x τ ρ
def ThetaCoordinateModelProperties : Prop := ForAllThetaCoordinateModels fun x ξ τ => (∀ a b, NonzeroScalarProportional (x a) (x b) → a = b) ∧ (∀ a, NonzeroScalarProportional (ξ a) (x (τ a))) ∧ (∀ b, b ∈ valClosure x (Set.range τ)) ∧
  ∀ L, ExactAdditionLaw ξ L → ProjectiveAdditionLaw x L
def ThetaArithmeticCompatibleForms : Prop := ForAllThetaCoordinateModels fun x _ _ => PrimeVanishingIdeal x
def HasCompatibleLifts {h : ℕ} (k : GroundField) (ε : ℚ → Q) (θ : RatCharSpace (Fin h) → Q) (R : (Q ≃ₐ[k] Q) → ℕ → (RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin h)) → Prop) : Prop :=
  ∀ (s : Q ≃ₐ[k] Q) (N : ℕ), N ≠ 0 → ∃ U, ThetaArithmetic.IsCompatibleTorsionAction ε θ s (32 * N) U ∧ (∀ a, 32 • a ∈ intLattice _ → U a - a ∈ intLattice _) ∧ R s N U
def ThetaGaloisLawOnTorsion : Prop := ForAllThetaData fun {h} _ _ ε θ => ∀ k, (HasCompatibleLifts k ε θ fun _ _ _ => True) → ThetaCoordinateProperties k (16 ^ h) (levelThetaCoord 4 ε θ) ∧
  ∀ (s : Q ≃ₐ[k] Q) N U a, N ≠ 0 → ThetaArithmetic.IsCompatibleTorsionAction ε θ s (32 * N) U → (∀ a, 32 • a ∈ intLattice _ → U a - a ∈ intLattice _) → N • a ∈ intLattice _ →
    s ∘ levelThetaCoord 4 ε θ a = levelThetaCoord 4 ε θ (U a)
def IsIsogenyBounded {g h : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (C : ℕ) (y : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin h)) : Prop :=
  ∃ N : Matrix _ _ ℂ, (∀ a, remaining_condition W (withTensor (y a)) = N *ᵥ remaining_condition Ω (withTensor a)) ∧ ∀ a a' b b', remaining_condition Ω a' = Complex.I • remaining_condition Ω a →
    remaining_condition W b = N *ᵥ remaining_condition Ω a → remaining_condition W b' = N *ᵥ remaining_condition Ω a' → sym b' b ≤ C * sym a' a
def BoundedPeriodEndomorphismGeneration : Prop := ForAllThetaData fun {h} _ W ε θ => ∀ k : GroundField, FiniteDimensional ℚ k → (HasCompatibleLifts k ε θ fun _ _ _ => True) →
  ∀ y : RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin h), IsPeriodLinear W W y → (∀ l ∈ intLattice _, y l ∈ intLattice _) →
    y ∈ AddSubgroup.closure {y' | IsIsogenyBounded W W ((2 * finrank ℚ k) ^ ack 7 h) y' ∧ ∀ l ∈ intLattice _, y' l ∈ intLattice _}

def IntegralPolarizationPeriodReduction : Prop := ∀ g (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ), IsFullLattice2 Λ → H.PosDef →
  (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (hermitianForm H l l').im = n) → ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ), CellAssignment Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧
    (∀ a, N *ᵥ remaining_condition Ω a ∈ Λ → a ∈ standardLattice2 g) ∧ (∀ a ∈ standardLattice2 g, N *ᵥ remaining_condition Ω (n • a) ∈ Λ) ∧
    ∀ a b, sym a b = (hermitianForm H (N *ᵥ remaining_condition Ω a) (N *ᵥ remaining_condition Ω b)).im
def ArithmeticPeriodModelExists : Prop := ∀ (K : GroundField) [NumberField K] (A : AbelianVariety3 K) (e : Q →+* ℂ) (ε : ℚ → Q) g Ω (j : V (Fin g) →+ KernelTestBounds A e), (∀ t : ℚ, e (ε t) = ex t) → ExplicitRepresentation A Ω j →
  ∃ (M : ComplexSubfield) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), X.Ω = Ω ∧ TorsionUniformization A X π ∧ ∀ a, Hypotheses.CoordinateFamily.map A e rfl (π a) = j (withTensor a)
def LevelFourThetaPullback : Prop := ∀ g h (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin h) (Fin h) ℂ) (N : Matrix (Fin h) (Fin g) ℂ), CellAssignment W →
  (∀ l ∈ Λ, ∃ b ∈ standardLattice2 h, remaining_condition W b = N *ᵥ l) → ∃ H ϑ, AuxIndex2 Λ H ϑ ∧ (∀ z w b b', remaining_condition W b = N *ᵥ z → remaining_condition W b' = N *ᵥ w →
    (hermitianForm H z w).im = 16 * sym b b') ∧ ∀ z b, remaining_condition W b = N *ᵥ z → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • scaledTranslatedThetaChar 4 W b
def ThetaAlgebraicityFromTorsion : Prop := ForAllLatticeBases fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (ϑ : _ → I → ℂ) (thetaPrime4 : _ → I' → ℂ) (y : G → I → Q),
  AuxIndex2 Λ H ϑ → AuxIndex2 Λ H' thetaPrime4 → (∀ z, ϑ z ≠ 0 ∧ thetaPrime4 z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) →
  (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) → (∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ (c : ℂ) (η : _), thetaPrime4 z = c • (e ∘ η)) →
    ∀ z a, (z, a) ∈ u → ∃ (c : ℂ) (η : _), thetaPrime4 z = c • (e ∘ η)
def SubgroupClosurePeriodSubspace : Prop := ForAllLatticeBases fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H (y : G → I → Q) (Γ : AddSubgroup G), Scheme2 e Λ u H y →
  ∃ (U : Submodule ℂ (Fin g → ℂ)) (N : ℕ), N ≠ 0 ∧ (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) ∧
    ∀ z a, (z, a) ∈ u → (z ∈ U → a ∈ valClosure y Γ) ∧ (a ∈ Γ → ∃ l ∈ Λ, N • z - l ∈ U)
def DensePeriodSubspaceIsTop : Prop := ForAllLatticeBases fun {g G} _ e Λ u => ∀ (I : Type) [Fintype I] H ϑ (y : G → I → Q) (U : Submodule ℂ (Fin g → ℂ)) (n : ℕ),
  AuxIndex2 Λ H ϑ → (∀ z, ϑ z ≠ 0) → (∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)) → (∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ) →
  n ≠ 0 → (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set _)) → (∀ b, b ∈ valClosure y {a | ∃ z, ∃ l ∈ Λ, (z, a) ∈ u ∧ n • z - l ∈ U}) → U = ⊤

end CanonicalHeights2
