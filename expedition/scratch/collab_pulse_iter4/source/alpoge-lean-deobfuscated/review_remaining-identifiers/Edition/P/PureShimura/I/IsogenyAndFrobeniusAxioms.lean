/- Reading edition
States uniform hypotheses on environments, lifts, Hecke-type group structure, isogeny and
formal-neighbour relations, Frobenius transport, pigeonhole collisions, display lifts,
rational Frobenius lifts and compatible root extraction.
-/

import P.PureShimura.H.HeckeTubeRelationAxioms
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (RulePiece logT Eqv queryKey)
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p}
def EnvironmentExistsForPlace (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 (PureShimuraBounds2.Y.Condition D)) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (g : DominatesLogIterates D (S.C D)) => PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 (PureShimuraBounds2.Y.Condition D)) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 (PureShimuraBounds2.Y.Condition D)) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (ζ : ℂ) => IsAlgebraic ℚ ζ ∧ ∀ (p : ℕ) [Fact p.Prime] (v : RulePiece p),
  c < p → PadicFrobeniusLift.tailComplementSum v → v.σ ζ = ζ → ∃ e : Environment D (S.C D) p, e.v = v ∧ e.toDominatesLogIterates = g
def LiftAdmissibleAndUnique : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => ∀ M, ∀ a ∈ e.𝒜 M, (∃ φ, normProduct.Lift a φ) ∧ ∀ φ, normProduct.Lift a φ →
  (e.selectCoordinateBlock a φ).withinBounds p e.H e.μ ⊤ ∧ ∀ φ', normProduct.Lift a φ' → ∀ (A : Type) [CommRing A] (ψ : A →+* A) x G, TorsionApproximation p A → Lift p ψ →
    IsLiftCompatible p e.H (e.selectCoordinateBlock a φ) ψ x G → IsLiftCompatible p e.H (e.selectCoordinateBlock a φ') ψ x G
def GroupStructureAndHeckeTori : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 10)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D C p _} e c => (∀ S ∈ ({LinearGroup D p, e.hImageMem4} ∪ {S | ∃ M, S = levelCongruenceSet D p M} : Set (Set _)), 1 ∈ S ∧
    ∀ a ∈ S, IsUnit a ∧ a⁻¹ ∈ S ∧ ∀ b ∈ S, a * b ∈ S) ∧ e.hImageMem4 ⊆ LinearGroup D p ∧
  (∀ a ∈ LinearGroup D p, (∃ N, hasDenominatorBound N a) ∧ ∃ d α, Nat.Coprime d p ∧ normProduct.IsBoundedIsogeny D D d α ∧ (auxWidth p α)⁻¹ * a ∈ levelCongruenceSet D p 3) ∧
  (∀ y y' u, C.GaloisCompatibleData e.v.σ y y' u → ∃ u' ∈ levelCongruenceSet D p 3, HasTaggedMatrixLimit u u') ∧
  ∀ (q : {q : Nat.Primes // q.1 ≠ p}) (h : Vec2 D.n ℚ_[q.1.1]), SourceHypotheses.residualTerm2 D q.1.1 h → ∃ τ ∈ e.hImageMem4,
    (∀ q', q' ≠ q → τ.map (· q') = 1) ∧ ∀ (x : Vec2 D.n ℚ_[q.1.1]) (i : ℤ), ad D.L _ h *ᵥ x = (i : ℚ_[q.1.1]) • x →
      τ.map (· q) *ᵥ x = (q.1.1 : ℚ_[q.1.1]) ^ (c * i) • x
def IsogenyRelationAxioms : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 11)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => (∀ P : CoordinateFamily e, P.withinBounds → IntegralChangeOfBasis P P ∧ (∃ E c x, FieldInequalityAt (⟨P.y, P.a, E⟩ : CoordinateFamily e) c x 1) ∧
    (∃ Q b, IntegralChangeOfBasis P Q ∧ CombinedMaskIndex Q 1 b) ∧ ∀ k ∈ levelCongruenceSet D p 3, IntegralChangeOfBasis P (P.rightMulA k) → k = 1) ∧
  (∀ P Q : CoordinateFamily e, (Eq P Q → Eq Q P) ∧ (IntegralChangeOfBasis P Q → IntegralChangeOfBasis Q P ∧ (∀ T, IntegralChangeOfBasis Q T ∨ Eq Q T → IntegralChangeOfBasis P T) ∧
    ∀ η ∈ LinearGroup D p, IntegralChangeOfBasis (P.rightMulA η) (Q.rightMulA η))) ∧
  ∀ (P : CoordinateFamily e) c x h, FieldInequalityAt P c x h → (∀ η ∈ e.hImageMem4, ∃ c' x' h', FieldInequalityAt (P.rightMulA η) c' x' h') ∧ (∀ Q c' x' h', IntegralChangeOfBasis P Q → FieldInequalityAt Q c' x' h' →
      ∃ x'' h'', FieldInequalityAt Q c x'' h'' ∧ ∀ f, e.v.ν (x'' f - x f).1 < 1) ∧ (∀ x', (∀ f, e.v.ν (x' f - x f).1 < 1) → ∀ h',
      ∃ Q, IntegralChangeOfBasis P Q ∧ FieldInequalityAt Q c x' h') ∧ (∀ Q, IntegralChangeOfBasis P Q → FieldInequalityAt Q c x h → Eq P Q) ∧
    ∀ η ∈ e.hImageMem4, ∀ c' x' h', FieldInequalityAt (P.rightMulA η) c' x' h' → ∃ k ∈ FiniteGrowthAlgebra.G e.H ⊤ e.w.V.toSubring, isWeightTriangular e.H e.μ k ∧ h = h' * k
def FormalNeighborRelationAxioms : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 13)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} e _ => (∀ P Q : CoordinateFamily e, FormAlgebra P Q → FormAlgebra Q P ∧ (∀ T, FormAlgebra Q T ∨ Eq Q T → FormAlgebra P T) ∧
    (∀ η ∈ e.hImageMem4, FormAlgebra (P.rightMulA η) (Q.rightMulA η)) ∧ (∀ g, FormAlgebra (P.survives g) (Q.survives g)) ∧
    ∀ c x h c' x' h', FieldInequalityAt P c x h → FieldInequalityAt Q c' x' h' → IsUnit h → isWeightTriangular e.H e.μ (h⁻¹ * h') → Eq P Q) ∧
  ∀ (P : CoordinateFamily e) h b, CombinedMaskIndex P h b → FormAlgebra P P ∧ (∃ k ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.scale2 e.μ e.ϖ) ∧
    (∀ η ∈ e.hImageMem4, ∃ h', CombinedMaskIndex (P.rightMulA η) h' b ∧ e.sameIntegralCoset h h') ∧
    (∀ g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤, CombinedMaskIndex (P.survives g) (g * h) (g * b * (g.map e.σ)⁻¹)) ∧
    (∀ Q h' b', CombinedMaskIndex Q h' b' → (FormAlgebra P Q → b = b' ∧ e.sameIntegralCoset h h') ∧ (IntegralChangeOfBasis P Q → ∃! g, g ∈ FiniteGrowthAlgebra.G e.H ⊤ ⊤ ∧ FormAlgebra P (Q.survives g))) ∧
    ∀ Z, ActiveKeysBounded e.H e.μ ⊤ Z → (∀ i, e.v.ν (Z i) ^ (p - 1) < (p : ℝ)⁻¹) →
      ∃ Q c x h', FormAlgebra P Q ∧ FieldInequalityAt Q c x h' ∧ isWeightTriangular e.H e.μ (h'⁻¹ * (e.C h * ex e.H Z))
def FrobeniusTransportCompatible : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 11)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∀ (f : ℕ) (P : CoordinateFamily e), (∀ c x h, FieldInequalityAt P c x h → ∃ P', HasBoundedDuplicationModel (e.v.σ ^ f) P P') ∧
  ∀ P', HasBoundedDuplicationModel (e.v.σ ^ f) P P' → (∀ Q Q', HasBoundedDuplicationModel (e.v.σ ^ f) Q Q' → (Eq P Q → Eq P' Q') ∧ (IntegralChangeOfBasis P Q → IntegralChangeOfBasis P' Q') ∧ (FormAlgebra P Q → FormAlgebra P' Q')) ∧
    (∀ η ∈ e.hImageMem4, HasBoundedDuplicationModel (e.v.σ ^ f) (P.rightMulA η) (P'.rightMulA η)) ∧
    (∀ g, HasBoundedDuplicationModel (e.v.σ ^ f) (P.survives g) (P'.survives (g.map (e.σ ^ f : e.K ≃+* e.K)))) ∧
    (∀ P'', HasBoundedDuplicationModel e.v.σ P' P'' → HasBoundedDuplicationModel (e.v.σ ^ (f + 1)) P P'') ∧
    ∀ h b, CombinedMaskIndex P h b → CombinedMaskIndex P' (h.map (e.σ ^ f : e.K ≃+* e.K)) (b.map (e.σ ^ f : e.K ≃+* e.K))
def PigeonholeIsogenyCollision : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 14)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → CoordinateFamily e) (a : ι → SquareMatrix D.n (HasBoundedProjectiveCoords p)),
  logT p M → (M * N * p) ^ c < s.card → θ ∈ LinearGroup D p → (∀ i ∈ s, slashAction2 (P i) γ ∧ IntegralChangeOfBasis (P i) ((P i).rightMulA θ) ∧
    a i ∈ LinearGroup D p ∧ hasDenominatorBound 1 ((a i)⁻¹ * γ * a i) ∧ hasDenominatorBound N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ levelCongruenceSet D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.hImageMem4 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ IntegralChangeOfBasis ((P i).rightMulA η) (P j)
def DisplayLiftExists : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 13)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∀ Λ (P : CoordinateFamily e) h b h', CombinedMaskIndex P h b → e.sameIntegralCoset h h' → h' ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ →
  (∃ k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.scale2 e.μ e.ϖ) → ∃ Δ : IsUniformizerLike Λ P, Δ.h = h'
def RationalFrobeniusLiftExists (S : Scheme2) : Prop := ∀ D, Top.IsVariableOrZero D → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 (PureShimuraBounds2.Y.Condition D)) (PureShimuraBounds2.Y.affineLineGrading 3) PureShimuraBounds2.Y.Condition fun (c : ℕ) => PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 (PureShimuraBounds2.Y.Condition D)) (PureShimuraBounds2.Y.affineLineGrading 3) PureShimuraBounds2.Y.Condition fun (ζ : ℂ) => 0 < c ∧ IsAlgebraic ℚ ζ ∧ ∀ p (v : RulePiece p) x 𝔱 (f : ℕ) u,
  c < p → v.σ ζ = ζ → c ∣ f → isAdmissibleTorusPoint D 𝔱 x →
  (S.C D).GaloisCompatibleData (v.σ ^ f) x x u → ∃ δ, isFixedTorusConjugate D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, logT p M → Eqv p M δ (queryKey (u M))
def CompatibleRootExtraction : Prop := ∀ (D : Datum2) (r₀ : ℕ), 0 < r₀ → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition D).conj2 (PureShimuraBounds2.Y.Condition r₀)) (PureShimuraBounds2.Y.affineLineGrading 4) PureShimuraBounds2.Y.Condition fun (c : ℕ) => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] x 𝔱 δ' (g : SquareMatrix D.n (HasBoundedProjectiveCoords p)) (f : ℕ),
  0 < f → isAdmissibleTorusPoint D 𝔱 x → isFixedTorusConjugate D 𝔱 δ' → Lie.isAutomorphismMatrix D.L g → (∀ a ∈ 𝔱, (g *ᵥ fun i _ => (a i : ℚ_[_])) = fun i _ => (a i : ℚ_[_])) →
  g ^ f = auxWidth p δ' → ∃ δ, isFixedTorusConjugate D 𝔱 δ ∧ δ ^ f = δ' ^ c ∧ ∀ q, q.1.1 ∣ r₀ → (auxWidth p δ).map (· q) = (g ^ c).map (· q)
end PureShimura2.LatticeModel
