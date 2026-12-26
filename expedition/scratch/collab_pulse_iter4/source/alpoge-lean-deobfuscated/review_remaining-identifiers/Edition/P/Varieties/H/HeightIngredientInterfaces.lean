/- Reading edition
Defines the propositions describing local rings of coordinate tuples, Jacobian charts,
their maximality and monotonicity, integrality criteria and representative selection, and
assembles them into the height ingredient bundle with its consequences.
-/

import P.Varieties.A.AdmissibleVarietyFinitenessStatements
import P.Varieties.H.HypothesisPackagesAndMainAssembly

noncomputable section

open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.BirationalCase2 ProjectiveVarieties2.FieldCase2 ProjectiveVarieties2.GeneralTypeCase2 DerivationHeights.Frame2.J

namespace ProjectiveVarieties2.G

def IsValuationDominated2 {K R : Type} [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) (O : ValuationSubring R) : Prop :=
  ∀ a ∈ B, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ B)

def LocalRingExists : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (x : Fin N → R) (O : ValuationSubring R),
  x ≠ 0 → Over K O → ∃ B : Subalgebra K R, (B : Set R) = Local2 K x O ∧ IsValuationDominated2 B O ∧
    (∃ l, x l ≠ 0 ∧ ∀ j, x j / x l ∈ O) ∧ ∀ l, x l ≠ 0 → ((∀ j, x j / x l ∈ O) → ∀ j, x j / x l ∈ B) ∧
      ∀ B' : Subalgebra K R, IsValuationDominated2 B' O → (∀ j, x j / x l ∈ B') → B ≤ B'

def HasSmoothCanonicalModel {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (n : ℕ) (x : Fin N → R) : Prop :=
  ∃ (d : ℕ) (I : Ideal (Poly2 N K)), SmoothCase2.ImportedIsSmooth n I ∧ (∀ f, f ∈ I ↔ IsSaturated2 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    IsHomogeneousGenericPoint I x

def IsJacobianMaximizer {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (x : Fin N → R) (D : Fin n → Derivation K R R)
    (O : ValuationSubring R) (u : Fin n → R) : Prop := (∀ j, u j ∈ Local2 K x O) ∧ map_log_jacobian_det D u ≠ 0 ∧
  ∀ u' : Fin n → R, (∀ j, u' j ∈ Local2 K x O) → O.valuation (map_log_jacobian_det D u') ≤ O.valuation (map_log_jacobian_det D u)

def ForAllSmoothCharts (Q : ∀ (N n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (_ : Fin N → R) (_ : Fin n → Derivation K R R)
    (_ : ValuationSubring R), Prop) : Prop := ∀ (N n : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R]
  (x : Fin N → R) (z : Fin n → R) D (O : ValuationSubring R), HasSmoothCanonicalModel (K := K) n x → UniformBounds2.TranscendenceBasisWithDualDerivations z D → Over K O → Q N n K R x D O

def ChartExists : Prop := ForAllSmoothCharts fun _ _ K R _ _ _ x D O => (∃ u, IsJacobianMaximizer x D O u ∧
  ∀ m g, GT.Regular2 D m g → g / map_log_jacobian_det D u ^ m ∈ Local2 K x O) ∧
    ∀ a : R, (∀ O' : ValuationSubring R, Local2 K x O ⊆ O' → a ∈ O') → a ∈ Local2 K x O

def ChartMaximal : Prop := ForAllSmoothCharts fun _ n K R _ _ _ x D O => ∀ (N' r : ℕ) (x' : Fin N' → R) (ψ : Fin r → R) u u',
  HasRegularDerivationBound K n x' ψ → IsJacobianMaximizer x D O u → (∀ j, u' j ∈ Local2 K x' O) → O.valuation (map_log_jacobian_det D u') ≤ O.valuation (map_log_jacobian_det D u)

def LocalRingInclusion : Prop := ∀ (N n r r' : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ : Fin r → R) (ψ' : Fin r' → R), HasSmoothCanonicalModel (K := K) n x → HasSmoothCanonicalModel (K := K) n x' → HasRegularDerivationBound K n x ψ → HasRegularDerivationBound K n x' ψ' →
  SameModel2 K x' ψ' → ∀ O, Over K O → Local2 K x' O ⊆ Local2 K x O

def SurfaceJacobianStrictDrop : Prop := ∀ (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (O : ValuationSubring R)
  (z w u : Fin 2 → R) (D : Fin 2 → Derivation K R R), UniformBounds2.TranscendenceBasisWithDualDerivations z D → UniformBounds2.IsValuationAdaptedBasis K O w 0 → UniformBounds2.IsValuationUniformizer O (w 0) →
  (∀ j, u j ∈ O ∧ ∃ P : Polynomial K, P ≠ 0 ∧ O.valuation (Polynomial.aeval (u j) P) < 1) →
    O.valuation (map_log_jacobian_det D u) < O.valuation (map_log_jacobian_det D w)

def ValuativeIntegralityCriterion : Prop := ∀ (N : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (B : Subalgebra K R) [IsFractionRing B R]
  (O : ValuationSubring R) (y : Fin N → R), IsValuationDominated2 B O → (∀ a : R, (∀ O' : ValuationSubring R, (B : Set R) ⊆ O' → a ∈ O') →
    a ∈ B) → (∀ j, y j ∈ O) → (∀ O' : ValuationSubring R, IsValuationDominated2 B O' → (∀ j, y j ∈ O') → ∀ j, ∃ P : Polynomial B,
      P.Monic ∧ O'.valuation (Polynomial.aeval (y j) P) < 1) → ∀ j, y j ∈ B

def SurfaceLocalRingInclusion : Prop := ∀ (N r : ℕ) (K R : Type) [Field K] [CharZero K] [Field R] [Algebra K R] (x x' : Fin N → R)
  (ψ' : Fin r → R), HasSmoothCanonicalModel (K := K) 2 x → HasSmoothCanonicalModel (K := K) 2 x' → HasRegularDerivationBound K 2 x' ψ' →
    ∀ O, Over K O → Local2 K x' O ⊆ Local2 K x O

def CanonicalImpliesGeneral : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (Poly2 N K)),
  ImportedIsCanonicallyPolarised n d I → ImportedIsGeneral n d I

def BirationalRepresentativeSelection : Prop := ∀ (N : ℕ) (K : Type) [Field K] (𝓘 : Set (Ideal (Poly2 N K))) (T : Finset (Ideal (Poly2 N K))),
  (∀ I ∈ 𝓘, ∃ J ∈ T, Birational2 K I J) → ∃ T' : Finset (Ideal (Poly2 N K)), T'.card ≤ T.card ∧ ∀ I ∈ 𝓘, ∃ J ∈ T', J ∈ 𝓘 ∧
    ∃ (R : Type) (_ : Field R) (_ : Algebra K R) (x x' : Fin N → R), IsHomogeneousGenericPoint I x ∧ IsHomogeneousGenericPoint J x'

structure GeometricInputs : Prop extends D.GeometricHypotheses where
  directionsBound : TensorChartChangeLaw
  patchCompatibility : PointHeightBoundsAndGeneralType

structure ChartConstructionInputs : Prop where
  basePoint : GeometricInputs → LocalRingExists
  chartAt : GeometricInputs → LocalRingExists → ChartExists
  chartData5 : GeometricInputs → LocalRingExists → ChartExists → ChartMaximal
  chartMap : GeometricInputs → LocalRingExists → ChartExists → ChartMaximal → LocalRingInclusion
  residue2 : GeometricInputs → SurfaceJacobianStrictDrop
  ambientData : GeometricInputs → ValuativeIntegralityCriterion
  assembleChart : GeometricInputs → LocalRingExists → ChartExists → ChartMaximal → SurfaceJacobianStrictDrop → ValuativeIntegralityCriterion → SurfaceLocalRingInclusion
  pointData3 : GeometricInputs → LocalRingExists → CanonicalImpliesGeneral
  pick : GeometricInputs → BirationalRepresentativeSelection
  inst : GeometricInputs → LocalRingExists → ChartExists → GeneralTypeCase2.ModelImpliesDerivationGenerated

theorem rigid_implies_general_and_sameModel (a : LocalRingInclusion) (s : SurfaceLocalRingInclusion) (g : CanonicalImpliesGeneral) {N n d : ℕ} {K : Type} [Field K] [CharZero K] :
    (∀ I : Ideal (Poly2 N K), ImportedIsRigid n d I → ImportedIsGeneral n d I) ∧ ∀ (I J : Ideal (Poly2 N K)) (R : Type) [Field R] [Algebra K R]
      (x x' : Fin N → R), ImportedIsRigid n d I → ImportedIsRigid n d J → IsHomogeneousGenericPoint I x → IsHomogeneousGenericPoint J x' → SameModel2 K x x' := by
  have gen : ∀ I : Ideal (Poly2 N K), ImportedIsRigid n d I → ImportedIsGeneral n d I := fun I h => h.elim (g N n d K I) fun h => h.1 ▸ h.2.1
  have fr : ∀ (I : Ideal (Poly2 N K)) (R : Type) [Field R] [Algebra K R] (x : Fin N → R), ImportedIsRigid n d I → IsHomogeneousGenericPoint I x →
      ∃ (r : ℕ) (ψ : Fin r → R), HasRegularDerivationBound K n x ψ := fun I R _ _ x h f =>
    h.elim (fun h => (h.2.2 R x f).imp fun _ => Exists.imp fun _ k => k.1) fun h => h.1 ▸ h.2.2 R x f
  have le : ∀ (I J : Ideal (Poly2 N K)) (R : Type) [Field R] [Algebra K R] (x x' : Fin N → R), ImportedIsRigid n d I → ImportedIsRigid n d J →
      IsHomogeneousGenericPoint I x → IsHomogeneousGenericPoint J x' → ∀ O, Over K O → Local2 K x' O ⊆ Local2 K x O := by
    intro I J R _ _ x x' h h' f f'
    have v : HasSmoothCanonicalModel (K := K) n x := ⟨d, I, (gen I h).1, (gen I h).2.1, f⟩
    have v' : HasSmoothCanonicalModel (K := K) n x' := ⟨d, J, (gen J h').1, (gen J h').2.1, f'⟩
    obtain ⟨r, ψ, k⟩ := fr I R x h f
    rcases h' with h' | ⟨rfl, h'⟩
    · obtain ⟨r', ψ', k', e⟩ := h'.2.2 R x' f'
      exact a N n r r' K R x x' ψ ψ' v v' k k' e
    · obtain ⟨r', ψ', k'⟩ := h'.2 R x' f'
      exact s N r' K R x x' ψ' v v' k'
  exact ⟨gen, fun I J R _ _ x x' h h' f f' O o => (le J I R x' x h' h f' f O o).antisymm (le I J R x x' h h' f f' O o)⟩

theorem cases_of_input_bound (o : GeometricInputs) (q : ChartConstructionInputs) : (FieldCase2.ImportedGeneralCase → Count2) ∧ (ProjectiveFiniteness.ImportedGeneralCase → FinitelyManyUpToEquivalence) := by
  have hMemO5 := q.basePoint o
  have hChart6 := q.chartAt o hMemO5
  have hChartSpec4 := q.chartData5 o hMemO5 hChart6
  have hChartFin := q.chartMap o hMemO5 hChart6 hChartSpec4
  have hPtA2 := q.residue2 o
  have hPtB := q.ambientData o
  have hComb := q.assembleChart o hMemO5 hChart6 hChartSpec4 hPtA2 hPtB
  have hPick3 := q.pointData3 o hMemO5
  have hPick := q.pick o
  refine ⟨Exists.imp fun G t => ⟨t.1, fun N n d K _ _ S => ?_⟩, fun t N n d K _ _ T fg => ?_⟩
  all_goals obtain ⟨gen, iso⟩ := rigid_implies_general_and_sameModel hChartFin hComb hPick3 (N := N) (n := n) (d := d) (K := K)
  · obtain ⟨T, c, h⟩ := (t.2 N n d K S _ rfl).2
    obtain ⟨T', c', h'⟩ := hPick N K {I | ImportedIsRigid n d I ∧ GoodOutside2 n S I} T fun I k => h I (gen I k.1) k.2
    refine ⟨T', (Nat.cast_le.2 c').trans c, fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩
  · obtain ⟨s, h⟩ := t N n d K T fg
    obtain ⟨T', -, h'⟩ := hPick N K {I | ImportedIsRigid n d I ∧ ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) →
      SmoothCase2.HasSmoothModelAt n O I} s fun I k => h I ⟨(gen I k.1).1, (gen I k.1).2.1, (gen I k.1).2.2, k.2⟩
    refine ⟨T', fun I a b => ?_⟩
    obtain ⟨J, m, k, R, _, _, x, x', f, f'⟩ := h' I ⟨a, b⟩
    exact ⟨J, m, R, _, _, x, x', f, f', iso I J R x x' a k.1 f f'⟩

end ProjectiveVarieties2.G
