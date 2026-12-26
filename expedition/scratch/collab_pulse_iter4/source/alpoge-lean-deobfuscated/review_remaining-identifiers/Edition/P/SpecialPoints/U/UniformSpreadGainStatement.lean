/- Reading edition
States and proves, from reduction and approximation inputs, a uniform gain inequality
moving points to explicitly bounded spread while controlling normalized function values.
-/

import P.SpecialPoints.H.HeightBlocksVersusExplicitBounds
import P.SpecialPoints.S.SiegelReductionToLocalApproximation
import P.SpecialPoints.S.SpreadingConditionExistence
import P.SpecialPoints.A.AckermannBoundsForAlgebraicity
import P.SpecialPoints.A.AlgebraicityAndSpreadTransfer
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.PureShimura.N.NearbyMaximumComparisonPrinciple
import P.PureShimura.N.NormalizedFormsAndDimensionCounting

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.W.LocalChart
open Matrix PureShimura2 PureShimura2.SubdataAndModularForms PureShimuraBounds2.TorusRealizesGoodSet
open PureShimura2.W (norm2 realSquareMatrix reindexRat IsReduced2 IsTrivialOn isIrreducibleDatum AdmissibleExtension boundedIntegralGeneratorData)
open PureShimuraBounds2.K (hcLe3 levelPowerOperator le_affineLineGrading_of_le)

def UniformSpreadGainStatement : Prop := ∀ (D₀ : Datum2) y₀ (s : SquareMatrix D₀.n ℚ) P₀ n R, isBoundedDatum D₀ R → n ≤ R → hasBoundedCoords ℝ R y₀ → ReducedFourVertexData R s → isIrreducibleDatum D₀ → y₀ ∈ D₀.X →
  (∀ ω ∈ boundedIntegralGeneratorData D₀, ω * s = s * ω) → IsAdStable D₀ P₀ → (∀ W : Submodule ℝ (Vec2 D₀.n ℝ), (∀ x ∈ W, P₀ *ᵥ x = x ∧ x ⬝ᵥ killingMatrix2 D₀.L ℝ *ᵥ x = 0 ∧
    ∀ v ∈ D₀.pp y₀, realSquareMatrix s *ᵥ v = v → ad D₀.L ℝ v *ᵥ x ∈ W) → W = ⊥) → ∀ (D : Datum2) ι (Y : ℕ) (t : SquareMatrix D.n ℚ), isIrreducibleDatum D → D.n ≤ n → AdmissibleExtension D₀ D ι Y Y →
  t * ι = ι * s → (∀ ω ∈ boundedIntegralGeneratorData D, ω * t = t * ω) → ∀ l α, N.isAutomorphismMatrix D α → l * α = α * realSquareMatrix t → IsAdmissible14 D l (α *ᵥ reindexRat ι y₀) → ∀ (Z k : ℕ) f, 0 < k → D.IsHolomorphicAtIdentity f →
  (∀ x ∈ IsTrivialOn D l, norm2 D k f x ≤ 1) → ∀ x ∈ IsTrivialOn D l, IsReduced2 D Z x →
    ∃ x' ∈ IsTrivialOn D l, IsReduced2 D ((Y + 2) ^ A 892 R) x' ∧ norm2 D k f x ≤ (Y + Z + 2) ^ (A 892 R * k) * norm2 D k f x'

theorem uniformSpreadGain_holds (nd : TorusRealizesGoodSet.IsGenericPair) (hNormHeight2 : TorusRealizesGoodSet.DimensionBoundOfQuadraticLowerBound) (gatherAt : Siegel2.N.SiegelReductionBound2) (routing_lower_bound : Siegel2.GramDeterminantBounds) : UniformSpreadGainStatement := by
  intro D₀ y₀ s P₀ n R h l ay sq s₀ m c i w D ι Y t s₁ l' quarterMin e c' u α a e' v Z k f
  have b := h.1
  have : levelPowerOperator (hcLe3 b) D.n 0 := ⟨l'.trans l⟩
  obtain ⟨P₁, i₁, r₁⟩ := Approx4.avoids_kernels_of_ackermann_lower_bound (F := A 9) ⟨(ack_mono_right 6).iterate 9, fun _ => le_rfl⟩ D₀ y₀ (realSquareMatrix s) P₀ R b ⟨h.2.1.1, fun i j k => by
    simpa [ad, Pi.single_apply] using h.2.1.2 i j k⟩ ay (fun j => K.P.height_bound_map (Rat.castHom ℝ) (sq j.1 j.2.1)) m i w
  rw [show hxPolar (A 9) R = A 891 R from (congrFun (Function.iterate_mul (ack 6) 9 99) R).symm] at r₁
  obtain ⟨P₂, i₂, r₂⟩ := PolynomialFiberBounds.bounded_witness_transfer D₀ D ι Y Y _ y₀ s t P₁ s₀ s₁ quarterMin m e c c' i₁ r₁
  obtain ⟨i₃, r₃⟩ := PolynomialFiberBounds.spread_transport_under_automorphism D _ _ _ u P₂ α a e' i₂ r₂
  have dt := quarterMin.2.2.2.2.1
  exact nd D _ u _ (A 891 R) _ _ Y Z k (countable_mvPolynomial2 D.n) f (hNormHeight2 _ _ (le_affineLineGrading_of_le (hcLe3 b) _ 891)) (Nat.cast_le.2 (by
    unfold countable_mvPolynomial2 Siegel2.N.reduce2; exact le_affineLineGrading_of_le (hcLe3 b) _ 891)) (successiveMinimum gatherAt routing_lower_bound _) (le_affineLineGrading_of_le (hcLe3 b) _ 891) (exists_level_separating_family _ D Y le_rfl s₁ dt) s₁ dt v i₃ r₃
    ((iterExp_le_ackermann (Setup6.constantLift b (by omega))).trans_eq (congrArg _ Setup6.A_comp_eq_add))

theorem realSquareMatrix_one3 {n : ℕ} : realSquareMatrix (1 : SquareMatrix n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
variable (h : UniformSpreadGainStatement) {D₀ : Datum2} {n R : ℕ} (a : isBoundedDatum D₀ R) (l : n ≤ R)
include h a l
theorem norm_propagation_bound (s₀ : isIrreducibleDatum D₀) (D : Datum2) (ι) (X Z k : ℕ) (f) (s : isIrreducibleDatum D) (l' : D.n ≤ n) (quarterMin : AdmissibleExtension D₀ D ι X X) (hK6 : 0 < k) (m : f ∈ D.polynomialGrowthFunctions)
    (b : ∀ y ∈ D.X, norm2 D k f y ≤ 1) (x) (t : IsReduced2 D Z x) :
    ∃ y, IsReduced2 D ((X + 2) ^ A 892 R) y ∧ norm2 D k f x ≤ (X + Z + 2) ^ (A 892 R * k) * norm2 D k f y := by
  have hY0Mem : D₀.y₀ ∈ D₀.X := mem_connectedComponentIn D₀.mem
  have hDOne : N.isAutomorphismMatrix D (1 : SquareMatrix D.n ℝ) := ⟨by simp, by simp⟩
  refine (h D₀ D₀.y₀ 1 1 n R a l a.2.2 (fun i j => WeightedTensor.polynomial_bound_of_rat_bound ?_) s₀ hY0Mem (by simp) ⟨fun z => s₀.1 (by rw [← one_mulVec D₀.y₀, z, zero_mulVec]),
    mul_one _, by simp⟩ (fun W k => J.eq_bot_of_isotropic W fun x m => ⟨(k x m).2.1, fun v p => (k x m).2.2 v p (by rw [realSquareMatrix_one3, one_mulVec])⟩) D ι X 1 s l' quarterMin
    (by simp) (by simp) 1 1 hDOne (by rw [realSquareMatrix_one3]) ⟨⟨hDOne, by simp⟩, mul_one _, one_mulVec _, by rw [one_mulVec]; exact quarterMin.2.2.2.1 _ hY0Mem⟩ Z k f hK6 m.1
    (fun y m => b y m.1) x ⟨t.1, one_mulVec x⟩ t).imp fun _ => And.right
  have : 1 ≤ R := le_trans (by norm_num) a.1
  rw [one_apply]
  split_ifs
  exacts [⟨this, this⟩, ⟨R.zero_le, this⟩]
theorem local_chart_bound_of_transition (quarterMin : ModularFunctionBounds.BoundedCenterConfiguration) (hk : ModularFunctionBounds.DomainModelTransitionAndLift) {y₀ t₀} (c : SubdataAndModularForms.CutOutInWeight2 D₀ y₀ t₀) (ay : hasBoundedCoords ℝ R y₀) (sq : ∀ i, ReducedFourVertexData R (t₀ i)) (D : Datum2) (ι X t) (s : isIrreducibleDatum D)
    (l' : D.n ≤ n) (b : AdmissibleExtension D₀ D ι X X) (e : W.ExponentVector D ι t₀ t) (i : Fin 2) : ModularFunctionBounds.NearbyMaximumComparison (A 892 R) D X t i := by
  intro B Z k f hK6 hf u hIgnoreExtra x m hMBound hLast
  obtain ⟨_, _, -, hB⟩ := quarterMin D₀ y₀ t₀ c n
  obtain ⟨_, hH⟩ := hk n
  obtain ⟨-, -, ty, -, q⟩ := (hB D ι X t s l' b e).2.2.2 i
  obtain ⟨u1, hUOneSpec, hUOneRel⟩ := q B u hIgnoreExtra
  obtain ⟨α, ⟨-, g, -⟩, eα⟩ := hIgnoreExtra
  have hFamilySizeG : EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (realSquareMatrix α) := connectedComponentIn_subset {g : SquareMatrix D.n ℝ | EntrywiseAnalyticAt.hasFamilySizeWithAdvice D g} 1 g
  have hIntertwine : realSquareMatrix u * realSquareMatrix α = realSquareMatrix α * realSquareMatrix (t i) := by rw [← ModularFunctionBounds.realSquareMatrix_mul, ← ModularFunctionBounds.realSquareMatrix_mul, eα]
  obtain ⟨P, p1, p2, hPCond, hPExtra⟩ := c.nd i
  exact h D₀ y₀ (t₀ i) P n R a l ay (sq i) c.chartData2.1 c.chartData2.2.2.2 (c.inv i).2.2.1 ⟨p2, hPCond, ModularFunctionBounds.span_commutes_ad D₀ P p1⟩ hPExtra D ι X (t i) s l' b
    (e i).1 (e i).2 _ _ hFamilySizeG.1 hIntertwine ⟨(hH D X l' s b.2.2.2.2.1 _ u 0 0 u1 hUOneRel).1, by rw [← ModularFunctionBounds.realSquareMatrix_mul, hUOneSpec, realSquareMatrix_one3], by
      rw [mulVec_mulVec, hIntertwine, ← mulVec_mulVec]; exact congrArg _ ty, hFamilySizeG.2 _ (b.2.2.2.1 _ c.chartData2.2.2.2)⟩ Z k f hK6 hf hMBound x m hLast

end PureShimuraBounds2.W.LocalChart
