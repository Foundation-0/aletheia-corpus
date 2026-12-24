/- Reading edition
Derives scale bounds for Lie algebra automorphisms, membership in the period locus and
domain, and graphs of associated coordinate functions.
-/

import P.SpecialPoints.S.ScaleBoundsForLieDomainOperations
import P.PureShimura.C.CayleyParametrizationOfDomain

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.K
open PureShimura2 Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [FiniteCoords K E] {T : thetaChar K} {L : LieLattice2 n} {D : Datum2}
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice tensor2)

theorem lie_automorphism_predicate_bound [ZeroDetectedByRelation T] [CompatibleData T s] [Field E] [generatedSubalgebra K E] [levelPowerOperator s (lexKey K E) i] [BoxRow s D.L j] : IsBoundedDefinable T s (fun _ (g : SquareMatrix D.n E) => N.isAutomorphismMatrix D g) (max i j + 16) :=
  have h := (inferInstance : IsBoundedDefinable T s (fun _ (g : SquareMatrix D.n E × Unit) => IsUnit g.1.det ∧ ∀ x, g.1 * ad D.L E x = ad D.L E (g.1 *ᵥ x) * g.1) _)
  (h.comp _ _ _ (h' := modular_uniform_below_budget h.c)).up'
instance IsBoundedDefinable.isAut_unipotent_real [ZeroDetectedByRelation T] [CompatibleData T s] [Field E] [generatedSubalgebra K E] [levelPowerOperator s (lexKey K E) i] [BoxRow s D.L j] [FiniteCoords K α] {f : α → SquareMatrix D.n E} [BoundedGraphInput T s f k] :
    IsBoundedDefinable T s (fun _ a => N.isAutomorphismMatrix D (f a)) (max (max i j + 16) k + 2) := lie_automorphism_predicate_bound.adCentralizer α f k
variable [CompatibleData realOrder s] [FiniteCoords ℝ α]
theorem period_locus_membership_bound [BoxRow s D.L j] : IsBoundedDefinable realOrder s (fun _ y => y ∈ periodPoints2 D.L) (j + 23) :=
  have h := (inferInstance : IsBoundedDefinable realOrder s (fun _ (y : Vec2 D.n ℝ × Unit) => ad D.L ℝ y.1 ^ 3 = -ad D.L ℝ y.1 ∧ (D.twistedKillingForm y.1).PosDef) _)
  (h.comp _ _ _ (h' := modular_uniform_below_budget h.c)).up'
instance IsBoundedDefinable.periodPoints2 [BoxRow s D.L j] {f : α → Vec2 D.n ℝ} [BoundedGraphInput realOrder s f i] : IsBoundedDefinable realOrder s (fun _ a => f a ∈ periodPoints2 D.L) (max (j + 23) i + 2) := period_locus_membership_bound.adCentralizer α f i
instance IsBoundedDefinable.pp [BoxRow s D.L j] {f g : α → Vec2 D.n ℝ} [BoundedGraphInput realOrder s f i] [BoundedGraphInput realOrder s g k] :
    IsBoundedDefinable realOrder s (fun _ a => f a ∈ D.pp (g a)) (max j (max i k) + 14) :=
  (IsBoundedDefinable.comp_two_graphs (S := fun _ v y => ∃ x, ad D.L ℝ y *ᵥ x = v) inferInstance α f g i k).up'
instance IsBoundedDefinable.cancelsOnSteps [BoxRow s D.L j] {f : α → SquareMatrix D.n ℂ} {g : α → Vec2 D.n ℝ} [BoundedGraphInput realOrder s f i] [BoundedGraphInput realOrder s g k] :
    IsBoundedDefinable realOrder s (fun _ a => D.PreservesPeriodFlag (f a) (g a)) (max j (max i k) + 30) :=
  (IsBoundedDefinable.comp_two_graphs (S := fun _ v y => D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.bracket2 y) * v * D.bracket2 y = 0) inferInstance α f g i k).up'
instance IsBoundedDefinableMap.co [BoxRow s D.L j] : IsBoundedDefinableMap realOrder s (fun p : Vec2 D.n ℝ × Vec2 D.n ℝ => D.co p.1 p.2) (j + 50) :=
  ⟨(inferInstance : hasGraphSizeBound realOrder s (fun p : Vec2 D.n ℝ × Vec2 D.n ℝ =>
    I • ((D.pm p.2 * D.pm p.1 + (1 - D.pm p.2) * (1 - D.pm p.1))⁻¹ *ᵥ (D.pm p.2 *ᵥ permutationTags p.1))) _).up'⟩
variable [DomainSizeBound s D j]
omit [FiniteCoords ℝ α] in
theorem domain_membership_bound : IsBoundedDefinable realOrder s (fun _ y => y ∈ D.X) (j + 45) :=
  (inferInstance : IsBoundedDefinable realOrder s (fun _ (y : Vec2 D.n ℝ) => ∃ b : Vec2 D.n ℝ, ((1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ b = 0 ∧
    PosDef (D.twistedKillingForm D.y₀ * (1 - ad D.L ℝ b ^ 2) : SquareMatrix D.n ℝ)) ∧
    ((1 - ad D.L ℝ b)⁻¹ * (1 + ad D.L ℝ b)) *ᵥ D.y₀ = y) _).up'.isFormula_congr fun _ y => by
      exact (Set.ext_iff.1 (L.cayley_param_bijection _ D.L _ D.mem).1.image_eq y).symm
instance IsBoundedDefinable.hermitianDomain2 {f : α → Vec2 D.n ℝ} [BoundedGraphInput realOrder s f i] : IsBoundedDefinable realOrder s (fun _ a => f a ∈ D.X) (max (j + 45) i + 2) := domain_membership_bound.adCentralizer α f i
instance IsBoundedDefinable.hZero5 {f : α → SquareMatrix D.n ℝ} [BoundedGraphInput realOrder s f i] : IsBoundedDefinable realOrder s (fun _ a => hasFamilySizeWithAdvice D (f a)) (max i j + 55) :=
  ((inferInstance : IsBoundedDefinable realOrder s (fun _ (g : SquareMatrix D.n ℝ × Unit) => N.isAutomorphismMatrix D g.1 ∧ ∀ y ∈ D.X, g.1 *ᵥ y ∈ D.X) _).comp_two_graphs
    (S := fun _ g _ => hasFamilySizeWithAdvice D g) α f (fun _ => ()) i i (v := ⟨⟨(IsBoundedDefinable.const (h := ⟨Fintype.card_sum.trans_le
      (levelPowerOperator.of_prod_fst (BoundedGraphInput.p (T := realOrder) (f := f)).g.c).le⟩)).isFormula_congr fun _ _ => iff_true_intro rfl⟩⟩)).up'
section
variable {x y : α → Vec2 D.n ℝ} [u : BoundedGraphInput realOrder s x k] [v : BoundedGraphInput realOrder s y l]
instance IsBoundedDefinable.complexMatrixPointRelation {g : α → SquareMatrix D.n ℂ} [BoundedGraphInput realOrder s g i] : IsBoundedDefinable realOrder s (fun _ a => N.movesTo D (g a) (x a) (y a)) (max (max i j) (max k l) + 55) :=
  (IsBoundedDefinable.comp_two_graphs (S := fun _ g (p : Vec2 D.n ℝ × Vec2 D.n ℝ) => p.2 ∈ D.X ∧ D.bracket2 p.2 *ᵥ (permutationTags p.2 - g *ᵥ permutationTags p.1) = permutationTags p.2 - g *ᵥ permutationTags p.1)
    inferInstance α g (fun a => (x a, y a)) i _ (v := ⟨u.p.mk' v.p⟩)).up'
instance IsBoundedDefinable.translateWitt {g : α → Vec2 D.n ℂ} [BoundedGraphInput realOrder s g i] : IsBoundedDefinable realOrder s (fun _ a => D.IsAdjointDomainShift (g a) (x a) (y a)) (max (max i j) (max k l) + 80) :=
  (IsBoundedDefinable.complexMatrixPointRelation (g := fun a => D.e2 (g a))).up'
end
instance IsBoundedDefinableMap.idx5 : IsBoundedDefinableMap realOrder s (fun p : SquareMatrix D.n ℂ × Vec2 D.n ℝ => D.idx5 p.1 p.2) (j + 70) :=
  ⟨(hasGraphSizeBound.comp₂ (g := fun (g : SquareMatrix D.n ℂ) ξ => (D.bracket2 D.y₀ * g * D.e2 ξ * D.bracket2 D.y₀ + (1 - D.bracket2 D.y₀)).det) hasGraphSizeBound.hasGraphSizeBoundMax _ Prod.fst
    (fun p : SquareMatrix D.n ℂ × Vec2 D.n ℝ => D.co D.y₀ p.2) _ _).up'⟩
instance IsBoundedDefinableMap.coordMap4 : IsBoundedDefinableMap realOrder s (D.co D.y₀) (j + 55) := ⟨(IsBoundedDefinableMap.co.p.comp₂ _ (fun _ => D.y₀) (fun y => y) _ _).up'⟩
instance IsBoundedDefinableMap.tensor2 : IsBoundedDefinableMap realOrder s (tensor2 D) (j + 62) :=
  ⟨(hasGraphSizeBound.comp (g := fun ξ : Vec2 D.n ℂ => D.e2 (-star ξ)) IsBoundedDefinableMap.bracket2.p _ (D.co D.y₀) _ (h' := ⟨IsBoundedDefinableMap.coordMap4.p⟩)).up'⟩
instance IsBoundedDefinableMap.blockMinGram : IsBoundedDefinableMap realOrder s (EntrywiseAnalyticAt.blockMinGram D) (j + 85) :=
  ⟨(IsBoundedDefinableMap.hNormHeight2.p.comp _ _ _ (h' := ⟨IsBoundedDefinableMap.idx5.p.comp₂ _ (EntrywiseAnalyticAt.tensor2 D) (fun y => y) _ _ (u := ⟨IsBoundedDefinableMap.tensor2.p⟩)⟩)).up'⟩

example {R : ℕ} (adjugateTracePairing : realEquivalenceExtension) (h : isBoundedDatum D R) : PointedDifferentialAlgebra (A 150 R) fun b : ℝ => ∀ y ∈ D.X, ‖y‖ * EntrywiseAnalyticAt.blockMinGram D y ≤ b ∧ ‖D.co D.y₀ y‖ ≤ b := by
  have := adjugateTracePairing.hcLe3 h.1
  have : DomainSizeBound (hcLe3 h.1) D 0 := ⟨h⟩
  exact predicate_bound_of_prod_unit (hcLe3 h.1) 150

end PureShimuraBounds2.K
