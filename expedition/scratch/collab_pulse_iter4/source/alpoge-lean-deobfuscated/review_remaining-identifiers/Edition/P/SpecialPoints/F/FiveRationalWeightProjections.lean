/- Reading edition
Constructs five bounded mutually orthogonal rational idempotents summing to the identity
whose weighted sums give equivariant basis changes for positive rational parameters.
-/

import P.SpecialPoints.G.GradedProjectionsCountability

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds.BoundedEquationFamily
open PureShimura2 PureShimura2.L PureShimura2.N.NilpotentOrbitDegeneration Matrix K
open Siegel2 (intMatrixToReal2)
variable {D : Datum2} {R : ℕ} (s : isBoundedDatum D R) {w : Vec2 D.n ℝ} {G : SquareMatrix D.n ℤ}
include s
open EntrywiseAnalyticAt.G in
theorem exists_bounded_weight_projections (t : WeightControlled D w) (g : SubFamily R G (N.A.ev w 2)) : ∃ π : Fin 5 → SquareMatrix D.n ℚ, (∀ i, ReducedFourVertexData (A 60 R) (π i)) ∧
    (∀ u, countable_algebraicClosure_rat u ∈ N.A.ev w 2 → π 4 *ᵥ u = u) ∧ ∑ i, π i = 1 ∧ (∀ i j, π i * π j = if i = j then π i else 0) ∧
      ∀ s : ℚ, 0 < s → D.EquivariantBasisChanges D (∑ i : Fin 5, s ^ (2 - (i.val : ℤ)) • π i) := by
  obtain ⟨x, -, t, -⟩ := t
  have := everyAtom.real_equivalence_extension.hcLe3 s.1
  have : DomainSizeBound (hcLe3 s.1) D 0 := ⟨s⟩
  have : ∀ i j, levelPowerOperator (hcLe3 s.1) (G i j).natAbs 0 := fun i j => .abs2 (g.1 i j)
  have W : ∀ u, u ∈ LaurentPoly D.L ((2 : ℝ)⁻¹ • w) 1 ↔ u ∈ N.A.ev w 2 := fun u => by
    rw [mem_eigenspace_iff3, N.A.mem_realSpan_adjoin, ad_smul, smul_mulVec, one_smul, inv_smul_eq_iff₀ two_ne_zero]; rfl
  generalize (2 : ℝ)⁻¹ • w = h at t W
  obtain ⟨u, hu⟩ : ∃ u : Fin D.n → Vec2 D.n ℚ, u = fun j i => (G i j : ℚ) := ⟨_, rfl⟩
  have : K.smallCols ℚ (hcLe3 s.1) u 9 := ⟨hu ▸ K.degreeBlock (hcLe3 s.1) 9⟩
  have u1 : ∀ v, intMatrixToReal2 G *ᵥ v = ∑ j, v j • countable_algebraicClosure_rat (u j) := fun v => funext fun i => by
    simp [hu, intMatrixToReal2, countable_algebraicClosure_rat, mulVec, dotProduct, mul_comm]
  have hMem : ∀ j, countable_algebraicClosure_rat (u j) ∈ LaurentPoly D.L h 1 := fun j => (W _).2 ((g.2 _).2 ⟨Pi.single j 1, by simp [u1, Pi.single_apply]⟩)
  have k : ∀ z : Fin D.n × Fin D.n → ℚ, (∀ p : Fin D.n × Fin D.n, (fun q : Fin D.n × Fin D.n => (ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) ⬝ᵥ z +
      u p.1 p.2 = 0) ↔ ∀ j, ad D.L ℚ (u j) *ᵥ ∑ i, ad D.L ℚ (u i) *ᵥ (fun l => z (i, l)) = -u j := fun z => by
    simp only [funext_iff, Prod.forall, mulVec_sum, mulVec_mulVec]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply, Pi.neg_apply, add_eq_zero_iff_eq_neg]
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  obtain ⟨p, hp, m, -, -, e1⟩ := t.taggedConsistencyRows
  obtain ⟨v, rfl⟩ := (g.2 p).1 ((W p).1 hp)
  have m1 : ∀ p q : Fin D.n × Fin D.n, flagWeightsSatisfy (A 28 R) ((ad D.L ℚ (u p.1) * ad D.L ℚ (u q.1)) p.2 q.2) := fun p q => rat_const_bound_of_index_le (hcLe3 s.1) 28
  have hSmall : ∀ p : Fin D.n × Fin D.n, flagWeightsSatisfy (A 28 R) (u p.1 p.2) := fun p => rat_const_bound_of_index_le (hcLe3 s.1) 28
  obtain ⟨z, hTraceBounds, topGram⟩ := exists_bounded_rational_solution (Setup6.hundred_le_lam (j := 28) s.1) (le_affineLineGrading_of_le (hcLe3 s.1) _ 28) m1 hSmall (z := fun q => φ (2 * v q.1 * m q.2)) ((k _).2 fun j => by
      have a : φ ∘ h = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => φ (2 * v i * m l) := by
        rw [e1, u1, ad_sum, sum_mulVec, Finset.smul_sum]
        refine (map_sum (φ.compLeft _) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
        rw [ad_smul, smul_mulVec, smul_smul, ← mulVec_smul, ad_rat_cast_real]
        exact functional_comp_realMatrix_mulVec φ _ _
      rw [← a, ad_mul_vec_antisymm, ← functional_comp_ad_mulVec, mem_eigenspace_iff3.1 (hMem j), one_smul]
      exact congrArg _ (funext fun i => LinearMap.congr_fun e _))
  rw [k] at hTraceBounds
  have : K.smallCols ℚ (hcLe3 s.1) z 29 := ⟨fun q => AlgebraicHeight.alg_bound_mono (topGram q.1) Setup6.A_comp_eq_add.le⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ i, ad D.L ℚ (u i) *ᵥ fun l => z (i, l) := ⟨_, rfl⟩
  have : K.smallCols ℚ (hcLe3 s.1) X 39 := ⟨hX ▸ K.degreeBlock (hcLe3 s.1) 39⟩
  obtain ⟨π, a, b, c⟩ := exists_rational_eigenprojections t (X := X) (by
    rw [hX, show countable_algebraicClosure_rat _ = _ from map_sum ((Algebra.linearMap ℚ ℝ).compLeft _) _ _]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, hMem i, _, (ad_cast_mulVec_cast _ _).symm⟩) fun y m => by
      obtain ⟨v, rfl⟩ := (g.2 y).1 ((W y).1 m)
      rw [u1, mulVec_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul, ad_cast_mulVec_cast, ad_mul_vec_antisymm, hX, hTraceBounds, neg_neg]
  have : ∀ i, K.smallCols ℚ (hcLe3 s.1) (auxNode i) 9 := fun i => ⟨by unfold auxNode; exact K.degreeBlock (hcLe3 s.1) 9⟩
  have d : PointedDifferentialAlgebra (A 55 R) fun E : Fin 5 → SquareMatrix D.n ℝ => ∑ i, E i = 1 ∧ ∀ i, ad D.L ℝ (countable_algebraicClosure_rat X) * E i = (auxNode i : ℝ) • E i := predicate_bound_at_level (hcLe3 s.1) 55
  replace d := ((real_bounded_witness (Setup6.hundred_le_lam s.1) (le_affineLineGrading_of_le (hcLe3 s.1) _ 55) d ((a _).2 rfl)).2
    (Set.Subsingleton.countable fun _ p _ q => ((a _).1 p).trans ((a _).1 q).symm)).1
  exact ⟨π, fun i p q => embed2 (d (i, p, q, ())), fun y m => b y ((W _).2 m), c⟩

end PureShimuraBounds2.ValuationMatrixBounds.BoundedEquationFamily
