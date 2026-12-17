/- Reading edition
Shows that pair degrees, evaluation maps, target polynomials and vanishing orders are
compatible with the embedding into an algebraic closure, and describes the three marked
projective points and their indexing.
-/

module
public import P.Zeta.R.RationalMapPullbackOfFiltrations
public import P.Zeta.P.ProjectiveNodeLevels

@[expose] public section

open Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.TransportedFamily.LineLawOnPrimitiveLifts

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.LocalModels AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.WeightedSupport2 ZetaTheory.Filter

section Closure

variable {p : ℕ} [Fact p.Prime]

theorem pairDegree_map_closure (f g : (ZMod p)[X]) :
    pairDegree (f.map (algebraMap (ZMod p) (PrimeFieldClosure p))) (g.map (algebraMap (ZMod p) (PrimeFieldClosure p))) = pairDegree f g := by
  simp only [pairDegree, Polynomial.natDegree_map]

theorem projective_ratio_map (a b : ZMod p) :
    projectiveRatio (algebraMap (ZMod p) (PrimeFieldClosure p) a) (algebraMap (ZMod p) (PrimeFieldClosure p) b) = embed2 (K := PrimeFieldClosure p) p (projectiveRatio a b) := by
  unfold projectiveRatio
  by_cases ha : a = 0
  · simp [ha, embed2]
  · have ha' : algebraMap (ZMod p) (PrimeFieldClosure p) a ≠ 0 := (_root_.map_ne_zero _).mpr ha
    simp [ha, ha', embed2, map_div₀]

theorem projective_embedding_infty : embed2 (K := PrimeFieldClosure p) p (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [embed2]

theorem prime_field_projective_embedding_coe (v : ZMod p) :
    embed2 (K := PrimeFieldClosure p) p (v : OnePoint (ZMod p)) = ((algebraMap (ZMod p) (PrimeFieldClosure p) v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
  simp [embed2]

theorem eval_projectiveEmbedding_comm (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    projectiveMapOverClosure f g (embed2 (K := PrimeFieldClosure p) p x) = embed2 (K := PrimeFieldClosure p) p (projectivePairEval f g x) := by
  unfold projectiveMapOverClosure liftPoly12
  cases x with
  | infty =>
    rw [projective_embedding_infty]
    simp only [projectivePairEval, OnePoint.elim_infty, pairDegree_map_closure, Polynomial.coeff_map]
    exact projective_ratio_map _ _
  | coe v =>
    rw [prime_field_projective_embedding_coe]
    simp only [projectivePairEval, OnePoint.elim_some, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    exact projective_ratio_map _ _

theorem targetPolynomial_map_embedding (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    targetPolynomial (embed2 (K := PrimeFieldClosure p) p x) (f.map (algebraMap (ZMod p) (PrimeFieldClosure p))) (g.map (algebraMap (ZMod p) (PrimeFieldClosure p))) =
      (targetPolynomial x f g).map (algebraMap (ZMod p) (PrimeFieldClosure p)) := by
  cases x with
  | infty =>
    rw [projective_embedding_infty]
    simp only [targetPolynomial, OnePoint.elim_infty]
  | coe v =>
    rw [prime_field_projective_embedding_coe]
    simp only [targetPolynomial, OnePoint.elim_some, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C]

theorem vanishingOrder_map_embedding (D : ℕ) (q : (ZMod p)[X]) (x : OnePoint (ZMod p)) :
    projectiveVanishingOrder (embed2 (K := PrimeFieldClosure p) p x) D (q.map (algebraMap (ZMod p) (PrimeFieldClosure p))) = projectiveVanishingOrder x D q := by
  cases x with
  | infty =>
    rw [projective_embedding_infty]
    simp only [projectiveVanishingOrder, OnePoint.elim_infty, Polynomial.natDegree_map]
  | coe v =>
    rw [prime_field_projective_embedding_coe]
    simp only [projectiveVanishingOrder, OnePoint.elim_some]
    exact (Polynomial.eq_rootMultiplicity_map (algebraMap (ZMod p) (PrimeFieldClosure p)).injective v).symm

theorem fixed_point_map_embedding (f g : (ZMod p)[X]) (x : OnePoint (ZMod p)) (hx : projectivePairEval f g x = x) :
    projectiveMapOverClosure f g (embed2 (K := PrimeFieldClosure p) p x) = embed2 (K := PrimeFieldClosure p) p x ∧
      ramificationOrder f g (embed2 (K := PrimeFieldClosure p) p x) = projectiveVanishingOrder x (pairDegree f g) (targetPolynomial x f g) := by
  have h1 := eval_projectiveEmbedding_comm f g x
  rw [hx] at h1
  refine ⟨h1, ?_⟩
  unfold ramificationOrder
  rw [h1]
  exact (congrArg (projectiveVanishingOrder (embed2 (K := PrimeFieldClosure p) p x) (pairDegree f g)) (targetPolynomial_map_embedding f g x)).trans (vanishingOrder_map_embedding _ _ x)

end Closure

section Identity

variable {k : Type} [Field k]

theorem pairDegree_one_X : pairDegree (1 : k[X]) X = 1 := by
  simp [pairDegree]

theorem projectivePairEval_one_X (x : OnePoint k) : projectivePairEval (1 : k[X]) X x = x := by
  cases x with
  | infty => simp [projectivePairEval, pairDegree_one_X, projectiveRatio, Polynomial.coeff_one]
  | coe v => simp [projectivePairEval, projectiveRatio]

theorem vanishingOrder_target_one_X (x : OnePoint k) : projectiveVanishingOrder x 1 (targetPolynomial x (1 : k[X]) X) = 1 := by
  cases x with
  | infty => simp [projectiveVanishingOrder, targetPolynomial]
  | coe v => simp [projectiveVanishingOrder, targetPolynomial, Polynomial.rootMultiplicity_X_sub_C_self]

end Identity

section Branching

variable {p : ℕ} [Fact p.Prime]

theorem marked_points_injective : Function.Injective fun v : Fin 3 => IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v) := by
  intro i j h
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  fin_cases i <;> fin_cases j <;> simp [IntegralProjectivePoint.weightLevelSet, nodeOfIndex2] at h ⊢
  all_goals first | exact h1 (by linear_combination h) | exact h1 (by linear_combination -h)

theorem markedIndex_of_point (v : Fin 3) : nodeIndex p (IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v)) = v := by
  have hinj := marked_points_injective (p := p)
  unfold nodeIndex
  split_ifs with h0 h1
  · exact (hinj h0).symm
  · exact (hinj h1).symm
  · fin_cases v
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl

theorem sum_marked_points {β : Type*} [AddCommMonoid β] (f : Fin 3 → β) :
    ∑ x ∈ nodeLevels p, f (nodeIndex p x) = ∑ v, f v := by
  classical
  unfold nodeLevels
  rw [Finset.sum_image (fun a _ b _ h => marked_points_injective h)]
  exact Finset.sum_congr rfl fun v _ => by rw [markedIndex_of_point]

theorem card_marked_points : (nodeLevels p).card = 3 := by
  classical
  unfold nodeLevels
  rw [Finset.card_image_of_injective _ marked_points_injective]
  simp

theorem point_of_markedIndex {x : OnePoint (ZMod p)} (hx : x ∈ nodeLevels p) : IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 (nodeIndex p x)) = x := by
  classical
  unfold nodeLevels at hx
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
  rw [markedIndex_of_point]

theorem marked_point_mem (v : Fin 3) : IntegralProjectivePoint.weightLevelSet p (nodeOfIndex2 v) ∈ nodeLevels p := by
  classical
  unfold nodeLevels
  exact Finset.mem_image.2 ⟨v, Finset.mem_univ _, rfl⟩

theorem exists_preimage3 (x : OnePoint (ZMod p)) : ∃ t : IntegralProjectivePoint, IntegralProjectivePoint.weightLevelSet p t = x := by
  cases x with
  | infty => exact ⟨none, rfl⟩
  | coe k =>
    refine ⟨some ((k.val : ℕ) : ℤ), ?_⟩
    show ((((k.val : ℕ) : ℤ) : ZMod p) : OnePoint (ZMod p)) = (k : OnePoint (ZMod p))
    simp

end Branching

end ZetaTheory.Filter.TransportedFamily.LineLawOnPrimitiveLifts
