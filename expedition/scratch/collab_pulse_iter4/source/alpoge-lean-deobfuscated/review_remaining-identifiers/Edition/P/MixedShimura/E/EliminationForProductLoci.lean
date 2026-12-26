/- Reading edition
Gives the product coordinate formula and an elimination lemma producing a bounded nonzero
polynomial vanishing on normalized coordinates of tuples whose product lies in a given cut
out set.
-/

import P.MixedShimura.S.SpecializationOfIntegerRelations

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.periodMatrix3
open Siegel2 Matrix MvPolynomial ZilberPink3
open GrowthBounds (ScaleAtLeast65536 E IsCutOutByHomogeneousEquations CoordDual Le le_E_succ_of_Le le_E_one_of_Le le_E E_mono_index E_comp)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

attribute [local irreducible] MixedShimura2.co GrowthBounds.E
variable (hRelation3 : BoundedRelationPrimeExtension) (hStepAux5 : F.GenericPointOverCountable) (p1 : FrobeniusProjectiveFiltration.hMulBound6) {j M M' R v : ℕ} (hRBound19 : GrowthBounds.ScaleAtLeast65536 R) (hM : 0 < M') (blockSumEmbedding : ThetaFamilyStructure g r M' (admissibleFamilies g M'))
  (eq : hasEliminationPolynomials g r M' R) (c0 : 8 * M' ^ 2 ≤ R) {π : Fin j → PreservesUpper (g * j) (r * j) M' → PreservesUpper g r M'}
  (hπ : ∀ p : Fin j → CoordinateFamily (g + r), (∀ i, p i ∈ siegelBlockMatrices g r) →
    shiftedVertexProduct j p ∈ siegelBlockMatrices (g * j) (r * j) ∧ ∀ k, co M' (shiftedVertexProduct j p) k = ∏ i, co M' (p i) (π i k))
  {ι : PreservesUpper g r M → PreservesUpper g r M'} (hι : ∀ T k, co M T k = co M' T (ι k)) {c₀ : PreservesUpper g r M} {I : Fin v → PreservesUpper g r M}
include hπ in
theorem coord_product_eq_smul_prod2 {p : Fin j → CoordinateFamily (g + r)} {c : PreservesUpper g r M'} (hp : ∀ i, p i ∈ siegelBlockMatrices g r ∧ co M' (p i) c ≠ 0) :
    co M' (shiftedVertexProduct j p) = (∏ i, co M' (p i) c) • fun k => ∏ i, F.embed2 (co M') c (p i) (π i k) := funext fun k => by
  rw [(hπ p fun i => (hp i).1).2, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (hp i).2).symm
theorem bounded_of_perm_expansion (p1 : FrobeniusProjectiveFiltration.hMulBound6) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {Z : ℕ} (h : HasPermutationExpansion f Z (2 ^ Z)) : BoundedWittIndex Z f :=
  ⟨(p1 σ f _ _ h).1, fun m => by exact_mod_cast (p1 σ f _ _ h).2 m⟩
include hRelation3 hStepAux5 p1 hRBound19 hM blockSumEmbedding eq c0 hπ hι
theorem elim {δ R₀ : ℕ} {V : Set (CoordinateFamily (g + r))} {W : Set (CoordinateFamily (g * j + r * j))} (hVDef4 : IsCutOutByHomogeneousEquations (siegelBlockMatrices g r) (co M) Set.univ δ V)
    (hWDef3 : IsCutOutByHomogeneousEquations (siegelBlockMatrices (g * j) (r * j)) (co M') Set.univ δ W) (b1 : δ + 1 ≤ R₀) (b2 : (δ + 1) ^ Fintype.card (PreservesUpper g r M) ≤ R₀)
    (hPowLeR : (δ + 1) ^ Fintype.card (PreservesUpper (g * j) (r * j) M') ≤ R₀) (c1 : R₀ * R₀ + R₀ * R₀ + j * v ≤ R)
    (c2 : j * Fintype.card (PreservesUpper g r M') + 1 ≤ R) (finiteness_branch_of_auxiliary_results : (j + 1) * R₀ ≤ R) (K : Subfield ℂ) [Countable K] [IsAlgClosed K]
    (hAvoid9 : ∀ p : Fin j → CoordinateFamily (g + r), (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → shiftedVertexProduct j p ∈ W →
      ¬ AlgebraicIndependent K fun x : Fin j × Fin v => F.embed2 (co M) c₀ (p x.1) (I x.2)) :
    ∃ Φ, (ProductDatumExists ((2 ^ E 2 R + 2 ^ E 2 R + 1) ^ (E 2 R + 1) ^ R * E 2 R) Φ ∧ ∃ y, Φ y ≠ 0) ∧ ∀ p : Fin j → CoordinateFamily (g + r),
      (∀ i, p i ∈ V ∧ co M (p i) c₀ ≠ 0) → shiftedVertexProduct j p ∈ W → Φ (fun x : Fin j × Fin v => F.embed2 (co M) c₀ (p x.1) (I x.2)) = 0 := by
  classical
  have hCoordEq : ∀ T k, F.embed2 (co M) c₀ T k = F.embed2 (co M') (ι c₀) T (ι k) := fun T k => by simp only [F.embed2, hι]
  have sV : V ⊆ siegelBlockMatrices g r := by obtain ⟨_, -, rfl⟩ := hVDef4; exact fun _ h => h.1
  obtain ⟨μ, m1, n, e, a, 𝒢, g1, g2⟩ := exists_int_equations_of_cut_out hVDef4 b1 b2
  obtain ⟨μ', hMu, n', e', a', 𝒢', hDeriv, hRel⟩ := exists_int_equations_of_cut_out hWDef3 b1 hPowLeR
  have cd : Fintype.card ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) ≤ R := by simp; omega
  obtain ⟨s, s1, s2⟩ := finite_bounded_int_polys ((Fin μ ⊕ Fin μ') ⊕ Fin j × Fin v) (E 2 R)
  obtain ⟨⟨P, x1, hP⟩, hUniq⟩ := boundedDegree_prod_nonzero (d := E 2 R)
    (s.filter fun f => BoundedWittIndex (E 2 R) f ∧ ∃ y, aeval (Sum.elim (Sum.elim a a') y) f ≠ 0)
    (f := fun f y => aeval (Sum.elim (Sum.elim a a') y) f) fun f h => ⟨by
      convert boundedDegree_of_partial_subst (Finset.mem_filter.1 h).2.1.1 (Sum.map (Sum.elim a a') id) using 4 with y k
      ext k; cases k <;> rfl, (Finset.mem_filter.1 h).2.2⟩
  refine ⟨_, ⟨⟨P, x1.trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (s1.trans
    (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by positivity) cd))))), hP⟩, hUniq⟩, fun p hp hW => ?_⟩
  have hp' : ∀ i, p i ∈ siegelBlockMatrices g r ∧ co M' (p i) (ι c₀) ≠ 0 := fun i => ⟨sV (hp i).1, hι _ _ ▸ (hp i).2⟩
  have hRLe : R₀ ≤ R := le_trans (by nlinarith) finiteness_branch_of_auxiliary_results
  have pr : ∀ {q : Fin j → CoordinateFamily (g + r)}, (∀ i, q i ∈ siegelBlockMatrices g r ∧ co M' (q i) (ι c₀) ≠ 0) →
      NonzeroScalarProportional (co M' (shiftedVertexProduct j q)) fun k => ∏ i, F.embed2 (co M') (ι c₀) (q i) (π i k) := fun {q} h =>
    have := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => (h i).2
    ⟨_, inv_ne_zero this, by rw [coord_product_eq_smul_prod2 hπ h, smul_smul, inv_mul_cancel₀ this, one_smul]⟩
  rcases exists_lift_preserving_relations hRelation3 hStepAux5 hRBound19 hM blockSumEmbedding eq c0 (β := Empty) cd (by simpa using c2) K (ι c₀) (Sum.elim a a')
    (fun x : Fin j × Fin v => F.embed2 (co M) c₀ (p x.1) (I x.2)) Empty.elim hp' with ⟨F, f1, f2, hEval32⟩ | ⟨y, b', p', h1, h2, h3, -⟩
  · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨s2 F (bounded_of_perm_expansion p1 f1), bounded_of_perm_expansion p1 f1, hEval32⟩) f2
  have n0 : ∀ i, co M (p' i) c₀ ≠ 0 := fun i => hι _ _ ▸ (h2 i).2
  refine absurd ?_ (hAvoid9 p' (fun i => ⟨(g2 _ (h2 i).1 _ (proportional_normalized_coords _ (n0 i))).2 fun F hF => ?_, n0 i⟩)
    ((hRel _ (hπ p' fun i => (h2 i).1).1 _ (pr h2)).2 fun F hF => ?_))
  · refine Eq.subst (motive := fun y : Fin j × Fin v → ℂ => AlgebraicIndependent K y) (funext fun x => ?_) h1
    have key := (h3 _ (HasBoundedIntegerCoefficients.sub2 ((IsUnitHeightPolyFun.coord3 (Sum.inl (Sum.inr x))).mono (by omega))
      ((IsUnitHeightPolyFun.coord3 (Sum.inr (Sum.inr (x.1, ι (I x.2))))).mono (by omega)) (by omega)))
    simp only [intStep, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact (sub_eq_zero.1 (key (sub_eq_zero.2 (hCoordEq _ _)))).trans (hCoordEq _ _).symm
  · have := (g2 _ (hp' i).1 _ (proportional_normalized_coords _ (hp i).2)).1 (hp i).1 F hF
    simp only [hCoordEq] at this ⊢
    have key := h3 _ (HasBoundedIntegerCoefficients.comp (d := 1) (g1 F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inl l))))
      fun l => x (Sum.inr (Sum.inr (i, ι (e l))))) (fun k => by cases k <;> exact IsUnitHeightPolyFun.coord3 _) (by omega) hRLe)
    simp only [intStep, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key this
  · have key := h3 _ (HasBoundedIntegerCoefficients.comp (d := j + 1) (hDeriv F hF) (e := fun x => Sum.elim (fun l => x (Sum.inl (Sum.inl (Sum.inr l))))
      fun l => ∏ i, x (Sum.inr (Sum.inr (i, π i (e' l))))) (fun k => by
        cases k
        exacts [(IsUnitHeightPolyFun.coord3 _).mono (by omega), (IsUnitHeightPolyFun.abelianProd _ fun _ => IsUnitHeightPolyFun.coord3 _).mono (by simp)]) finiteness_branch_of_auxiliary_results hRLe)
    simp only [intStep, Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none] at key
    exact key ((hRel _ (hπ p fun i => (hp' i).1).1 _ (pr hp')).1 hW F hF)
end MixedShimura2.periodMatrix3
