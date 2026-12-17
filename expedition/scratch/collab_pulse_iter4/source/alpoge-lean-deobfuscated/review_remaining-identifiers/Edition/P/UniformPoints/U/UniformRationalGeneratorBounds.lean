/- Reading edition
Combines slope, relation and representation hypotheses to bound the number of field
generators and the degrees of rational expressions for their images under every embedding.
-/

import P.UniformPoints.A.AutomorphicZilberPinkAssembly
import P.AdditionalResults.R.RestrictedValuationsAndAlgebraicity
import P.AdditionalResults.T.TowerTransitivityReduction
import P.UniformPoints.F.FiniteGenerationAndSpanBounds
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.BoundedFieldRepresentations
open GT UniformBounds2.BoundedFieldRepresentations
open IntermediateField (adjoin adjoin_le_iff)
open Set (range range_subset_iff)
open MvPolynomial (aeval eval)

theorem exists_uniform_bounded_rational_presentation (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (computability3 : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) (rel : UniformPoints2.ComputableRelationDegreeForRatios) (sections_in_bounded_span : UniformPoints2.sectionsInBoundedSpan) (bounded_field_representations : UniformPoints2.largeWeightRatiosGenerate) : SmoothHypersurfaces2.Vojta.HasComputableWitness fun σ C => σ ≤ C ∧ UniformBounds2.ForAllAlgClosedCharZero fun k _ =>
    ∀ (L W : Type) [Field L] [Field W] [Algebra k L] [Algebra k W], ∀ N ≤ σ, ∀ (X : Set (Fin N → k)) (ξ : Fin N → L), UniformBounds2.GeneralPosition2.CutOutInWeight2 σ X →
      (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (range ξ) = ⊤ → recursiveStep σ k W → Nonempty (W →ₐ[k] L) →
      ∃ w : Fin C → W, adjoin k (range w) = ⊤ ∧ ∀ j : W →ₐ[k] L, ∃ (a : Fin C → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k),
        (∀ i, (a i).totalDegree ≤ C) ∧ b.totalDegree ≤ C ∧ ∀ i, j (w i) = aeval ξ (a i) / aeval ξ b := by
  obtain ⟨r, cr, hr⟩ := rel
  obtain ⟨u, huComputable, hu⟩ := sections_in_bounded_span
  have ci : Computable fun σ : ℕ => σ := Computable.id
  have cn : ∀ c : ℕ, Computable fun _ : ℕ => c := fun c => Computable.const c
  obtain ⟨ω, hOmegaComputable, hω⟩ : ∃ ω : ℕ → ℕ, Computable ω ∧ ∀ σ, (σ + 2) * (σ + 1) ^ 2 ≤ ω σ :=
    ⟨_, ((computability3 _ _).2 ((computability3 _ _).2 ci (cn 2)).1 ((computability3 _ _).2 ((computability3 _ _).2 ci (cn 1)).1 (cn 2)).2.2.1).2.1, fun _ => le_rfl⟩
  obtain ⟨c, cc, hc⟩ : ∃ c : ℕ → ℕ, Computable c ∧ ∀ σ, c σ = u (σ + ω σ + r σ) :=
    ⟨_, huComputable.comp ((computability3 _ _).2 ((computability3 _ _).2 ci hOmegaComputable).1 cr).1, fun _ => rfl⟩
  obtain ⟨C, hComputable21, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, σ ≤ C σ ∧ c σ ≤ C σ ∧ (c σ + 1) ^ σ ≤ C σ :=
    ⟨_, ((computability3 _ _).2 ((computability3 _ _).2 ci cc).1 ((computability3 _ _).2 ((computability3 _ _).2 cc (cn 1)).1 ci).2.2.1).1, fun _ =>
      ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _), (Nat.le_add_left _ _).trans (Nat.le_add_right _ _), Nat.le_add_left _ _⟩⟩
  refine ⟨C, hComputable21, fun σ => ⟨(hC σ).1, ?_⟩⟩
  rintro k _ _ _ L W _ _ _ _ N hN X ξ cut gp htPos2 ⟨n, z, D, m, g, tb, hDerivDelta3, m0, hDegLe75, hBoundAux, r1, r2⟩ ⟨j₀⟩
  have hu' := hu (σ + ω σ + r σ) N (by omega) (ω σ) (by omega)
  rw [← hc] at hu'
  obtain ⟨a, a1, a2⟩ : ∃ a : Fin σ → MvPolynomial (Fin N) k, (∀ i, (a i).totalDegree ≤ σ) ∧ ∀ i, ∃ l, a l = MvPolynomial.X i :=
    ⟨fun i => if h : i.1 < N then MvPolynomial.X ⟨i, h⟩ else 0, fun i => by
      beta_reduce
      split_ifs
      · rw [MvPolynomial.totalDegree_X]; exact i.pos
      · simp, fun i => ⟨⟨i, i.2.trans_le hN⟩, dite_eq_left i.2⟩⟩
  have hRApplied := hr σ k N hN X L ξ a 1 cut gp a1 (by simp)
  have sl : UniformBounds2.toFamily2 k ξ ≤ Submodule.span k (range fun i => aeval ξ (a i) / aeval ξ (1 : MvPolynomial (Fin N) k)) :=
    Submodule.span_mono (range_subset_iff.2 fun i => by
      obtain ⟨l, hl⟩ := a2 i
      exact ⟨l, by simp [hl]⟩)
  have key : ∀ j : W →ₐ[k] L, (n ≤ N ∧ UniformBounds2.FinitelyGeneratedExtension k W) ∧ ∃ d ≠ (0 : L), ∀ g ∈ UniformBounds2.inWidth D (ω σ),
      ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ c σ ∧ aeval ξ P = d * j g := fun j => by
    letI : Algebra W L := j.toRingHom.toAlgebra
    haveI : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨nN, ι, _, _, y, E, φ, hBounds29, symplecticForm, hFormProp, h⟩ := pull hDualDerivations (fun O o => UniformBounds2.TowerTransitivityReduction.integral_or_comap_isDVR O o _) ξ htPos2 tb hDerivDelta3
    have cd : Fintype.card ι ≤ N := by
      choose f hf using fun s => symplecticForm (Set.mem_range_self s)
      have := Fintype.card_le_of_injective f fun a b h => hBounds29.tb.1.injective (by rw [← hf, ← hf, h])
      rwa [Fintype.card_fin] at this
    obtain ⟨d, d0, hd⟩ := hu' k L hBounds29.fg ι y E hBounds29 ξ symplecticForm htPos2 fun θ hθ => opt hBounds29.tb θ fun s e hSE => by
      have ce := Fintype.card_congr e
      rw [Fintype.card_fin, Fintype.card_option] at ce
      obtain ⟨A, hACard, hLe44, hTagCapacity⟩ := hRApplied s (by rw [Fintype.card_fin]; omega) _ (fun i => sl (by
        show Option.elim (e i) θ y ∈ _
        rcases e i with _ | s
        · exact hθ
        · exact Submodule.subset_span (symplecticForm ⟨s, rfl⟩))) hSE
      exact ⟨A, hACard, hLe44.trans (Nat.le_add_left _ _), hTagCapacity⟩
    refine ⟨⟨nN, fg_of_finite_algebraic_closure (K := L) tb (UniformBounds2.TowerTransitivityReduction.finite_algebraicClosure_of_fg (fg_top_of_fg_over_base _ hBounds29.fg))⟩, d * φ ^ ω σ, mul_ne_zero d0 (pow_ne_zero _ hFormProp), fun g hg => ?_⟩
    obtain ⟨P, p, q⟩ := point_bound_of_tuples_and_lattice ξ _ _ (hd _ (h _ g (regular_of_tagged_index_one (UniformBounds2.mem_weightedDerivationSpace_iff.1 hg))))
    exact ⟨P, p, q.trans (mul_assoc _ _ _).symm⟩
  obtain ⟨⟨nN, fg⟩, d₀, d0, h0⟩ := key j₀
  have hBounds29 : UniformBounds2.TranscendenceBasisWithDualDerivations z D := ⟨fg, tb, fun a b => congrFun (congrFun hDerivDelta3 a) b⟩
  have gen := bounded_field_representations k W fg (Fin n) z D hBounds29 interp m m0 ⟨Fin n, inferInstance, _, z, D, hBounds29, g, hBoundAux, tagged_of_regular_mul_coordinates r1 r2⟩ (ω σ) (by
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)).trans (hω σ))
  obtain ⟨f1, f2⟩ := finite_and_finrank_le_of_bounded_aeval _ j₀ d0 h0
  obtain ⟨s, g₀, hs, hg, slotDegree⟩ := exists_generators_with_common_denominator (UniformBounds2.inWidth D (ω σ)) (f2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) hN).trans (hC σ).2.2)) gen
  refine ⟨_, slotDegree, fun j => ?_⟩
  obtain ⟨-, d, d1, h⟩ := key j
  choose P p1 p2 using h
  refine ⟨fun i => P _ (hs i), P _ hg, fun i => (p1 _ _).trans (hC σ).2.1, (p1 _ _).trans (hC σ).2.1, fun i => ?_⟩
  beta_reduce
  rw [p2, p2, mul_div_mul_left _ _ d1, map_div₀]

theorem uniform_rational_generator_bound (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (computability3 : SmoothHypersurfaces2.Vojta.ArithmeticComputability2) (rel : UniformPoints2.ComputableRelationDegreeForRatios) (sections_in_bounded_span : UniformPoints2.sectionsInBoundedSpan) (bounded_field_representations : UniformPoints2.largeWeightRatiosGenerate) : UniformPoints2.rightInvertibleDominates := by
  obtain ⟨C, hComputable21, h⟩ := exists_uniform_bounded_rational_presentation hDualDerivations computability3 rel sections_in_bounded_span bounded_field_representations
  refine ⟨C, hComputable21, fun σ => ?_⟩
  rintro k _ _ _ N hN X cut ⟨L, _, _, ξ, W, gp, le, ne, lv⟩
  obtain ⟨K, hKFinite, htPos2, ev⟩ := exists_intermediateField_lift (k := k) ξ
  have le' : W ≤ K := le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => by
    rw [← MvPolynomial.aeval_X (R := k) ξ i, ← ev]
    exact Subtype.property _))
  have hVanishingIff : ∀ P, aeval hKFinite P = 0 ↔ ∀ x ∈ X, eval x P = 0 := fun P => by
    rw [← gp, ← ev]
    exact Subtype.ext_iff
  obtain ⟨w, slotDegree, hw⟩ := (h σ).2 k K W N hN X hKFinite cut hVanishingIff htPos2 lv ⟨IntermediateField.inclusion le'⟩
  obtain ⟨a, b, a1, hLe44, e⟩ := hw (IntermediateField.inclusion le')
  obtain ⟨n, z, D, m, g, tb, hDerivDelta3, m0, hDegLe75, r⟩ := lv
  refine ⟨L, _, _, ξ, a, b, W, gp, a1, hLe44, ?_, ne, n, z, D, m, g, tb, hDerivDelta3, m0, hDegLe75.trans (h σ).1, r⟩
  have q := congrArg IntermediateField.lift slotDegree
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp] at q
  refine q.symm.trans (congrArg (fun x => adjoin k (range x)) (funext fun i => ?_))
  rw [← ev, ← ev]
  exact congrArg Subtype.val (e i)
end UniformPoints2.BoundedFieldRepresentations
