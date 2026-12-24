/- Reading edition
Constructs the smallest closed irreducible set containing a holomorphic disc with its
transcendence bound, finds admissible Lie algebras above a given one, and assembles the
curve atypicality statement.
-/

import P.MixedShimura.H.HolomorphicDiscsInSpecialLoci

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

namespace N
theorem exists_zariski_closure_of_disc (G : GeometricAndArithmeticHypotheses) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : F.ImportedModel X θ 𝒯)
    {T : ℂ → A} (finiteness_branch_of_auxiliary_results : IsHolomorphicAtIdentity fun t => θ (T t)) {i₀ : κ} (h1 : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ X ∧ θ (T t) i₀ ≠ 0) : ∃ W,
      F.Subvariety2 X (F.coordForm θ) W ∧ T 0 ∈ W ∧ (∀ V, F.Closed2 X (F.coordForm θ) V → (∀ t ∈ ball (0 : ℂ) 1, T t ∈ V) → W ⊆ V) ∧
        HasTranscendenceDegreeAtMost (F.dim X (F.coordForm θ) W) fun t => F.embed2 θ i₀ (T t) := by
  have z0 := mem_ball_self (x := (0 : ℂ)) one_pos
  obtain ⟨hImageBound, hImageExtra⟩ := G.f.hAnticommutators _ _ _ θ 𝒯 m
  have hW := hImageBound (T '' ball 0 1) (Set.image_subset_iff.2 fun t h => (h1 t h).1) ⟨_, 0, z0, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, P', -, -, rfl⟩ h
    simp only [Set.forall_mem_image] at h ⊢
    exact (analytic_on_nhd_eval finiteness_branch_of_auxiliary_results P).eq_zero_or_eq_zero_of_mul_eq_zero (analytic_on_nhd_eval finiteness_branch_of_auxiliary_results P') h (convex_ball _ _).isPreconnected)
  have hWidthBound : ∀ t ∈ ball (0 : ℂ) 1, T t ∈ {τ ∈ X | ∀ f ∈ F.coordForm θ, (∀ y ∈ T '' ball 0 1, f y = 0) → f τ = 0} :=
    fun t h => ⟨(h1 t h).1, fun f _ h' => h' _ ⟨t, h, rfl⟩⟩
  refine ⟨_, hW, hWidthBound 0 z0, ?_, fun j => ?_⟩
  · rintro _ ⟨𝓕, h1, rfl⟩ h τ hτ
    exact ⟨hτ.1, fun f hf => hτ.2 f (h1 hf) (Set.forall_mem_image.2 fun t ht => (h t ht).2 f hf)⟩
  by_contra h
  refine Nat.not_succ_le_self _ ((((G.f.hAdjointPairs _ _ ((hImageExtra i₀).1 _ hW ⟨_, hWidthBound 0 z0, (h1 0 z0).2⟩).1).1 _).2 ⟨j, fun R hR =>
    by_contra fun h0 => h ⟨R, h0, fun t ht => ?_⟩⟩).trans_eq ((G.f.hFieldInput _ _ _ θ 𝒯 m).2 _ i₀ hW ⟨_, hWidthBound 0 z0, (h1 0 z0).2⟩).symm)
  have := hR _ ⟨_, ⟨hWidthBound t ht, (h1 t ht).2⟩, rfl⟩
  rwa [aeval_rename] at this
theorem exists_admissible_above (l : auxiliaryForms) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm) {𝔩 : Lie (g + r)} {p : CoordinateFamily (g + r)} (a1 : TorsionMatrixCompatibility 𝔩 p) :
    ∃ 𝔥, IsAdmissibleExtension 𝔥 p ∧ modular_uniform_below_budget g 𝔲 ≤ 𝔥 ∧ 𝔩 ≤ 𝔥 ∧ hFinMod 𝔥 p + hFinMod (𝔩 ⊓ specialHull 𝔲 p) p ≤ hFinMod 𝔩 p + hFinMod (specialHull 𝔲 p) p := by
  obtain ⟨m1, hmProp, -⟩ := ((l.hMatrixInput g r).2.2 _ a1.1).2.2.2.2.2 𝔲 hu
  have hPartition := ((l.hPartitionInput g r _ _ a1).2.2.2.1 _ (m1.left_combined_of_linear_input l)).1
  have hPartAux := fun 𝔨 (h : TorsionMatrixCompatibility 𝔨 p) => ((l.hPartitionInput g r _ _ hmProp).2.2.2.1 _ h).2.2.2.2 (le_normalizer_of_block_condition l 𝔲 h.2.1)
  obtain ⟨hStep, hStepAux⟩ := hPartAux _ a1
  obtain ⟨hMemPow, hSecondBound⟩ := ((l.hPartitionInput g r _ _ hStep).2.2.2.1 _ (m1.left_combined_of_linear_input l)).2.2.2.2 (sup_le
    ((((l.hMatrixInput g r).2.2 _ a1.1).2.2.2.1 _ hStep.2.1).1 hStep) (le_sup_left.trans (LieSubalgebra.le_normalizer _)))
  have n1 := (hPartAux _ hPartition).2
  have neg_one_zpow_mul_self3 := locus_dim_mono (inf_le_inf_left (modular_uniform_below_budget g 𝔲) (inf_le_left (a := 𝔩) (b := specialHull 𝔲 p))) p
  have hSubLe7 := locus_dim_mono (show modular_uniform_below_budget g 𝔲 ⊔ 𝔩 ⊓ specialHull 𝔲 p ≤ (modular_uniform_below_budget g 𝔲 ⊔ 𝔩) ⊓ specialHull 𝔲 p from
    le_inf (sup_le_sup_left inf_le_left _) (sup_le le_sup_right inf_le_right)) p
  exact ⟨_, m1.up le_sup_right hMemPow.2.1, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, by omega⟩
theorem shrink_curve_to_eventual (l : auxiliaryForms) {T₁ : ℂ → CoordinateFamily (g + r)} (h : IsAdmissibleDisc2 T₁) {P : CoordinateFamily (g + r) → Prop} (hP : ∀ᶠ t in 𝓝 0, P (T₁ t))
    (hn : ∃ t ∈ ball (0 : ℂ) 1, T₁ t ≠ T₁ 0) : ∃ T : ℂ → CoordinateFamily (g + r), IsAdmissibleDisc2 T ∧ T₁ 0 = T 0 ∧ (∀ t ∈ ball (0 : ℂ) 1, P (T t)) ∧
      (∃ t ∈ ball (0 : ℂ) 1, T t ≠ T 0) ∧ (∀ a, HasTranscendenceDegreeAtMost a (partitionEntropy T₁) → HasTranscendenceDegreeAtMost a (partitionEntropy T)) ∧ ∀ 𝔩 p, TorsionMatrixCompatibility 𝔩 p →
        (∀ t ∈ ball (0 : ℂ) 1, T t ∈ lieLocus 𝔩 p) → ∀ t ∈ ball (0 : ℂ) 1, T₁ t ∈ lieLocus 𝔩 p := by
  obtain ⟨ρ, r1, r2⟩ := exists_rescaling_unit_ball_of_eventually hP
  refine ⟨fun t => T₁ (ρ * t), ⟨comp_mul_left2 h.1 fun t h => (r1 t h).2, fun t a => h.2 _ (r1 t a).2⟩, by simp, fun t a => (r1 t a).1,
    ?_, fun a b j => (b j).imp fun P c => ⟨c.1, fun t ht => c.2 _ (r1 t ht).2⟩, fun 𝔩 p a b =>
      disc_in_special_of_eventually l h a (r2 (T₁ · ∈ lieLocus 𝔩 p) b)⟩
  by_contra! a
  obtain ⟨t, t1, t2⟩ := hn
  exact t2 ((analyticOn_of_admissible_disc h).eqOn_of_preconnected_of_eventuallyEq (g := fun _ i j => T₁ 0 i j) analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) (r2 (T₁ · = T₁ 0) (by simpa using a)) t1)
theorem eventually_coord_ne_zero {κ : Type} {f : ℂ → κ → ℂ} (h : IsHolomorphicAtIdentity f) {i : κ} (h0 : f 0 i ≠ 0) : ∀ᶠ t in 𝓝 0, f t i ≠ 0 :=
  (analytic_on_nhd_coord h i 0 (mem_ball_self one_pos)).continuousAt.eventually_ne h0
end N
open N

theorem curve_atypicality_holds (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (a : hasModularRealizations) : CurveAtypicalityStatement := fun g =>
    EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (EventuallyOnPositiveMultiples.conj2 (b.frobBase g) (b.frobStep g)) (a.hPowResult g))
    fun M _ ⟨⟨⟨c, 𝒯, hg⟩, ha⟩, as⟩ r 𝔲 D V Z T₁ hV hT₁ hO hOrth hn hr => by
  obtain ⟨c₀, hc⟩ := ((b.hMLeB2 g r M c 𝒯 hg).off _ hO.1).2 none
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 (D.discriminant_ne_zero_of_adjoint hO.1)
  have c1 := theta_holomorphic_of_disc b hT₁ M
  obtain ⟨T, hT, e0, h1, h2, h3, h4⟩ := shrink_curve_to_eventual l hT₁ (P := fun p => (co M p (none, c₀) ≠ 0 ∧ monomialMap D.α (co M p) i₀ ≠ 0) ∧
    (∀ i, monomialMap Z.β (co M p) i ≠ 0 ∧ monomialMap Z.β' (co M p) i ≠ 0) ∧ p ∈ V ∩ Z.Z) (((eventually_coord_ne_zero c1 hc).and (eventually_coord_ne_zero (monomials_holomorphic c1 D.α) hi)).and
      ((eventually_all.2 fun i => (eventually_coord_ne_zero (monomials_holomorphic c1 Z.β) (hO.2 i).1).and (eventually_coord_ne_zero (monomials_holomorphic c1 Z.β') (hO.2 i).2)).and
        (eventually_of_mem (ball_mem_nhds _ one_pos) hOrth))) hn
  obtain ⟨𝔩, a1, a2, a3⟩ := as r T (none, c₀) hT h2 fun t h => (h1 t h).1.1
  rw [e0] at hr ⊢
  have c2 := theta_holomorphic_of_disc b hT M
  have finiteness_branch_of_auxiliary_results : IsHolomorphicAtIdentity fun t => D.θ (T t) := monomials_holomorphic c2 D.α
  obtain ⟨W, hWidthBound, hDistLe, ternaryWeights, hScaleLe⟩ := exists_zariski_closure_of_disc G (θ := D.θ) D.model finiteness_branch_of_auxiliary_results fun t h => ⟨hT.2 t h, (h1 t h).1.2⟩
  have hHoloTheta : IsHolomorphicAtIdentity fun t => F.embed2 D.θ i₀ (T t) := fun i => (finiteness_branch_of_auxiliary_results i).fun_div (finiteness_branch_of_auxiliary_results i₀) fun t h => (h1 t h).1.2
  have hHoloModel : IsHolomorphicAtIdentity fun t => F.embed2 (co M) (none, c₀) (T t) := fun i => (c2 i).fun_div (c2 _) fun t h => (h1 t h).1.1
  have hDerivZero := (G.f.hScaleSum _ _ _ _ _ hHoloTheta hHoloModel hScaleLe).2 fun j => exists_algebraic_relation6 k hHoloTheta (f := fun t => F.embed2 (co M) (none, c₀) (T t) j)
    (fun _ => hHoloModel j) fun t ht => isAlgebraic_ratio_adjoin (x := D.θ (T t)) (h1 t ht).1.2
      (((b.degBound3 g r M c 𝒯 hg 𝔲 D).2 Z _ ⟨hT.2 t ht, (h1 t ht).2.1⟩).2.2.1 (h1 t ht).2.2.2 _ j)
  have hAThree := a3 (0 + hFinMod 𝔩 (T 0)) _ (transcendence_bound_add_finrank G (w := fun _ => Empty.elim) (·.elim) hT.1 (fun j => (j 0).elim)
    fun Δ h => tangent_mem_of_disc_in_special l h a1 a2) hDerivZero
  have hABound := a3 _ _ (h3 _ (hr 𝔩 a1 (h4 _ _ a1 a2))) hDerivZero
  obtain ⟨𝔥, n1, neg_one_zpow_mul_self3, hSubLe7, hSup⟩ := exists_admissible_above l D.symm a1
  have hHa := (ha r 𝔲 D).2 _ _ n1 neg_one_zpow_mul_self3
  have hMapLe := AsympMonotone.fiber_dim_add_finrank_eq l (ha r 𝔲 D) a1.1
  have hSet : D.SpecialSet2 _ := ⟨_, _, n1, neg_one_zpow_mul_self3, rfl⟩
  refine ⟨W, hWidthBound, hDistLe, ternaryWeights V hV fun t h => (h1 t h).2.2.1, by omega, fun τ hτ => (D.dim_mono8 G (((ha r 𝔲 D).1.least τ
    (subset_of_closed6 hWidthBound.1 hτ)).2 ⟨hSet, ternaryWeights _ ((ha r 𝔲 D).1.sub _ hSet).1.1 (fun t h => mem_orbit_hull _ (locus_mono hSubLe7 _ (a2 t h))) hτ⟩)).trans ?_⟩
  simp only [AsympMonotone.complexDimension2, AsympMonotone.coordForm] at hHa hMapLe ⊢
  omega
end MixedShimura2
