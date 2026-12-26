/- Reading edition
Shows that rational spans of bounded vectors for two Lie subalgebras, one normalizing the
other, bound their join with summed constant, and assembles a growth statement from
inputs.
-/

import P.SpecialSubvarieties.D.DescentTreeIngredients
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.Shimura.C.CompatibleLociAndBoundedEnlargement
import P.SpecialSubvarieties.C.ConjugateCountAndSpanSizeBounds
import P.MixedShimura.U.UniformSiegelReductionConstant

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.GenericValueBounds
open PureShimura2 PureShimura2.L Matrix Module MixedShimura3 MixedShimura2 Siegel2 MixedShimura2.ParabolicLieAlgebraBounds
open GrowthBounds (E)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem rowSpans_sup_of_le_normalizer {G X Y : ℕ} {𝔫 𝔨 : Lie G} (h : SpannedByBounded 𝔫.toSubmodule X) (h' : SpannedByBounded 𝔨.toSubmodule Y) (n : 𝔨 ≤ 𝔫.normalizer) :
    SpannedByBounded (𝔫 ⊔ 𝔨).toSubmodule (X + Y) := by
  let 𝔰 : Lie G := { 𝔫.toSubmodule ⊔ 𝔨.toSubmodule with
    lie_mem' := fun {x y} p q => by
      obtain ⟨a, a1, b, hBMem, rfl⟩ := Submodule.mem_sup.1 p
      obtain ⟨a', a2, b', hBPrimeMem, rfl⟩ := Submodule.mem_sup.1 q
      rw [add_lie, lie_add, lie_add, ← add_assoc]
      exact Submodule.add_mem_sup (𝔫.add_mem (𝔫.add_mem (𝔫.lie_mem a1 a2) ((𝔫.mem_normalizer_iff' _).1 (n hBPrimeMem) a a1))
        ((𝔫.mem_normalizer_iff _).1 (n hBMem) a' a2)) (𝔨.lie_mem hBMem hBPrimeMem) }
  have e : 𝔫 ⊔ 𝔨 ≤ 𝔰 := sup_le (fun _ p => Submodule.mem_sup_left p) fun _ p => Submodule.mem_sup_right p
  refine le_trans (show _ ≤ 𝔫.toSubmodule ⊔ 𝔨.toSubmodule from e) (sup_le (h.trans (Submodule.span_mono fun _ k => ?_))
    (h'.trans (Submodule.span_mono fun _ k => ?_)))
  · exact ⟨(le_sup_left : 𝔫 ≤ 𝔫 ⊔ 𝔨) k.1, HasBoundedIntEntries.mono k.2 (Nat.le_add_right _ _)⟩
  · exact ⟨(le_sup_right : 𝔨 ≤ 𝔫 ⊔ 𝔨) k.1, HasBoundedIntEntries.mono k.2 (Nat.le_add_left _ _)⟩
theorem growth_statement_of_inputs (a : OptimalSubvarietyInputs) (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (overflow_le_bucket_capacity : Siegel2.SpecialLieStructure) (hOneLeZ2 : Siegel2.WeightedSlTwoNormEstimate) (hCubeNonneg3 : Siegel2.ReducedBoundProperties) {F : ℕ → ℕ} (inducedMap : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) : LieSpanEnlargement F := by
  rintro g r N hB hg 𝔮 𝔫 ambientLie 𝔲 uPrime T T' ratSymp hSOneSpec s u hSU n w hAdmissibleExt hWSpec sz ⟨𝔨, hK, hKRel, hLower, hKSize⟩
  replace hB : GrowthBounds.ScaleAtLeast65536 N := hB
  have n0 : 65536 ≤ N := hB
  obtain ⟨c₀, c1, c0, red⟩ := PointedDifferentialAlgebra.exists_uniform_reduction_constant g N hB (by omega)
  obtain ⟨d1, -, -, -, hDInput, hDSpec⟩ : complementDigitSum g r (E 10 N) := dimension_bounds_of_tower hB (by omega) (by omega) (GrowthBounds.E_mono_index (by decide) _)
  obtain ⟨f, pf, hN⟩ := exists_small_subalgebra_explicit routing_lower_bound a.l.hML2 a.l.hOptimalInput a.l.hMFourth a.l.subvar a.l.subvarSpec g r _ d1 (has_small_lie_generators_explicit l1 routing_lower_bound overflow_le_bucket_capacity hOneLeZ2 hCubeNonneg3 a.l.hML2 a.l.hOptimalInput a.l.hSymmetricInput a.l.hMFourth
    a.l.hMatrixInput a.l.subvar a.l.subvarSpec g r c0 _ (hB.E 1) (GrowthBounds.le_E_of_le 1 (by omega)) (GrowthBounds.le_E_of_le 1 (by omega)) c1 (E 10 N) (GrowthBounds.E_comp 9 1 N).le)
  obtain ⟨fn, hFn, hn⟩ := normalizer_equations_bounded (SymplecticIndex (g + r)) _ hDInput hDSpec
  have K := kernel_bound_explicit_poly _ _ hDSpec
  have b := (GrowthBounds.le_E_succ_of_Le hB ((Place2.mono (j := 90) (pf.add (K.comp ((K.comp pf).add (hFn.comp pf))))).val (.pairSub (GrowthBounds.le_E 10 N))).mono).trans
    ((explicit_le_ack_six (by omega) (by omega)).trans ((ackIterate_mono (m := 1) (by omega) N).trans (inducedMap.le N)))
  have hEnergy := a.l.hPartitionInput g r
  have SpecialLieStructure := (a.l.hMatrixInput g r).2.2
  obtain ⟨n', hWidthBound, hNPrimeSpec⟩ := (hEnergy 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.hSymmetricInput g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := fixes_low_inv a.l i
  have back : ∀ 𝔩, MixedShimura2.TorsionMatrixCompatibility 𝔩 T' → SizeAtMost2 𝔩 N → ∃ liftedLie : Lie (g + r), SpannedByBounded liftedLie.toSubmodule (f N) ∧ ∃ liftWitness, HasBoundedDuplicationModel (intToRat γ⁻¹.1) liftedLie liftWitness ∧ MixedShimura2.TorsionMatrixCompatibility liftedLie (Siegel2.act2 γ.1 T') ∧
      MixedShimura2.lieLocus liftedLie (Siegel2.act2 γ.1 T') = Siegel2.act2 γ.1 '' MixedShimura2.lieLocus 𝔩 T' ∧ ∀ 𝔲, modular_uniform_below_budget g 𝔲 ≤ 𝔩 → modular_uniform_below_budget g 𝔲 ≤ liftedLie := fun 𝔩 h z => by
    obtain ⟨hCaseL, c1⟩ := exists_conjugate_lie2 a.G γ 𝔩
    obtain ⟨t1, t2, hEstimate13⟩ := eq_zero_of_posDef_adjoint_trace a.G a.l i c1
    obtain ⟨liftedLie, m, -, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := (hN _ _ _ hr (t1 _ z) ((hEstimate13 T' w.1).1 h)).2
    exact ⟨liftedLie, m, _, (exists_conjugate_lie2 a.G γ⁻¹ liftedLie).choose_spec, x1, scaled_C_zero_add_beta_le_C_zero_aux.trans (hEstimate13 T' w.1).2.2.1.symm, fun 𝔲 e => cubic_constant_bound_le_n 𝔲 (t2 𝔲 e)⟩
  obtain ⟨mLift, m1, -, -, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := back 𝔫 n' sz
  obtain ⟨kLift, hKLift, -, -, hKLiftSpec, y2, -⟩ := back 𝔨 hK hKSize
  have u1 : modular_uniform_below_budget g uPrime ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (SpecialLieStructure T n.1).2.2.2.2.2 𝔲 ratSymp |>.1
  have am' := am.mem_lie_domain_iff_admissible.1 (hWSpec w)
  have hWeight := ((hEnergy _ T (am.left_combined_of_linear_input a.l)).2.1 T' (hWSpec w)).2.1
  have km : MixedShimura2.lieLocus 𝔨 T' ⊆ MixedShimura2.lieLocus (specialHull 𝔲 T) T' := hKRel.trans (by
    rw [specialHull, sup_comm]
    exact sup_locus_subset_of_normalizer a ((SpecialLieStructure T' w.1).2.2.2.2.2 uPrime hSOneSpec).2.1 ((SpecialLieStructure T' w.1).1.left_combined_of_linear_input a.l) (le_normalizer_of_block_condition a.l uPrime (SpecialLieStructure T' w.1).1.2.1) (am'.left_combined_of_linear_input a.l)
      ((locus_mono u1 _).trans (by rw [hWidthBound, hWeight]; exact hWSpec)) (locus_mono (am'.partner_le a.l) _))
  have hOptimal : MixedShimura2.TorsionMatrixCompatibility (kLift ⊓ mLift.normalizer) (Siegel2.act2 γ.1 T') ∧ MixedShimura2.lieLocus kLift (Siegel2.act2 γ.1 T') ⊆ MixedShimura2.lieLocus (kLift ⊓ mLift.normalizer) (Siegel2.act2 γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.hMatrixInput g r).2.1
    have ap := (p2 _ x1.1).1.admissible_inf_normalizer a.l x1
    obtain ⟨e1, e2, -⟩ := (hEnergy kLift _ hKLiftSpec).2.2.2.1 _ (ap.left_combined_of_linear_input a.l)
    rw [← inf_assoc, inf_eq_left.2 (show kLift ≤ 𝔭 from fun A h => (p1 A).2 (hKLiftSpec.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono hKRel).trans (((eq_zero_of_posDef_adjoint_trace a.G a.l i (conj_transport_special_hull a.G a.l i uPrime w.1)).2.2 T' w.1).2.2.1.le.trans (locus_mono (sup_le (ap.partner_le a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (cubic_constant_bound_le_n _ u1 h))) ((cubic_constant_bound_le_n _ u1).trans mLift.le_normalizer)
  have hInfNormalizer := (((hEnergy mLift _ x1).2.2.2.1 _ hOptimal.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := exists_conjugate_lie2 a.G γ⁻¹ (mLift ⊔ kLift ⊓ mLift.normalizer)
  obtain ⟨t1, t2, hEstimate13⟩ := eq_zero_of_posDef_adjoint_trace a.G a.l i' c1
  obtain ⟨hXLeft, -, hXRight, -⟩ := hEstimate13 _ x1.1
  rw [arithmetic_action_inv_apply2 a.G a.l i w.1] at hXLeft hXRight
  have up : ∀ 𝔩, Siegel2.act2 γ.1 '' MixedShimura2.lieLocus 𝔩 T' ⊆ MixedShimura2.lieLocus (mLift ⊔ kLift ⊓ mLift.normalizer) (Siegel2.act2 γ.1 T') → MixedShimura2.lieLocus 𝔩 T' ⊆ MixedShimura2.lieLocus 𝔪 T' :=
    fun 𝔩 h Z z => hXRight.le ⟨_, h ⟨Z, z, rfl⟩, arithmetic_action_inv_apply2 a.G a.l i z.1⟩
  have s1 := up 𝔫 (scaled_C_zero_add_beta_le_C_zero_aux.ge.trans (locus_mono le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (hOptimal.2.trans (locus_mono le_sup_right _)))
  obtain ⟨hBoundedDefinable, hScalarsFormula, hEvalAdNeg⟩ := (hEnergy 𝔪 T' (hXLeft hInfNormalizer)).2.1 T (s1 (hWidthBound.ge (mem_own_lie_domain _ n.1)))
  refine ⟨𝔪, hBoundedDefinable, t2 _ ((cubic_constant_bound_le_n _ u).trans le_sup_left), ?_, not_le.1 fun le => hLower ?_, budget_mono2 (t1 _ (size_at_most_of_integral_span
    (rowSpans_sup_of_le_normalizer m1 (boundedBasis_of_definingEquations ((definingEquations_of_boundedBasis hKLift).inf2 (hn _ _ m1))) inf_le_right))) b⟩
  · obtain ⟨hCaseU, c2⟩ := exists_conjugate_lie2 a.G γ (specialHull 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (eq_zero_of_posDef_adjoint_trace a.G a.l i c2).2.2 T' w.1
    have := sup_locus_subset_of_normalizer a x1 hOptimal.1 inf_le_right (r1 (am'.left_combined_of_linear_input a.l)) (by rw [scaled_C_zero_add_beta_le_C_zero_aux, ← r2, hWidthBound, hWeight]; exact Set.image_mono hWSpec)
      ((locus_mono inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [hScalarsFormula, ← hWeight, ← hXRight]
    rintro _ ⟨Z, hOneLeZ2, rfl⟩
    obtain ⟨Z', hZPrime, rfl⟩ := r2.ge (this hOneLeZ2)
    rwa [arithmetic_action_inv_apply2 a.G a.l i hZPrime.1]
  · have e1 := dim_le_inf_of_subset a.l n' (hXLeft hInfNormalizer) s1
    have e2 := ((hEnergy 𝔪 T' (hXLeft hInfNormalizer)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.indepBound g r _ _ _ 𝔲 uPrime T T' s u hSU w hAdmissibleExt).2.2]
    exact Set.subset_inter ((s2.trans e2).trans hWidthBound.le) (hKRel.trans (locus_mono (sup_le (hAdmissibleExt.partner_le a.l) (s.le.2.2.2.trans inf_le_left)) _))

end ShimuraComponentBounds.GenericValueBounds
