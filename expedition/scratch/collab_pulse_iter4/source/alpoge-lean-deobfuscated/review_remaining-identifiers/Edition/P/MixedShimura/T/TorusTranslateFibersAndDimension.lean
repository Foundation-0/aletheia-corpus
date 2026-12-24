/- Reading edition
Studies translation along the corner slot, showing coordinates scale by explicit
exponentials, analyticity along the slot, and that slot-invariant subvarieties gain one
dimension while preserving optimality.
-/

import P.MixedShimura.F.FixedVectorSubgroupOnMixedPoints
import P.MixedShimura.C.ClosedSetLatticeEmbeddings
import P.MixedShimura.M.ModuleImportScaffold

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Siegel2 Matrix Complex MvPolynomial Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M : ℕ}

theorem coord_add_slot (l : auxiliaryForms) (b1 : hBOne) {T : CoordinateFamily (g + (n + 1))} (hT : T ∈ siegelBlockMatrices g (n + 1)) (t : ℂ) (k : PreservesUpper g (n + 1) M) :
    co M (T + firstDiagonalShift g n t) k = ex ((pairIndicator k.1 0 : ℂ) * (t * pairIndicator k.1 0) / 2) * co M T k := by
  obtain ⟨c1, c2, hFiniteness, slotLabels⟩ := add_symm_block_coords l hT (is_symm_smul_single_zero_zero (n := n) t)
  rw [firstDiagonalShift, (((b1 g _).1 _ c1).2.2.2 M k).1, (((b1 g _).1 _ hT).2.2.2 M k).1, c2, hFiniteness, slotLabels, add_mulVec, dotProduct_add,
    add_div, ex_add5, ← mul_assoc, mul_comm]
  congr 3
  simp [smul_mulVec, single_mulVec, dotProduct, Function.update_apply]
theorem mem_torusLeaf_iff (l : auxiliaryForms) {T T' : CoordinateFamily (g + (n + 1))} (hT : T ∈ siegelBlockMatrices g (n + 1)) :
    T' ∈ lieLocus (modular_uniform_below_budget g (hENondegenerate2 n)) T ↔ ∃ t, T' = T + firstDiagonalShift g n t := by
  rw [(((l.hMatrixInput g _).2.2 T hT).2.2.2.2.2 _ cornerLine_isSymm).2.2.2]
  exact ⟨fun ⟨S, a, b⟩ => let ⟨t, e⟩ := mem_complex_cornerLine_iff.1 a; ⟨t, by rw [b, firstDiagonalShift, e]⟩, fun ⟨t, e⟩ => ⟨_, mem_complex_cornerLine_iff.2 ⟨t, rfl⟩, e⟩⟩
theorem analytic_along_slot (l : auxiliaryForms) (b1 : hBOne) {T : CoordinateFamily (g + (n + 1))} (hT : T ∈ siegelBlockMatrices g (n + 1)) {f : CoordinateFamily (g + (n + 1)) → ℂ}
    (hf : f ∈ F.coordForm (co M)) : AnalyticOnNhd ℂ (fun t => f (T + firstDiagonalShift g n t)) Set.univ := by
  obtain ⟨k, P, -, -, rfl⟩ := hf
  refine fun t _ => analytic_at_mv_polynomial_eval (fun i => ?_) P
  simp only [coord_add_slot l b1 hT, ex]
  fun_prop
theorem finrank_cornerLine : Module.finrank ℚ (hENondegenerate2 n) = 1 := finrank_span_singleton fun e => by simpa using congrFun (congrFun e 0) 0

variable (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hg : Good g M c 𝒯)
  {D : AsympMonotone g (n + 1) M (hENondegenerate2 n)} {D₀ : AsympMonotone g (n + 1) M ⊥}
include b hg in
theorem closed_iff_closed_and_orbit_stable {W : Set (CoordinateFamily (g + (n + 1)))} : F.Closed2 (siegelBlockMatrices g (n + 1)) D.coordForm W ↔
    F.Closed2 (siegelBlockMatrices g (n + 1)) (F.coordForm (co M)) W ∧ ∀ T ∈ W, lieLocus (modular_uniform_below_budget g (hENondegenerate2 n)) T ⊆ W := by
  have := ((b.hBoundInput3 g _ M c 𝒯 hg _ D).2.1 ⊤).2.1 W
  rwa [Subfield.coe_top] at this
include G l k b hg in
theorem subvariety_dim_succ_of_slot {W : Set (CoordinateFamily (g + (n + 1)))} (h : F.Subvariety2 (siegelBlockMatrices g (n + 1)) D.coordForm W) :
    F.Subvariety2 (siegelBlockMatrices g (n + 1)) (F.coordForm (co M)) W ∧
      F.dim (siegelBlockMatrices g (n + 1)) (F.coordForm (co M)) W = F.dim (siegelBlockMatrices g (n + 1)) D.coordForm W + 1 := by
  have H : FiniteCoords := ⟨G.f.hLTwo, G.f.hSecondAux2, l.hML2, l.hOptimalInput, l.hSymmetricInput, l.hMFourth⟩
  obtain ⟨c1, c2⟩ := (closed_iff_closed_and_orbit_stable b hg).1 h.1
  have core : ∀ Y, F.Closed2 (siegelBlockMatrices g (n + 1)) (F.coordForm (co M)) Y →
      F.Closed2 (siegelBlockMatrices g (n + 1)) D.coordForm {T ∈ siegelBlockMatrices g (n + 1) | ∀ t, T + firstDiagonalShift g n t ∈ Y} := fun Y hClosedSet =>
    (closed_iff_closed_and_orbit_stable b hg).2 ⟨closed_of_separating_functions (fun _ h => h.1) fun T hT hProp => by
      obtain ⟨t, ht⟩ := not_forall.1 fun h => hProp ⟨hT, h⟩
      obtain ⟨f, x, y, z⟩ := exists_separator_of_closed (closed_preimage_scaled_reindex (a := fun T => T + firstDiagonalShift g n t) (fun T h => add_slot_mem_domain H h t) _ id
        (fun T h => ⟨1, one_ne_zero, by rw [one_smul]; exact funext (coord_add_slot l b.hB1 h t)⟩) hClosedSet) hT fun h => ht h.2
      exact ⟨f, x, fun q hq => y q ⟨hq.1, hq.2 t⟩, z⟩, fun T hT T' h' => by
      obtain ⟨t, rfl⟩ := (mem_torusLeaf_iff l hT.1).1 h'
      exact ⟨h'.1, fun u => by rw [add_slot_add_slot H hT.1]; exact hT.2 _⟩⟩
  have z0 : ∀ T : CoordinateFamily (g + (n + 1)), T + firstDiagonalShift g n 0 = T := fun T => by
    rw [firstDiagonalShift, zero_smul, show idempotent_combination_mul g (0 : CoordinateFamily (n + 1)) = 0 from (lowerBlockLinear g _).map_zero, add_zero]
  have hClosed22 : F.Subvariety2 (siegelBlockMatrices g (n + 1)) (F.coordForm (co M)) W := ⟨c1, h.2.1, fun Y Z hClosedSet hZ s => by
    refine (h.2.2 _ _ (core Y hClosedSet) (core Z hZ) fun T hT => ?_).imp (fun x T hT => z0 T ▸ (x hT).2 0)
      fun x T hT => z0 T ▸ (x hT).2 0
    have m := closed_subset_ambient c1 hT
    by_contra hn
    obtain ⟨t, ht⟩ := not_forall.1 fun h => hn (Or.inl ⟨m, h⟩)
    obtain ⟨u, hu⟩ := not_forall.1 fun h => hn (Or.inr ⟨m, h⟩)
    obtain ⟨f, x1, scaled_C_zero_add_beta_le_C_zero_aux, hfSpec⟩ := exists_separator_of_closed hClosedSet (add_slot_mem_domain H m t) ht
    obtain ⟨f', theta_mem_projective_cone, y2, hDimSplit⟩ := exists_separator_of_closed hZ (add_slot_mem_domain H m u) hu
    exact ((analytic_along_slot l b.hB1 m x1).eq_zero_or_eq_zero_of_mul_eq_zero (analytic_along_slot l b.hB1 m theta_mem_projective_cone) (fun w _ =>
      mul_eq_zero.2 ((s (c2 T hT ((mem_torusLeaf_iff l m).2 ⟨w, rfl⟩))).imp (scaled_C_zero_add_beta_le_C_zero_aux _) (y2 _))) isPreconnected_univ).elim
      (fun e => hfSpec (e t trivial)) fun e => hDimSplit (e u trivial)⟩
  refine ⟨hClosed22, ?_⟩
  obtain ⟨⟨blockFamily2, hFinMod⟩, logDetDefect⟩ := b.hDefMatrix g (n + 1) M c 𝒯 hg
  obtain ⟨s, hs⟩ := ((G.f.hBinaryInput _ _ _ D.θ).1 W h.1).1
  obtain ⟨_, _, K, -, k2, hLower8, -, -, hClosure25⟩ := exists_countable_closed_field s
  have hContraction : F.Closed2 (siegelBlockMatrices g (n + 1)) (F.formsOver D.θ K) W := closed_of_coeff_set_subset (Subfield.closure_le.2 hClosure25) hs
  obtain ⟨hSub15, hEq46, hSpec⟩ := (b.hBoundInput3 g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.binaryTag _ _ _ _ _ hFinMod).1 W K hClosed22 (Set.countable_coe_iff.1 hLower8)
  have m := closed_subset_ambient c1 p1
  have e1 : F.pointClosureOver (siegelBlockMatrices g (n + 1)) (co M) K p = W := (point_closure_subset_of_mem_closed ((hEq46 W).1 hContraction).1 p1).antisymm p2
  have e2 : D.pointClosureOver K p = W := (point_closure_subset_of_mem_closed hContraction p1).antisymm fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (hSub15 hf)⟩
  obtain ⟨c₀, h₀⟩ := Function.ne_iff.1 (hFinMod.ne p m)
  have hStep := (((G.f.binaryTag _ _ _ _ _ hFinMod).2 logDetDefect K k2 p m).2 c₀ h₀).2
  have hAdEval := (hSpec p m).2.2.1 k2
  have hAdEvalTrans := (hSpec p m).2.2.2 ((c2 p p1).trans p2)
  rw [e1] at hStep
  rw [e2] at hAdEval
  rw [finrank_cornerLine] at hAdEvalTrans
  rw [hAdEval, ← hAdEvalTrans]
  exact eq_of_forall_le_iff fun j => (hStep j).trans ((k.hRK _ _ K _ _ (hFinMod.ne p m) (hFinMod.ne p m)).1 c₀ h₀ j).symm
include G l in
theorem special_of_special_of_orbit_subset {S : Set (CoordinateFamily (g + (n + 1)))} (h : D₀.SpecialSet2 S) {x : CoordinateFamily (g + (n + 1))} (hx : x ∈ siegelBlockMatrices g (n + 1))
    (s : lieLocus (modular_uniform_below_budget g (hENondegenerate2 n)) x ⊆ S) : D.SpecialSet2 S := by
  obtain ⟨𝔥, T, a, -, rfl⟩ := h
  obtain ⟨-, nu, mu, -⟩ := ((l.hMatrixInput g _).2.2 x hx).2.2.2.2.2 _ cornerLine_isSymm
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.dataExists g _ _ x nu
  obtain ⟨hOneLeIOne, hThreeLeTwoPow, hOneLeCo, -, hCubicLeNo⟩ := ch.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := l.algebraic g _ _ Dc Φ ((fun γ : SubFamily (g + (n + 1)) => act2 γ.1 '' lieLocus 𝔥 T) '' (degree_closure_realization g (n + 1) M : Set _))
    hOneLeIOne (hThreeLeTwoPow.isConnected ⟨0, hOneLeCo⟩) ch.hAnalytic2 ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔩, cl⟩ := exists_conjugate_lie2 G γ 𝔥
      obtain ⟨hLe31, -, hMem88, -⟩ := (eq_zero_of_posDef_adjoint_trace G l (fixes_low_of_mem_level_group l hγ) cl).2.2 _ a.1
      exact ⟨𝔩, _, hLe31 (a.left_combined_of_linear_input l), hMem88⟩) (by rw [hCubicLeNo]; exact fun _ h => h.1)
    ⟨0, hOneLeCo, Filter.mem_of_superset (hOneLeIOne.mem_nhds hOneLeCo) fun w hw => by
      obtain ⟨γ, hγ, T', x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := s (hCubicLeNo ▸ Set.mem_image_of_mem Φ hw)
      exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, scaled_C_zero_add_beta_le_C_zero_aux.symm⟩⟩
  obtain ⟨𝔩, cl⟩ := exists_conjugate_lie2 G γ 𝔥
  obtain ⟨-, hLe31, hMem88, -⟩ := (eq_zero_of_posDef_adjoint_trace G l (fixes_low_of_mem_level_group l hγ) cl).2.2 _ a.1
  simp only [hCubicLeNo, hMem88] at y
  have hMem := (hLe31 a).mem_lie_domain_iff_admissible.1 (y (mem_own_lie_domain _ hx))
  rw [← (hLe31 a).lie_domain_eq_of_admissible hMem] at y
  refine ⟨𝔥, T, a, (eq_zero_of_posDef_adjoint_trace G l (fixes_low_inv l (fixes_low_of_mem_level_group l hγ)) (lie_conjugacy_inv γ cl)).2.1 _ fun A hA => ?_, rfl⟩
  obtain ⟨Y, hY, rfl⟩ := ((l.hML2 g _).2.2.1 _ A).1 hA
  have e1 := ((l.hPartitionInput g _ _ x nu).2.2.2.1 𝔩 (hMem.left_combined_of_linear_input l)).2.2.1
  have e2 : lieTangentSubspace (modular_uniform_below_budget g (hENondegenerate2 n) ⊓ 𝔩) x = lieTangentSubspace (modular_uniform_below_budget g (hENondegenerate2 n)) x :=
    Submodule.eq_of_le_of_finrank_le (e1.le.trans inf_le_left) (dim_le_inf_of_subset l nu (hMem.left_combined_of_linear_input l) y)
  exact (l.hPartitionInput g _ 𝔩 x (hMem.left_combined_of_linear_input l)).2.2.2.2 Y ((e2.ge.trans e1.le) (corner_mem_tangentImage hY x)).2
include G l k b hg in
theorem optimal_transfer_of_slot_invariant (sp : D.Spec) (outSlot : F.hasSpecialClosure (siegelBlockMatrices g (n + 1)) (F.coordForm (co M)) D₀.SpecialSet2) {V W : Set (CoordinateFamily (g + (n + 1)))}
    (hVClosed : F.Closed2 (siegelBlockMatrices g (n + 1)) D.coordForm V) (o : F.Optimal2 (siegelBlockMatrices g (n + 1)) D.coordForm D.SpecialSet2 V W) :
    F.Optimal2 (siegelBlockMatrices g (n + 1)) (F.coordForm (co M)) D₀.SpecialSet2 V W ∧ {S | D₀.SpecialSet2 S ∧ W ⊆ S} = {S | D.SpecialSet2 S ∧ W ⊆ S} := by
  obtain ⟨x, hx⟩ := o.1.2.1
  have eq : ∀ W', W ⊆ W' → {S | D₀.SpecialSet2 S ∧ W' ⊆ S} = {S | D.SpecialSet2 S ∧ W' ⊆ S} := fun W' s => Set.ext fun S =>
    and_congr_left fun h => ⟨fun a => special_of_special_of_orbit_subset G l a (closed_subset_ambient o.1.1 hx) ((((closed_iff_closed_and_orbit_stable b hg).1 o.1.1).2 x hx).trans (s.trans h)),
      fun ⟨𝔥, T, a, u, e⟩ => ⟨𝔥, T, a, (generated_lie_mono bot_le).trans u, e⟩⟩
  obtain ⟨⟨blockFamily2, hFinMod⟩, logDetDefect⟩ := b.hDefMatrix g (n + 1) M c 𝒯 hg
  have no := (G.f.hFieldInput _ _ _ _ _ hFinMod).1
  obtain ⟨s1, s2⟩ := subvariety_dim_succ_of_slot G l k b hg o.1
  refine ⟨⟨s1, o.2.1, fun W' hWidthBound hTwoMulDistLe ternaryWeights => ?_⟩, eq W subset_rfl⟩
  obtain ⟨s, hs⟩ := ((G.f.hBinaryInput _ _ _ D.θ).1 V hVClosed).1
  obtain ⟨_, _, K, -, k2, hLower8, -, -, hClosure25⟩ := exists_countable_closed_field s
  obtain ⟨hSub15, hEq46, -⟩ := (b.hBoundInput3 g _ M c 𝒯 hg _ D).2.1 K
  obtain ⟨p, p1, p2⟩ := (G.f.binaryTag _ _ _ _ _ hFinMod).1 W' K hWidthBound (Set.countable_coe_iff.1 hLower8)
  have theta_mem_projective_cone : W' ⊆ D.pointClosureOver K p := fun T t => ⟨(p2 t).1, fun f hf => (p2 t).2 f (hSub15 hf)⟩
  have y2 := ((G.f.binaryTag _ _ _ D.θ D.𝒯 D.model).2 (b.hBoundInput3 g _ M c 𝒯 hg _ D).1 K k2 p (closed_subset_ambient hWidthBound.1 p1)).1
  have hDimSplit := o.2.2 _ y2 (hTwoMulDistLe.trans_subset theta_mem_projective_cone) (point_closure_subset_of_mem_closed (closed_of_coeff_set_subset (Subfield.closure_le.2 hClosure25) hs) (ternaryWeights p1))
  obtain ⟨S, hS⟩ := outSlot.2 W s1
  obtain ⟨S', hS'⟩ := outSlot.2 W' hWidthBound
  have a := hS
  have a' := hS'
  rw [eq W subset_rfl] at a
  rw [eq W' hTwoMulDistLe.subset] at a'
  have a'' : IsLeast {S | D.SpecialSet2 S ∧ F.pointClosureOver (siegelBlockMatrices g (n + 1)) D.θ K p ⊆ S} S' :=
    ⟨⟨a'.1.1, point_closure_subset_of_mem_closed (closed_of_coeff_set_subset (algebraic_numbers_le_alg_closed K) (AsympMonotone.special_set_closed_over_algebraics G sp a'.1.1)) (a'.1.2 p1)⟩,
      fun _ h => a'.2 ⟨h.1, theta_mem_projective_cone.trans h.2⟩⟩
  have hClosed22 := fun S h => (sp.sub S h).1
  have d1 := (subvariety_dim_succ_of_slot G l k b hg (hClosed22 S a.1.1)).2
  have d2 := (subvariety_dim_succ_of_slot G l k b hg (hClosed22 S' a'.1.1)).2
  have d3 := (subvariety_dim_succ_of_slot G l k b hg y2).2
  have hWProp := (G.f.hNSucc _ _ _ no).2.2.2.1 W' (F.pointClosureOver (siegelBlockMatrices g (n + 1)) D.θ K p) theta_mem_projective_cone
  unfold F.sectionMassDefect at hDimSplit ⊢
  rw [MixedShimura2.K.ClosedLatticeEmbedding.sInf_dim_eq_least (D.closed_set_dimension_axioms G).bdd hClosed22 a, MixedShimura2.K.ClosedLatticeEmbedding.sInf_dim_eq_least (D.closed_set_dimension_axioms G).bdd hClosed22 a''] at hDimSplit
  rw [MixedShimura2.K.ClosedLatticeEmbedding.sInf_dim_eq_least no.bdd outSlot.1 hS, MixedShimura2.K.ClosedLatticeEmbedding.sInf_dim_eq_least no.bdd outSlot.1 hS']
  omega
end MixedShimura2.ProjectiveTransfer
