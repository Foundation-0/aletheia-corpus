/- Reading edition
Transfers Galois translation data from coordinates to theta families, finds proportional
points from vanishing of homogeneous forms over algebraic numbers, and combines inputs for
the model specification and bounded pairs statements.
-/

import P.MixedShimura.A.ApproximateParallelogramLimitProof

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.C
open Matrix Complex Siegel2 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}

theorem transport_coords_to_theta (D : AsympMonotone g r M 𝔲) {σ : ℂ ≃+* ℂ} {p p' : CoordinateFamily (g + r)} (h : F.GaloisRelated (siegelBlockMatrices g r) (co M) σ p p') :
    F.GaloisRelated (siegelBlockMatrices g r) D.θ σ p p' := by
  obtain ⟨N, hN⟩ := exists_common_monomial_degree D
  refine ⟨h.1, h.2.1, ?_⟩
  rw [show (fun i => σ (D.θ p i)) = monomialMap D.α fun i => σ (co M p i) from funext fun i => by
    simp only [AsympMonotone.θ, monomialMap, map_finsuppProd, map_pow]]
  exact proportional_homogeneous_monomials hN h.2.2
theorem exists_proportional_of_vanishing2 (cl : uniformThetaSelfBound) {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hg : Good g M c 𝒯) {𝔥 : Lie (g + r)} {T : CoordinateFamily (g + r)}
    (a : IsAdmissibleExtension 𝔥 T) {x : PreservesUpper g r M → ℂ} (o : IsAdapted 𝒯 x) (h : ∀ n P, P.IsHomogeneous n → Over F.AlgNumbers P →
      (∀ y ∈ lieLocus 𝔥 T, eval (co M y) P = 0) → eval x P = 0) : ∃ y ∈ lieLocus 𝔥 T, NonzeroScalarProportional (co M y) x := by
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔥 T a
  refine im x o fun n P hP z => ?_
  have := d n P hP z
  clear hP z
  induction this using Submodule.span_induction with
  | mem Q q => exact h n Q q.1 q.2.1 q.2.2
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add, a, b, add_zero]
  | smul t _ _ a => rw [smul_eval, a, mul_zero]

variable (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms)
include G l
theorem orbit_is_invariant_family {V W : Set (CoordinateFamily (g + r))} (h : W ⊆ siegelBlockMatrices g r) (s : V ⊆ orbitSet (degree_closure_realization g r M) W) :
    orbitSet (degree_closure_realization g r M) V ⊆ orbitSet (degree_closure_realization g r M) W := by
  rintro _ ⟨γ, a, x, b, rfl⟩
  obtain ⟨δ, c, y, d, rfl⟩ := s b
  exact ⟨γ * δ, mul_mem a c, y, d, (arithmeticAction_mul_apply G l (fixes_low_of_mem_level_group l c) (fixes_low_of_mem_level_group l a) (h d)).symm⟩
theorem exists_admissible_orbit_subset_of_mem {𝔥 : Lie (g + r)} {T p : CoordinateFamily (g + r)} (a : IsAdmissibleExtension 𝔥 T) (h : p ∈ orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)) :
    ∃ hPrime7, (IsAdmissibleExtension hPrime7 p ∧ lieLocus hPrime7 p ⊆ orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)) ∧ ∀ 𝔲, modular_uniform_below_budget g 𝔲 ≤ 𝔥 → modular_uniform_below_budget g 𝔲 ≤ hPrime7 := by
  obtain ⟨γ, hγ, x, hx, rfl⟩ := h
  obtain ⟨hPrime7, c⟩ := exists_conjugate_lie2 G γ 𝔥
  obtain ⟨-, u, t⟩ := eq_zero_of_posDef_adjoint_trace G l (fixes_low_of_mem_level_group l hγ) c
  refine ⟨hPrime7, ⟨(t x hx.1).2.1 (a.mem_lie_domain_iff_admissible.1 hx), ?_⟩, u⟩
  rw [← (t x hx.1).2.2.1, a.lie_domain_eq_of_admissible (a.mem_lie_domain_iff_admissible.1 hx)]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨γ, hγ, y, hy, rfl⟩

theorem theta_model_spec_of_inputs (b1 : hBOne) (good : unipotentGrowth) (blockSumEmbedding : isBoundedMeasurable2) (powAct : TransportPreservesDimension) (gc : GaloisTransportExists) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (cl : uniformThetaSelfBound) (quadratic_limit_of_bounded_defect : MonomialCoordinateCompatibility) : ThetaModelSpecStatement := by
  refine fun g => EventuallyOnPositiveMultiples.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
  have b := blockSumEmbedding g r M c 𝒯 hg
  obtain ⟨d0, q, -⟩ := quadratic_limit_of_bounded_defect g r M c 𝒯 hg 𝔲 D
  obtain ⟨hBoundedDef, hAlgMid, hAlgLast⟩ := q F.AlgNumbers
  have key : ∀ 𝔥 T, IsAdmissibleExtension 𝔥 T → modular_uniform_below_budget g 𝔲 ≤ 𝔥 → F.Subvariety2 (siegelBlockMatrices g r) D.coordForm (orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)) ∧
      F.dim (siegelBlockMatrices g r) D.coordForm (orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)) + Module.finrank ℚ 𝔲 = hFinMod 𝔥 T := fun 𝔥 T a u => by
    obtain ⟨x, hx, e, s⟩ := (cl g r M c 𝒯 hg 𝔥 T a).2.1
    have e1 : orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T) = F.pointClosureOver (siegelBlockMatrices g r) (co M) F.AlgNumbers x := by
      refine Set.Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨γ, hγ, y, hy, rfl⟩
        exact ⟨arithmeticAction_mem_of_terms G l (fixes_low_of_mem_level_group l hγ) hy.1, fun f m z =>
          (eq_zero_iff_of_proportional m (((b.mem γ).1 hγ).2 y hy.1)).2 ((s hy).2 f m z)⟩
      · obtain ⟨z, hz, p⟩ := exists_proportional_of_vanishing2 cl hg a (b.off y hy.1) fun n P h o z => hy.2 _ ⟨n, P, h, o, rfl⟩ (z x hx)
        obtain ⟨γ, hγ, e⟩ := b.sep z hz.1 y hy.1 p
        exact ⟨γ, hγ, z, hz, e⟩
    have st : ∀ y ∈ orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T), lieLocus (modular_uniform_below_budget g 𝔲) y ⊆ orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T) := fun y hy =>
      let ⟨_, h, h'⟩ := exists_admissible_orbit_subset_of_mem G l a hy
      (locus_mono (h' 𝔲 u) y).trans h.2
    have e2 : orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T) = D.pointClosureOver F.AlgNumbers x := Set.Subset.antisymm
      (fun y hy => ⟨(e1.le hy).1, fun f m => (e1.le hy).2 f (hBoundedDef m)⟩)
      (point_closure_subset_of_mem_closed ((hAlgMid _).2 ⟨e1 ▸ locus_closed _ _ _ _, st⟩) (mem_orbit_hull _ hx))
    rw [← e, (hAlgLast x hx.1).2.2.2 (e1 ▸ st x (mem_orbit_hull _ hx)), e2, (hAlgLast x hx.1).2.2.1 inferInstance]
    exact ⟨((G.f.binaryTag _ _ _ _ _ D.model).2 d0 _ inferInstance x hx.1).1, rfl⟩
  have hMatrixInput2 := fun T h => ((l.hMatrixInput g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  refine ⟨⟨?_, ?_, fun p hp => ⟨⟨⟨_, p, (hMatrixInput2 p hp).1, le_sup_right, rfl⟩, mem_orbit_hull _ (mem_own_lie_domain _ hp)⟩, ?_⟩,
    fun σ hσ p hp => ?_, fun N => ?_⟩, fun 𝔥 T a u => (key 𝔥 T a u).2⟩
  · obtain ⟨𝔭, T, a, e, h⟩ := exists_full_lie_domain G l (g := g) (r := r)
    refine ⟨𝔭, T, a, fun A m => h A ((hMatrixInput2 T a.1).2.1.2.1 A m), ?_⟩
    rw [e]
    refine Set.Subset.antisymm (fun _ => mem_orbit_hull _) ?_
    rintro _ ⟨γ, hγ, y, hy, rfl⟩
    exact arithmeticAction_mem_of_terms G l (fixes_low_of_mem_level_group l hγ) hy
  · rintro _ ⟨𝔥, T, a, u, rfl⟩
    exact ⟨(key 𝔥 T a u).1, idealDefinedOver_of_closed_family G b1 hg b main_statement_of_component_inputs D fun y hy => (exists_admissible_orbit_subset_of_mem G l a hy).imp fun _ h => h.1⟩
  · rintro _ ⟨⟨𝔥, T, a, u, rfl⟩, m⟩
    obtain ⟨hPrime7, h, h'⟩ := exists_admissible_orbit_subset_of_mem G l a m
    exact orbit_is_invariant_family G l (fun _ h => h.1) ((locus_mono (sup_le (h.1.partner_le l) (h' 𝔲 u)) p).trans h.2)
  · obtain ⟨p', u, mk, co⟩ := gc g r M hg.grading_rep.1 hg.is_galois_of_algebraic_alg_closed σ hσ p hp
    exact ⟨p', transport_coords_to_theta D co, Nat.add_right_cancel ((key _ p' (hMatrixInput2 p' mk.tgt).1 le_sup_right).2.trans
      ((powAct g r σ p p' u 𝔲 mk D.symm).1.trans (key _ p (hMatrixInput2 p hp).1 le_sup_right).2.symm))⟩
  · obtain ⟨𝒩, f, hfSpec⟩ := (l.closureProp g r).2.1 c N hg.red.1
    obtain ⟨s, hs⟩ := b.fin
    refine ((s.finite_toSet.image2 (fun (γ : SubFamily (g + r)) 𝔥 => orbitSet (degree_closure_realization g r M) (act2 γ⁻¹.1 '' {x | IsAdmissibleExtension 𝔥 x})) f)).subset ?_
    rintro _ ⟨-, 𝔥, T, a, z, rfl⟩
    obtain ⟨γ, hγ, red⟩ := (l.hSymmetricInput g r).2.2.2.2.2.2 c hg.red.2 T a.1
    obtain ⟨hPrime7, powAct⟩ := exists_conjugate_lie2 G γ 𝔥
    obtain ⟨t1, -, t⟩ := eq_zero_of_posDef_adjoint_trace G l hγ powAct
    obtain ⟨δ, hδ, i, m⟩ := (hs γ hγ).2
    have a' := (t T a.1).2.1 a
    refine ⟨δ, hδ, hPrime7, (hfSpec _ _ red (t1 N z)).1 a', ?_⟩
    dsimp only
    rw [show {x | IsAdmissibleExtension hPrime7 x} = act2 γ.1 '' lieLocus 𝔥 T from (t T a.1).2.2.1 ▸ Set.ext fun x => a'.mem_lie_domain_iff_admissible.symm, Set.image_image,
      Set.image_congr fun x (h : x ∈ lieLocus 𝔥 T) => (arithmeticAction_mul_apply G l hγ (fixes_low_inv l i) h.1).symm]
    refine Set.Subset.antisymm (orbit_is_invariant_family G l (fun _ h => h.1) ?_) (orbit_is_invariant_family G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (arithmetic_action_inv_apply2 G l (fixes_low_of_mem_level_group l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, arithmeticAction_mem_of_terms G l (fixes_low_of_mem_level_group l m) hy.1]

theorem bounded_model_pairs_of_inputs (b1 : hBOne) (good : unipotentGrowth) (blockSumEmbedding : isBoundedMeasurable2) (gc : GaloisTransportExists) (cl : uniformThetaSelfBound) : BoundedModelPairsExist := by
  refine fun g => EventuallyOnPositiveMultiples.mono (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (good g) (good (g + g))) ?_
  rintro M - ⟨⟨c, 𝒯, hg⟩, c₂, hTwoSpec, hg₂⟩ r 𝔮 𝔟 hAmbient hBorel a a' sl ha hw ha'
  have b := blockSumEmbedding g r M c 𝒯 hg
  obtain ⟨𝔥, hHSpec⟩ := (l.orbitEquiv g r g r).2.2.2 𝔮 𝔟 hAmbient ha.2.1 sl.le.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (hHSpec _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, hPiSpec⟩ := (b1 g r).2 g r M
  let 𝒜 : Set (MvPolynomial (PreservesUpper g r M × PreservesUpper g r M) ℂ) := {P | (Over F.AlgNumbers P ∧ ∃ n, P.IsHomogeneous n) ∧
    ∀ x y, IsAdmissibleExtension 𝔮 x → IsAdmissibleExtension hAmbient y → y ∈ lieLocus 𝔟 x → eval (fun k => co M x k.1 * co M y k.2) P = 0}
  have pp : ∀ P ∈ 𝒜, ∀ {x x' y y' : PreservesUpper g r M → ℂ}, NonzeroScalarProportional x x' → NonzeroScalarProportional y y' → eval (fun k => x k.1 * y k.2) P = 0 →
      eval (fun k => x' k.1 * y' k.2) P = 0 := by
    rintro P ⟨⟨-, n, hP⟩, -⟩ x _ y _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩ e
    rw [← mul_eq_zero_of_right ((s * t) ^ n) e, ← toFiltration_smul2 hP]
    congr 2
    exact funext fun k => mul_mul_mul_comm _ _ _ _
  have key : ∀ p ∈ siegelBlockMatrices g r, ∀ p' ∈ siegelBlockMatrices g r, (∀ P ∈ 𝒜, eval (fun k => co M p k.1 * co M p' k.2) P = 0) →
      ∃ γ ∈ degree_closure_realization g r M, ∃ γ' ∈ degree_closure_realization g r M, IsAdmissibleExtension 𝔮 (act2 γ.1 p) ∧ IsAdmissibleExtension hAmbient (act2 γ'.1 p') ∧
        act2 γ'.1 p' ∈ lieLocus 𝔟 (act2 γ.1 p) := fun p hp p' hp' h => by
    obtain ⟨z, hz, s, s0, e⟩ := exists_proportional_of_vanishing2 cl hg₂ a₂ ((blockSumEmbedding _ _ M c₂ hTwoSpec hg₂).off _ (((l.orbitEquiv g r g r).1 p p').1.2 ⟨hp, hp'⟩))
      fun n P hP o z => by
        rw [funext (hπ p hp p' hp')]
        refine (eval_rename (fun k => (π₁ k, π₂ k)) (fun k => co M p k.1 * co M p' k.2) P).symm.trans
          (h _ ⟨⟨over_rename2 o _, n, hP.rename_isHomogeneous⟩,
          fun x y a1 a2 a3 => (eval_rename _ _ P).trans ?_⟩)
        have := z _ (a₂.mem_lie_domain_iff_admissible.2 ((hHSpec _).2 ⟨x, y, rfl, a1, a2, a3⟩))
        rwa [funext (hπ x a1.1 y a2.1)] at this
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (hHSpec z).1 (a₂.mem_lie_domain_iff_admissible.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → co M p k * co M p' k' = s * (co M x k * co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := hPiSpec k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (projectively_equivalent_symm ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', hGammaSep⟩ := b.sep p' hp' y a2.1 (projectively_equivalent_symm ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, hGammaSep ▸ a2, e2 ▸ hGammaSep ▸ a3⟩
  constructor
  · intro 𝔲 D D₁ u c₀ i
    refine (G.f.hFieldTower _ (countable_ratioField _ _)).2.1 _ ((Set.countable_iUnion (ι := SubFamily (g + r)) (t := fun δ =>
      (fun y => D₁.θ y i / D₁.θ y c₀) '' {y | IsAdmissibleExtension 𝔮 (act2 δ.1 a) ∧ y ∈ lieLocus 𝔟 (act2 δ.1 a) ∧ IsAdmissibleExtension hAmbient y})
      fun δ => Set.Subsingleton.countable ?_).mono ?_)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact ratio_eq_of_proportional ((D₁.sep y' hy'.2.2.1 y hy.2.2.1).2 (mem_orbit_hull _
        ((l.indepBound g r 𝔮 𝔟 hAmbient 𝔲 hBorel _ y' sl u hy'.1 hy'.2.1 hy'.2.2).2.2.le ⟨hy.2.1, hy'.2.2.mem_lie_domain_iff_admissible.2 hy.2.2⟩))) _ _
    rintro _ ⟨σ, fx, rfl⟩
    have hFixAlg : ∀ t ∈ F.AlgNumbers, σ t = t := fun t h => fx t ((le_sup_left : F.AlgNumbers ≤ _) h)
    obtain ⟨p, -, -, c1⟩ := gc g r M hg.grading_rep.1 hg.is_galois_of_algebraic_alg_closed σ (hFixAlg _ (exp_inv_two_sq_mem_algebraic_numbers hg.grading_rep.1)) a ha.1
    obtain ⟨p', -, -, c2⟩ := gc g r M hg.grading_rep.1 hg.is_galois_of_algebraic_alg_closed σ (hFixAlg _ (exp_inv_two_sq_mem_algebraic_numbers hg.grading_rep.1)) a' ha'.1
    obtain ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ := key p c1.2.1 p' c2.2.1 fun P m => pp P m c1.2.2 c2.2.2 (by
      have := congrArg σ (m.2 a a' ha ha' hw)
      simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, hFixAlg _ (m.1.1 _)] at this ⊢
      exact this)
    obtain ⟨δ, hδ, x, hx, e⟩ := (D.sep a ha.1 _ a1.1).1 (projectively_equivalent_trans (projectively_equivalent_trans (proportional_of_fixing_ratio_field (D.discriminant_ne_zero_of_adjoint ha.1) fx)
      (transport_coords_to_theta D c1).2.2) (D.proportional_arithmetic_action G l hγ c1.2.1))
    have hDeltaProp := fixes_low_of_mem_level_group l hδ
    have w := locus_mono u _ (((eq_zero_of_posDef_adjoint_trace G l hDeltaProp ((l.subvar g r _ ((l.hOptimalInput g r).2.2.1 δ hDeltaProp).1).2.1 𝔲)).2.2 a ha.1).2.2.1.le
      ⟨x, hx, e.symm⟩)
    refine Set.mem_iUnion.2 ⟨δ, _, ⟨⟨arithmeticAction_mem_of_terms G l hDeltaProp ha.1, ha.2.1, ?_⟩, ⟨a3.1, ?_⟩, a2⟩, ?_⟩
    · simpa using sub_mem a1.2.2 (complex_lie_span_mono sl.le.1 w.2)
    · simpa using add_mem a3.2 w.2
    · rw [map_div₀]
      exact ratio_eq_of_proportional (projectively_equivalent_trans (transport_coords_to_theta D₁ c2).2.2 (D₁.proportional_arithmetic_action G l hγ' c2.2.1)) _ _
  · obtain ⟨𝒬, s, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒜).1
      (IsNoetherian.noetherian (Ideal.span 𝒜))
    refine ⟨𝒬, fun P h => (s h).1, fun p hp p' hp' => ⟨fun h => key p hp p' hp' fun P m =>
      (Ideal.span_le (I := RingHom.ker (eval _))).2 h (e.le (Submodule.subset_span m)), ?_⟩⟩
    rintro ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ P h
    exact pp P (s h) (projectively_equivalent_symm (((b.mem γ).1 hγ).2 p hp)) (projectively_equivalent_symm (((b.mem γ').1 hγ').2 p' hp')) ((s h).2 _ _ a1 a2 a3)

end MixedShimura2.C
