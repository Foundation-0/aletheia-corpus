/- Reading edition
Shows a Lie algebra of parabolic infinitesimal elements lies in a normalizing parabolic
hull with the same weakly special points, and proves equal dimensions and polynomial
relation statements.
-/

import P.Shimura.T.TransporterSubspacesAndCountableFields
import P.Shimura.M.MixedLocusSubvarietiesAndDimensions
import P.PureShimura.P.ProjectionLocusAlgebraicity

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.G
open PureShimura2 PureShimura2.L MixedShimura3.L MixedDatum MvPolynomial Matrix
open Siegel2.F (embed2 Closed2 formsOver)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : MixedDatum g} {l : B.L r}

theorem exists_parabolic_normalizing_hull (a : OptimalSubvarietyInputs) {𝔩 : Siegel2.Lie (g + r)} (p : ∀ A ∈ 𝔩, MixedShimura2.IsParabolicInfinitesimal A) : ∃ 𝔮 : Siegel2.Lie (g + r), (∀ A ∈ 𝔮, MixedShimura2.IsParabolicInfinitesimal A) ∧ 𝔩 ≤ 𝔮 ∧
    𝔮 ≤ 𝔩.normalizer ∧ ∀ T, MixedShimura2.TorsionMatrixCompatibility 𝔩 T ↔ MixedShimura2.IsAdmissibleExtension 𝔮 T := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.hMatrixInput g r).2.1
  exact ⟨𝔭 ⊓ 𝔩.normalizer, fun A h => (p1 A).1 h.1, le_inf (fun A h => (p1 A).2 (p A h)) 𝔩.le_normalizer, inf_le_right, fun T =>
    ⟨fun h => (p2 T h.1).1.admissible_inf_normalizer a.l h, fun h => (((a.l.hMatrixInput g r).2.2 T h.1).2.2.2.1 _ p).2 ((h.partner_le a.l).trans inf_le_right)⟩⟩
theorem depth_eq (a : OptimalSubvarietyInputs) (heights_statement_holds : FormCharacterization) {x x₁ : B.P r} (n : TorsionMatrixCompatibility l x) (n₁ : TorsionMatrixCompatibility l x₁) : hFinMod l x = hFinMod l x₁ := by
  obtain ⟨𝔮, -, cartanForm_map_one, complement_mul_add, mem_adjoin⟩ := exists_parabolic_normalizing_hull a n.1.2.1
  obtain ⟨hExtFirst, hExtSecond, -, s, -⟩ := a.l.minimalSubvarieties g r _ l.1 ⊥ _ ((mem_adjoin _).1 n₁.1) cartanForm_map_one complement_mul_add (bottom_generated_lie_le a _)
  obtain ⟨T, hTMem, hTwoMulDist, -⟩ := s.ex _ ((mem_adjoin _).1 n.1)
  obtain ⟨T', hTPrimeMem, hScaleLe, -⟩ := s.ex _ ((mem_adjoin _).1 n₁.1)
  have e2 := (a.l.indepBound g r _ _ _ ⊥ _ _ _ s (bottom_generated_lie_le a _) ((mem_adjoin _).1 n.1) hTMem hTwoMulDist).2.1
  have hProjProp := (a.l.indepBound g r _ _ _ ⊥ _ _ _ s (bottom_generated_lie_le a _) ((mem_adjoin _).1 n₁.1) hTPrimeMem hScaleLe).2.1
  have hMixedDim := ((mem_adjoin _).1 n.1).mixed_dim_eq_kernel_add_projected a.l ((mem_adjoin _).1 n₁.1)
  have hMixedDim2 := hTwoMulDist.mixed_dim_eq_kernel_add_projected a.l hScaleLe
  obtain ⟨c1, c2, -⟩ := projected_comap_dim_and_locus (B := B) a heights_statement_holds n.1
  obtain ⟨d1, d2, -⟩ := projected_comap_dim_and_locus (B := B) a heights_statement_holds n₁.1
  have finiteness_branch_of_auxiliary_results := periodCoordinate_le_of_compatible c1 d1.1
  have hDist20 := periodCoordinate_le_of_compatible d1 c1.1
  have hRankLe := periodCoordinate_le_of_compatible (mixed_projection_maps_locus_onto a heights_statement_holds n).1 n₁.2.1
  have hDimRel := periodCoordinate_le_of_compatible (mixed_projection_maps_locus_onto a heights_statement_holds n₁).1 n.2.1
  rw [L.mixed_dim_eq_kernel_add_projected a n.1.2.1, L.mixed_dim_eq_kernel_add_projected a n.1.2.1]; omega
theorem exists_sub {E E₂ : Datum2} {f f' : Fin E.n → Fin E₂.n} (i : L.LayeredIndex E₂ E f) (i' : L.LayeredIndex E₂ E f') {U : RationalSubspace E.n} (s : E.Sub U) :
    ∃ G, E₂.Sub G ∧ ∀ z, z ∈ project2 G ↔ (∀ x ∈ U, ad E.L ℝ (z ∘ f) *ᵥ countable_algebraicClosure_rat x ∈ project2 U) ∧ z ∘ f' - z ∘ f ∈ project2 U := by
  refine ⟨scaledBoxBudget f (norm2 E U U) ⊓ U.comap (LinearMap.funLeft ℚ ℚ f' - LinearMap.funLeft ℚ ℚ f),
    fun a u b v => ⟨i.sub2 (transporter_sub_of_le le_rfl) a u.1 b v.1, ?_⟩, fun z => ?_⟩
  · have u1 : a ∘ f' - a ∘ f ∈ U := u.2
    have v1 : b ∘ f' - b ∘ f ∈ U := v.2
    show (ad E₂.L ℚ a *ᵥ b) ∘ f' - (ad E₂.L ℚ a *ᵥ b) ∘ f ∈ U
    rw [i, i']
    convert add_mem (s _ u1 _ v1) (sub_mem (u.1 _ v1) (v.1 _ u1)) using 1
    show _ = _ + (ad E.L ℚ (a ∘ f) *ᵥ _ - ad E.L ℚ (b ∘ f) *ᵥ _)
    rw [ad_mul_vec_antisymm (b ∘ f)]
    simp only [ad_sub, sub_mulVec, mulVec_sub]; abel
  · rw [realSpan_inf, Submodule.mem_inf, mem_real_coordinate_comap_iff, mem_realSpan_transporter_iff]
    simp only [mem_real_span_iff_rho_add_central]
    refine and_congr_right fun _ => forall_congr' fun φ => Iff.of_eq (congrArg (· ∈ U) (funext fun k => ?_))
    simp [LinearMap.funLeft_apply]

theorem exists_polynomial_relations (a : OptimalSubvarietyInputs) (y₀ : AuxiliaryConstructionInputs) (rel : ProductCorrespondenceClosedOverField) : ForAllBaseCoordinates fun g r M _ _ B κ _ θ => ∀ c₀ (l : B.L r),
    ∃ 𝓡 : Finset (MvPolynomial ((MixedShimura2.PreservesUpper g r M × κ) ⊕ MixedShimura2.PreservesUpper g r M × κ) ℂ), ∀ p ∈ B.X r, ∀ q ∈ B.X r, stateAt (MixedShimura2.co M) θ p c₀ ≠ 0 →
      stateAt (MixedShimura2.co M) θ q c₀ ≠ 0 → ((∀ f ∈ 𝓡, eval (Sum.elim (embed2 (stateAt (MixedShimura2.co M) θ) c₀ p) (embed2 (stateAt (MixedShimura2.co M) θ) c₀ q)) f = 0) ↔
        ∃ y, TorsionMatrixCompatibility l y ∧ p ∈ levelOrbit M {y} ∧ q ∈ levelOrbit M (pairedLocus l y)) := fun g =>
  MixedShimura2.EventuallyOnPositiveMultiples.mono (MixedShimura2.EventuallyOnPositiveMultiples.conj2 (rel g) (a.b.stabilizer2 g)) fun M _ ⟨rel, mu⟩ r _ _ h3 B κ _ θ 𝒯 b c₀ l => by
  by_cases ex : ∃ y, TorsionMatrixCompatibility l y
  swap
  · exact ⟨{1}, fun p _ q _ _ _ => ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim,
      fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨x₁, n₁⟩ := ex
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨𝔮, q0, cartanForm_map_one, complement_mul_add, mem_adjoin⟩ := exists_parabolic_normalizing_hull a n₁.1.2.1
  obtain ⟨𝔥, hSubalgSpec⟩ := (a.l.orbitEquiv g r g r).2.2.2 _ l.1 𝔮 q0 cartanForm_map_one complement_mul_add le_rfl
  obtain ⟨E₂, e₂, h₂⟩ := y₀.pd B.E B.E
  obtain ⟨G, g1, g2⟩ := exists_sub (left_projection_preserves_bracket h₂) (right_projection_preserves_bracket h₂) n₁.2.2.1
  obtain ⟨T, t1, t2⟩ := rel h3 r _ _ 𝒟 𝒟 B B E₂ e₂ 𝔥 G _ _ _ _ _ _ ⊤ h₂ b b le_top (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    fun Y hY => by
      obtain ⟨T, T', e, a1, a2, a3⟩ := (hSubalgSpec Y).1 hY
      refine ⟨T, T', e, fun Z z Z' z' => (hSubalgSpec _).2 ⟨Z, Z', rfl, a1.mem_lie_domain_iff_admissible.1 (MixedShimura2.locus_mono (bottom_generated_lie_le a _) _ z),
        a2.mem_lie_domain_iff_admissible.1 (MixedShimura2.locus_mono (bottom_generated_lie_le a _) _ z'), z'.1, ?_⟩⟩
      simpa using sub_mem (add_mem (MixedShimura2.complex_lie_span_mono (bottom_generated_lie_le a _) z'.2) a3.2) (MixedShimura2.complex_lie_span_mono (bottom_generated_lie_le a _) z.2)
  have hRelIff : ∀ z z', ExplicitAbc B B e₂ 𝔥 G z z' ↔ TorsionMatrixCompatibility l z ∧ z' ∈ pairedLocus l z := fun z z' => by
    have hG2Apply := g2 (LinearGroup.prob e₂ (B.flipFirstBlock z) (B.flipFirstBlock z'))
    rw [paired_vector_comp_left, paired_vector_comp_right] at hG2Apply
    refine ⟨fun ⟨c1, c2, _, finiteness_branch_of_auxiliary_results⟩ => ?_, fun w => ⟨(hSubalgSpec _).2 ⟨_, _, rfl, (mem_adjoin _).1 w.1.1,
      ((mem_adjoin _).1 w.1.1).mem_lie_domain_iff_admissible.1 (MixedShimura2.locus_mono cartanForm_map_one _ w.2.1), w.2.1⟩, (h₂.2.1 _ _).2 ⟨w.1.2.1, w.2.2.1⟩, g1, hG2Apply.2 ⟨w.1.2.2.2, w.2.2.2⟩⟩⟩
    obtain ⟨T, T', e, a1, -, a3⟩ := (hSubalgSpec _).1 c1
    obtain ⟨rfl, rfl⟩ := pair_injective e
    obtain ⟨m1, hMemRight⟩ := (h₂.2.1 _ _).1 c2
    exact ⟨⟨(mem_adjoin _).2 a1, m1, n₁.2.2.1, (hG2Apply.1 finiteness_branch_of_auxiliary_results).1⟩, a3, hMemRight, (hG2Apply.1 finiteness_branch_of_auxiliary_results).2⟩
  obtain ⟨d, hd⟩ : ∃ d, ∀ i, (𝒟.α i).degree = d := (isEmpty_or_nonempty _).elim (fun h => ⟨0, h.elim⟩) fun ⟨i⟩ => ⟨_, fun k => (𝒟.hom k i).1⟩
  let monomialVars := fun i : Fin 𝒟.n × κ => rename (·, c₀.2) (monomial (𝒟.α i.1) (1 : ℂ)) * .X (c₀.1, i.2)
  have hStateProportional : ∀ p, stateAt (MixedShimura2.co M) θ p c₀ ≠ 0 → ∃ s, s ≠ 0 ∧ ∀ i, eval (embed2 (stateAt (MixedShimura2.co M) θ) c₀ p) (monomialVars i) = s * stateAt 𝒟.θ θ p i := fun p n =>
    have n := mul_ne_zero_iff.1 n
    ⟨_, mul_ne_zero (pow_ne_zero d (inv_ne_zero n.1)) (inv_ne_zero n.2), fun i => by
      rw [map_mul, eval_rename, eval_X, show embed2 (stateAt (MixedShimura2.co M) θ) c₀ p ∘ (·, c₀.2) = (MixedShimura2.co M p.1 c₀.1)⁻¹ • MixedShimura2.co M p.1 from
        funext fun k => (mul_div_mul_right _ _ n.2).trans (div_eq_inv_mul _ _), PureShimura2.G.hom (isHomogeneous_monomial _ (hd _)), eval_monomial,
        one_mul, show embed2 (stateAt (MixedShimura2.co M) θ) c₀ p (c₀.1, i.2) = _ from (mul_div_mul_left _ _ n.1).trans (div_eq_inv_mul _ _),
        mul_mul_mul_comm]
      rfl⟩
  choose! k P hP using t1
  obtain ⟨𝓡, hRelations2⟩ := PureShimura2.G.exists_finite_defining_subset2 ((fun F => bind₁ (fun i => rename Sum.inl (monomialVars i.1) * rename Sum.inr (monomialVars i.2)) (@P F)) '' T)
  refine ⟨𝓡, fun p hp q hq p0 q0 => (hRelations2 _).trans (Iff.trans ?_ ((Set.ext_iff.1 t2 (p, q)).symm.trans ?_))⟩
  · obtain ⟨s, s0, e⟩ := hStateProportional p p0
    obtain ⟨s', s1, e'⟩ := hStateProportional q q0
    refine Set.forall_mem_image.trans ((forall₂_congr fun F u => ?_).trans (and_iff_right ⟨hp, hq⟩).symm)
    simp only [MixedShimura2.eval_bind, map_mul, PureShimura2.G.eval_sumElim_rename_inl, PureShimura2.G.eval_rename2, e, e', mul_mul_mul_comm s]
    rw [congrFun (hP u).2.2 (p, q)]
    exact (iff_of_eq (congrArg (· = 0) (PureShimura2.G.hom (hP u).1 (s * s') _))).trans (mul_eq_zero.trans
      (or_iff_right (pow_ne_zero _ (mul_ne_zero s0 s1))))
  · simp only [Set.mem_setOf_eq, hRelIff]
    refine ⟨fun ⟨_, z, c1, z', c2, finiteness_branch_of_auxiliary_results, hDist20⟩ => ?_, fun ⟨y, c1, c2, finiteness_branch_of_auxiliary_results⟩ => ?_⟩
    · obtain ⟨_, rfl, d1, -⟩ := exists_mutual_orbit_mem a (Set.singleton_subset_iff.2 hp) c1
      obtain ⟨_, rfl, d2, -⟩ := exists_mutual_orbit_mem a (Set.singleton_subset_iff.2 hq) c2
      exact ⟨z, finiteness_branch_of_auxiliary_results, d1, orbit_hull_mono (Set.singleton_subset_iff.2 hDist20) d2⟩
    · obtain ⟨_, rfl, d1, -⟩ := exists_mutual_orbit_mem a (Set.singleton_subset_iff.2 (mem_domain_of_paired_point c1.1.1 c1.2.1)) c2
      obtain ⟨z', d2, d3, -⟩ := exists_mutual_orbit_mem a (fun z u => mem_domain_of_paired_point u.1.1 u.2.1) finiteness_branch_of_auxiliary_results
      exact ⟨⟨hp, hq⟩, _, d1, z', d3, c1, d2⟩
end MixedShimura3.G
