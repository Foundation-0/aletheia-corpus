/- Reading edition
For an inclusion of arithmetic subgroups, a set closed for the larger
group stays closed for the smaller group. Each optimal subset for
the larger group is a union of optimal subsets for the smaller one.
-/

import P.SpecialSubvarieties.F.FinitenessStatementInterfaces
import P.SpecialSubvarieties.S.SecondaryBranchFullAssembly
import P.Shimura.B.BoundedFormsAndSubgroupDescent

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Q.OptimalDescentProof
open Set Pointwise PureShimuraBounds2.B.LayeredIndex
section
variable {G A : Type} [Group G] [MulAction G A] {Λ Γ : Subgroup G} {T T' : Finset G} {j j' : ℕ} {C C' C'' S S' S'' : Set A → Prop}
  {K K' K'' : ℕ → Set A → Prop} {V W y : Set A}
theorem isOptimal_orbit_iff (q : DescentData Λ T j C C' S S' K K') (v : C' V) (a : ShiftedBaseIndex C y) : IsOptimal2 C' S' V (hbMem Λ y) ↔ IsOptimal2 C S V y :=
  ⟨fun o => ⟨a, subset_gamma_orbit.trans o.2.1, fun _ b c d => q.defect_gamma_orbit a ▸ q.defect_gamma_orbit b ▸ o.2.2 _ (q.sbo b) (q.lowerTail b a.1 c) ((gammaOrbit_mono d).trans (q.inv v))⟩,
    fun o => ⟨q.sbo a, (gammaOrbit_mono o.2.1).trans (q.inv v), fun Y c d e => by
      obtain ⟨u, u1, rfl⟩ := q.composeLeft c
      obtain ⟨t, m, l⟩ := q.selectionMatrix a u1.1 (subset_gamma_orbit.trans d.1)
      have s := q.irreducible_smul (q.t t m) u1
      rw [← gammaOrbit_smul (W := u) (q.t t m)] at d e ⊢
      rw [q.defect_gamma_orbit a, q.defect_gamma_orbit s]
      exact o.2.2 _ s ⟨l, fun z => d.2 (gammaOrbit_mono z)⟩ (subset_gamma_orbit.trans e)⟩⟩
theorem optimal_descent_of_subgroup (q : DescentData Γ T j C C' S S' K K') (q' : DescentData Λ T' j' C C'' S S'' K K'') (l : Λ ≤ Γ) (v : C' V) :
    C'' V ∧ ∀ W, IsOptimal2 C' S' V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, IsOptimal2 C'' S'' V W₀) ∧ W = Set.sUnion 𝒲 := by
  have m : ∀ Y : Set A, hbMem Λ Y ⊆ hbMem Γ Y := fun _ _ ⟨γ, g, z⟩ => ⟨γ, l g, z⟩
  have v' : C'' V := ((m V).trans (q.inv v)).antisymm subset_gamma_orbit ▸ q'.co (q.permutationTags v)
  refine ⟨v', fun W o => ?_⟩
  obtain ⟨y, a, rfl⟩ := q.composeLeft o.1
  refine ⟨(fun γ => hbMem Λ (γ • y)) '' (Γ : Set G), ?_, Subset.antisymm ?_ (sUnion_subset ?_)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (isOptimal_orbit_iff q' v' (q.irreducible_smul g a)).2 ((isOptimal_orbit_iff q v (q.irreducible_smul g a)).1 ((gammaOrbit_smul (W := y) g).symm ▸ o))
  · rintro _ ⟨γ, g, x, b, rfl⟩
    exact ⟨_, ⟨γ, g, rfl⟩, subset_gamma_orbit (smul_mem_smul_set b)⟩
  · rintro _ ⟨γ, g, rfl⟩
    exact (m _).trans_eq (gammaOrbit_smul g)
end
open PureShimura2 MixedShimura3 MixedShimura3.FormDescent ShimuraComponentBounds.IsSaturated2
open Siegel4.FiniteIndexZilberPink (subset_of_closed3 dim_saturation chains_eq_of_saturated chains_mono exists_preimage_optimal)

theorem optimal_subgroup_descent (aut : MixedShimura3.domainAutomorphismProperties) (sp : distinguishedSetsAreSubvarieties) (noetherian3 : FormsNoetherian) {n : ℕ} {D : ActionCompatibilityData n} {μ₀} (p : μ₀ ∈ MixedShimura3.periodPoints2 D) {Λ Γ V} (l : Λ ≤ Γ)
    (a : MixedShimura3.IsArithmeticSubgroup D μ₀ Λ) (b : MixedShimura3.IsArithmeticSubgroup D μ₀ Γ) (v : MixedShimura2.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) V) :
    MixedShimura2.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Λ) V ∧ ∀ W, OptimalWithin2 D μ₀ Γ V W → ∃ 𝒲, (∀ W₀ ∈ 𝒲, OptimalWithin2 D μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲 := by
  have c : productCoeff.KernelTestBounds D μ₀ := ⟨(aut _ D μ₀ p).1, fun μ u => ((aut _ D μ₀ p).2.1 μ u).1, fun _ => PeriodFrames.exists_frame_of_mem_domain aut p, fun _ _ _ => PeriodFrames.exists_invertible_frame_change aut p⟩
  have i : ∀ {Γ}, MixedShimura3.IsArithmeticSubgroup D μ₀ Γ → ∃ i, Index2 D μ₀ Γ i := fun ⟨x, T, f, t⟩ =>
    ⟨_, x, f.toFinset, le_rfl, fun γ g => (t γ g).imp fun _ z => ⟨f.mem_toFinset.2 z.1, z.2⟩⟩
  obtain ⟨N, n1, hNArithmetic, hNormal⟩ := (aut _ D μ₀ p).2.2 Γ Λ b a
  obtain ⟨_, i0⟩ := i hNArithmetic
  obtain ⟨_, hSpecB⟩ := i b
  obtain ⟨_, hSpecA⟩ := i a
  obtain ⟨P, -, u⟩ := exists_subgroup_transfer_data c hNormal aut sp noetherian3 p i0 hSpecB (n1.trans inf_le_left)
  obtain ⟨Q, -, q⟩ := exists_subgroup_transfer_data c hNormal aut sp noetherian3 p i0 hSpecA (n1.trans inf_le_right)
  let := hMeasA2 n
  exact optimal_descent_of_subgroup u q l v

theorem opt (a : OptimalSubvarietyInputs) (formChar : FormCharacterization) (thetaBase : ThetaBaseExistence) (l1 : SpecialSubvarietyAxioms) (emb : coordinateEmbeddingExists) (domainCorr : embeddingDomainCorrespondence) (convex_frame_parametrization : convexFrameParametrization) (aut : MixedShimura3.domainAutomorphismProperties) (formClosureSep : formClosureAndSeparation) (grp : compatibleLevelsExist)
    (coordinate_closed_implies_growth_closed : CoordinateClosedImpliesGrowthClosed) (formClosedToCoord : FormClosedImpliesCoordinateClosed) (auxInput4 : distinguishedSetsAreSubvarieties) (mod : ProductModelAndOrbitCriterion) (alg : SliceSubvarietyAndDimension) (coordComparison : CoordinateComparisonAndActionGraphs) : OptimalSubgroupDescent := fun n D μ₀ p Λ' Γ V le a'' a' v => by
  have c := productCoeff.hcLe2 convex_frame_parametrization aut p
  have n1 := a.G.f.hNSucc
  obtain ⟨Γ₀, a₀, n₁, n₀, k, du⟩ := exists_lattice_dim_shift_of_bot a formChar thetaBase l1 emb domainCorr formClosureSep grp coordinate_closed_implies_growth_closed formClosedToCoord mod alg coordComparison p
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a' a₀
  have c₁ := HasLocalProductExpansion.period_representation_of_normal_subgroup aut formClosureSep p a₀ b (l.trans inf_le_right) nm
  have c₁' := HasLocalProductExpansion.period_representation_of_normal_subgroup aut formClosureSep p a' b (l.trans inf_le_left) nm
  have c₀ := HasLocalProductExpansion.period_representation_of_normal_subgroup (D := D.trivialValue2) aut formClosureSep p a₀ b (l.trans inf_le_right) nm
  have hAutSpec := HasLocalProductExpansion.period_representation_of_normal_subgroup (D := D.trivialValue2) aut formClosureSep p a' b (l.trans inf_le_left) nm
  have o₁ := c₁.closed_set_dimension_axioms n₁.wf n₁.bdd
  have hBaseCondition := c₀.closed_set_dimension_axioms n₀.wf n₀.bdd
  have st := c.closed_iff_bot_closed_and_hull a'
  have op : ∀ W, OptimalWithin2 D μ₀ Γ V W → OptimalWithin2 D.trivialValue2 μ₀ Γ V W := fun W o => optimal_transfer_of_closed_le (X := MixedShimura3.hermitianDomain2 D μ₀) (𝓕 := MixedShimura3.forms2 D.trivialValue2 μ₀ Γ)
    (𝓖 := MixedShimura3.forms2 D μ₀ Γ) (SubFamily := MixedShimura3.IsSpecialSet D.trivialValue2 μ₀ Γ) (ReducedFourVertexData := MixedShimura3.IsSpecialSet D μ₀ Γ) (c := k) (fun W w => ((st W).1 w).1)
    (fun _ => subvariety_of_bot c a') (fun W w => by
      obtain ⟨Y, y, rfl⟩ := exists_preimage_optimal c₁'.cl n1 o₁ c₁'.act c₁'.finite_top w
      have hPointCondition := subvariety_of_bot c b y
      exact ⟨(dim_saturation hAutSpec.cl n1 hBaseCondition hAutSpec.act hAutSpec.finite_top hPointCondition).trans ((dim_saturation c₀.cl n1 hBaseCondition c₀.act c₀.finite_top hPointCondition).symm.trans
        ((du _ (c₁.sub2 y).1 (c₀.sub2 hPointCondition)).trans (congrArg (· + k) ((dim_saturation c₁.cl n1 o₁ c₁.act c₁.finite_top y).trans
          (dim_saturation c₁'.cl n1 o₁ c₁'.act c₁'.finite_top y).symm)))), hBaseCondition.bdd.mono ((chains_eq_of_saturated hAutSpec.cl n1 hBaseCondition hAutSpec.act hAutSpec.finite_top
            (Siegel4.FiniteIndexZilberPink.orbit_orbit_of_le hAutSpec.act (subset_of_closed3 y.1)).subset).subset.trans (chains_mono (subset_of_closed3 w.1)))⟩)
    ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, htPos2.ge (mem_connectedComponentIn p)⟩, by
      rw [htPos2, ((st (MixedShimura3.hermitianDomain2 D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2]⟩
    (fun S s => ⟨heightLeftTail_of_bot aut p s, auxInput4 _ D μ₀ p Γ S a' s⟩)
    (fun S W s w l => w.2.1.elim fun μ m => left_tail_of_bot_of_stable aut p a' s (HasLocalProductExpansion.stable_of_hull_eq ((st W).1 w.1).2) m (subset_of_closed3 w.1 m) l) v o
  have h := optimal_subgroup_descent aut auxInput4 (forms_noetherian_of_embedding a.b.stabilizer2 thetaBase emb grp formClosedToCoord aut formClosureSep) (D := D.trivialValue2) p le a'' a' ((st V).1 v).1
  exact ⟨h.1, fun W o => h.2 W (op W o)⟩

end ShimuraComponentBounds.Q.OptimalDescentProof
