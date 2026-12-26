/- Reading edition
Shows that equal closed families share subvarieties and dimensions, builds an embedding
for the trivial unipotent part, and finds an arithmetic subgroup whose form families
differ in dimension by a constant.
-/

import P.Shimura.L.LocalExpansionAssembly
import P.Shimura.M.MixedLocusSubvarietiesAndDimensions

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsSaturated2
open Matrix PureShimura2 MixedShimura3 Set Module
open MixedShimura3.MixedDatum hiding up
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm ImportedModel NoetherianClosedSystem pointClosureOver)
open MixedShimura2.ProjectiveTransfer (closed_subset_ambient mem_closed_of_proportional)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r M : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} {Γ : Subgroup (IntGL n)}

theorem frameEquations {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} (e : Siegel2.F.Closed2 X 𝓕 = Siegel2.F.Closed2 X 𝓖) :
    Siegel2.F.Subvariety2 X 𝓕 = Siegel2.F.Subvariety2 X 𝓖 ∧ Siegel2.F.dim X 𝓕 = Siegel2.F.dim X 𝓖 ∧ (NoetherianClosedSystem X 𝓖 → NoetherianClosedSystem X 𝓕) := by
  have e1 : Siegel2.F.Subvariety2 X 𝓕 = Siegel2.F.Subvariety2 X 𝓖 := by unfold Siegel2.F.Subvariety2; rw [e]
  have e2 : Siegel2.F.chains2 X 𝓕 = Siegel2.F.chains2 X 𝓖 := by unfold Siegel2.F.chains2; rw [e1]
  exact ⟨e1, by unfold Siegel2.F.dim; rw [e2], fun n => ⟨by rw [e]; exact n.empty, by rw [e]; exact n.union, by rw [e]; exact n.wf,
    by rw [e2]; exact n.bdd⟩⟩
theorem sigma_mem_of_mem_domain (e : CoordinateRankEmbedding D μ₀ r B 𝔲) : ∀ μ ∈ MixedShimura3.hermitianDomain2 D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
theorem htPos2 : MixedShimura3.domain2 D μ₀ ⊤ = MixedShimura3.hermitianDomain2 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura2.L.mem_span_iff_functionals.2 fun _ => trivial
theorem change_support_weight_bound (hOrderAux : formClosureAndSeparation) (p : μ₀ ∈ MixedShimura3.periodPoints2 D) (e : CoordinateRankEmbedding D μ₀ r B 𝔲) (gp : e.IsLevelCompatible M Γ) {κ : Type} [Fintype κ] {θ : B.P r → κ → ℂ} {𝒯}
    (hFinMod : ImportedModel (B.X r) θ 𝒯) (par : ∀ x ∈ B.X r, ∀ z ∈ B.X r, NonzeroScalarProportional (θ x) (θ z) ↔ z ∈ MixedDatum.levelOrbit M (pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) x))
    (sf : ∀ x ∈ B.X r, x ∈ pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) x) (cS : Siegel2.F.Closed2 (B.X r) (coordForm θ) (MixedDatum.levelOrbit M (e.σ '' MixedShimura3.hermitianDomain2 D μ₀)))
    (coordinate_closed_implies_growth_closed : ∀ W, Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (coordForm fun μ => θ (e.σ μ)) W → Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (polynomialGrowthFunctions D μ₀) W)
    (hPrimeCase : ∀ W, Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) W → Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (coordForm fun μ => θ (e.σ μ)) W) :
    ImportedModel (MixedShimura3.hermitianDomain2 D μ₀) (fun μ => θ (e.σ μ)) 𝒯 ∧
      Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) = Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (coordForm fun μ => θ (e.σ μ)) := by
  have m := sigma_mem_of_mem_domain e
  have hl := (((hOrderAux _ D μ₀ p Γ gp.1).1 (MixedShimura3.hermitianDomain2 D μ₀)).1 ⟨∅, empty_subset _, by simp⟩).2
  refine ⟨⟨fun μ u => hFinMod.ne _ (m μ u), fun μ u => hFinMod.ratIndicator _ (m μ u), fun x x0 x1 hModelCond => ?_⟩, funext fun W => propext ⟨hPrimeCase W, fun c =>
    ((hOrderAux _ D μ₀ p Γ gp.1).1 W).2 ⟨coordinate_closed_implies_growth_closed W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := hl.le ⟨x, closed_subset_ambient c u, q⟩
      (mem_closed_of_proportional c (closed_subset_ambient c u) v ((par _ (m x (closed_subset_ambient c u)) _ (m y v)).2 ((gp.2.2 x (closed_subset_ambient c u) y v).2.2 q))).2 u)
        fun x u => ⟨x, u, HasLocalProductExpansion.equiv_refl x⟩⟩⟩⟩
  obtain ⟨τ, t, s, s0, rfl⟩ := hFinMod.image x x0 x1 fun k P h z => hModelCond k P h fun μ u => z _ (m μ u)
  obtain ⟨T, T1, hTEq⟩ := cS
  have o : τ ∈ MixedDatum.levelOrbit M (e.σ '' MixedShimura3.hermitianDomain2 D μ₀) := hTEq.ge ⟨t, fun f v => by
    obtain ⟨k, P, h, -, rfl⟩ := T1 v
    have := hModelCond k P h fun μ u => (hTEq.le (mem_orbit_hull ⟨μ, u, rfl⟩)).2 _ v
    rwa [MixedShimura2.toFiltration_smul2 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)] at this⟩
  obtain ⟨γ, b, δ, b', _, ⟨μ, u, rfl⟩, q⟩ := o
  obtain ⟨s', hMem, e'⟩ := (par _ (m μ u) _ t).2 ⟨γ, b, δ, b', _, sf _ (m μ u), q⟩
  exact ⟨μ, u, s * s', mul_ne_zero s0 hMem, by rw [e', mul_smul]⟩
theorem special_bot : MixedShimura2.Special2.depth4 (⊥ : MixedShimura2.Sub r) := fun S u => by rw [show S = 0 from u]; exact isSymm_zero
def embeddingToBot (a : OptimalSubvarietyInputs) (e : CoordinateRankEmbedding D μ₀ r B 𝔲) : CoordinateRankEmbedding D.trivialValue2 μ₀ r B ⊥ :=
  ⟨e.ρ, e.α, e.σ, ⟨special_bot, fun _ => ⟨fun h => ⟨0, zero_mem _, ((LieSubalgebra.mem_bot _).1 (bottom_generated_lie_le a ⊥ h)).trans (map_zero _).symm⟩,
    fun ⟨x, u, h⟩ => by rw [h, show x = 0 from u, map_zero]; exact zero_mem _⟩⟩, e.monoElt, e.inj, e.pt, e.col, e.localShiftPoint⟩
theorem lie_domain_cover_of_algebraicity (a : OptimalSubvarietyInputs) (heights_statement_holds : FormCharacterization) {x z : B.P r} (hp : x ∈ B.X r) (v : z ∈ pairedLocus (MixedShimura2.modular_uniform_below_budget g (⊥ : MixedShimura2.Sub r), ⊥) x) : z = x := by
  obtain ⟨v1, v2⟩ := (mem_vertical_locus_iff a heights_statement_holds special_bot hp).1 v
  obtain ⟨S, s1, s2⟩ := (((a.l.hMatrixInput g r).2.2 _ hp.1).2.2.2.2.2 _ special_bot).2.2.2.le v1
  have : S = 0 := by simpa [MixedShimura2.baseChangeSubmodule] using s1
  exact Prod.ext (by rw [s2, this]; simp [MixedShimura2.idempotent_combination_mul]) v2

theorem exists_lattice_dim_shift_of_bot (a : OptimalSubvarietyInputs) (heights_statement_holds : FormCharacterization) (thetaBase : ThetaBaseExistence) (l1 : SpecialSubvarietyAxioms) (emb : coordinateEmbeddingExists) (domainCorr : embeddingDomainCorrespondence) (hOrderAux : formClosureAndSeparation) (grp : compatibleLevelsExist) (coordinate_closed_implies_growth_closed : CoordinateClosedImpliesGrowthClosed) (hPrimeCase : FormClosedImpliesCoordinateClosed)
    (mod : ProductModelAndOrbitCriterion) (alg : SliceSubvarietyAndDimension) (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (p : μ₀ ∈ MixedShimura3.periodPoints2 D) : ∃ Γ₀, MixedShimura3.IsArithmeticSubgroup D μ₀ Γ₀ ∧
      NoetherianClosedSystem (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ₀) ∧ NoetherianClosedSystem (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ₀) ∧ ∃ c, ∀ W,
        Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ₀) W → Siegel2.F.Subvariety2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ₀) W →
          Siegel2.F.dim (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ₀) W = Siegel2.F.dim (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ₀) W + c := by
  classical
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := HasLocalProductExpansion.level2 (HasLocalProductExpansion.level2 (HasLocalProductExpansion.level2 (quadratic_limit_of_bounded_defect g) (grp n D μ₀ p g r B 𝔲 e)) (HasLocalProductExpansion.level2 (coordinate_closed_implies_growth_closed g) (hPrimeCase g)))
    (HasLocalProductExpansion.level2 (HasLocalProductExpansion.level2 (mod g) (alg g)) (a.b.stabilizer2 g))
  have hThreeDvd := dvd_mul_right 3 M
  obtain ⟨⟨⟨quadratic_limit_of_bounded_defect, Γ₀, gp⟩, coordinate_closed_implies_growth_closed, hPrimeCase⟩, ⟨mod, alg⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨_, θ, 𝒯, bs⟩ := thetaBase B.D _ (mul_pos three_pos M0) hThreeDvd
  obtain ⟨l1, hModelIff⟩ := l1 g r B
  have sf := fun 𝔲 y x h => ((hModelIff _ _).2 (l1 𝔲 y x h).2.1).1
  have K : ∀ (D : ActionCompatibilityData n) 𝔲 (e : CoordinateRankEmbedding D μ₀ r B 𝔲) (𝒟 : MixedShimura2.AsympMonotone g r (3 * M) 𝔲), μ₀ ∈ MixedShimura3.periodPoints2 D → e.IsLevelCompatible (3 * M) Γ₀ →
      ((∃ 𝒯, ImportedModel (MixedShimura3.hermitianDomain2 D μ₀) (fun μ => stateAt 𝒟.θ θ (e.σ μ)) 𝒯) ∧
        Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ₀) = Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (coordForm fun μ => stateAt 𝒟.θ θ (e.σ μ))) ∧
      ∀ μ ∈ MixedShimura3.hermitianDomain2 D μ₀, pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) (e.σ μ) ⊆ e.σ '' MixedShimura3.hermitianDomain2 D μ₀ := fun D 𝔲 e 𝒟 p gp => by
    obtain ⟨⟨modelData, hFinMod⟩, par⟩ := mod r 𝔲 𝒟 hThreeDvd B _ _ _ bs
    have d3 := (domainCorr n D μ₀ p g r B 𝔲 e).2.2.1 ⊤ fun _ _ _ _ => trivial
    rw [htPos2] at d3
    obtain ⟨k1_2, k2, hLower8⟩ := d3 μ₀ (mem_connectedComponentIn p)
    have cS := (alg r 𝔲 𝒟 hThreeDvd B _ _ _ bs _ _ ((hModelIff _ _).1 k1_2).1 (k2 le_top)).1.1
    rw [hLower8] at cS
    obtain ⟨cartanForm_map_one, complement_mul_add⟩ := change_support_weight_bound hOrderAux p e gp hFinMod par (sf 𝔲 e.hyPolar.1) cS (coordinate_closed_implies_growth_closed r 𝔲 𝒟 hThreeDvd B _ _ _ bs n D μ₀ e Γ₀ p gp)
      (hPrimeCase r 𝔲 𝒟 hThreeDvd B _ _ _ bs n D μ₀ e Γ₀ p gp)
    refine ⟨⟨⟨_, cartanForm_map_one⟩, complement_mul_add⟩, fun μ u => ?_⟩
    obtain ⟨k1_2, k2, hLower8⟩ := d3 μ u
    have := (((hModelIff _ _).2 (l1 𝔲 e.hyPolar.1 _ (sigma_mem_of_mem_domain e μ u)).2.1).2.2.2 _ ((hModelIff _ _).1 k1_2).1).2.1
    rw [inf_eq_left.2 (show (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) ≤ e.hLabelCoord ⊤ from ⟨k2 le_top, bot_le⟩)] at this
    exact this.le.trans (inter_subset_right.trans hLower8.le)
  have m := sigma_mem_of_mem_domain e
  obtain ⟨𝒟⟩ := mu r 𝔲 e.hyPolar.1
  obtain ⟨baseWitness⟩ := mu r ⊥ special_bot
  obtain ⟨⟨⟨modelMap, m₁⟩, e₁⟩, w₁⟩ := K D 𝔲 e 𝒟 p gp
  obtain ⟨⟨⟨baseModelMap, m₀⟩, e₀⟩, -⟩ := K D.trivialValue2 ⊥ (embeddingToBot a e) baseWitness p ⟨gp.1, gp.2.1, fun μ u μ' u' => ⟨(gp.2.2 μ u μ' u').1,
    (Eq.to_iff (congrArg (fun Z => e.σ μ' ∈ MixedDatum.levelOrbit (3 * M) Z) (eq_singleton_iff_unique_mem.2
      ⟨sf ⊥ special_bot _ (m μ u), fun z v => lie_domain_cover_of_algebraicity a heights_statement_holds (m μ u) v⟩))).trans (gp.2.2 μ u μ' u').1⟩⟩
  change ImportedModel (MixedShimura3.hermitianDomain2 D μ₀) (fun μ => stateAt baseWitness.θ θ (e.σ μ)) baseModelMap at m₀
  change Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ₀) = Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (coordForm fun μ => stateAt baseWitness.θ θ (e.σ μ)) at e₀
  refine ⟨Γ₀, gp.1, (frameEquations e₁).2.2 (a.G.f.hFieldInput _ _ _ _ _ m₁).1, (frameEquations e₀).2.2 (a.G.f.hFieldInput _ _ _ _ _ m₀).1, finrank ℚ 𝔲, fun W c w => ?_⟩
  have hl := (((hOrderAux _ D μ₀ p Γ₀ gp.1).1 W).1 c).2
  rw [(frameEquations e₀).1] at w
  rw [e₁] at c
  rw [(frameEquations e₀).2.1, (frameEquations e₁).2.1]
  obtain ⟨t₀, g₀⟩ := exists_finite_field_parameters_for_dim a.G a.k m₀
  obtain ⟨t₁, g₁⟩ := exists_finite_field_parameters_for_dim a.G a.k m₁
  obtain ⟨s, c'⟩ := ((a.G.f.hBinaryInput _ _ _ _).1 W c).1
  obtain ⟨_, _, K, -, k2, hLower8, -, -, hKProp⟩ := MixedShimura2.exists_countable_closed_field (s ∪ (t₀ ∪ t₁))
  simp only [Finset.coe_union, Set.union_subset_iff] at hKProp
  obtain ⟨q, cartanForm_map_one, complement_mul_add⟩ := (a.G.f.binaryTag _ _ _ _ _ m₀).1 W K w (Set.countable_coe_iff.1 hLower8)
  have hq := (complement_mul_add cartanForm_map_one).1
  obtain ⟨hKFirst, hKSecond⟩ := (quadratic_limit_of_bounded_defect r 𝔲 𝒟 hThreeDvd B _ _ _ bs).2.1 K
  obtain ⟨hBaseKFirst, hBaseKSecond⟩ := (quadratic_limit_of_bounded_defect r ⊥ baseWitness hThreeDvd B _ _ _ bs).2.1 K
  have lo : ∀ {κ : Type} (Θ : B.P r → κ → ℂ), ∀ μ ∈ MixedShimura3.hermitianDomain2 D μ₀,
      μ ∈ pointClosureOver (MixedShimura3.hermitianDomain2 D μ₀) (fun μ => Θ (e.σ μ)) K q ↔ e.σ μ ∈ pointClosureOver (B.X r) Θ K (e.σ q) := fun Θ μ u =>
    ⟨fun h => ⟨m μ u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩,
      fun h => ⟨u, by rintro _ ⟨k, P, p1, p2, rfl⟩ z; exact h.2 _ ⟨k, P, p1, p2, rfl⟩ z⟩⟩
  have i0 := MixedShimura2.point_closure_subset_of_mem_closed ((hBaseKFirst _).2 ⟨MixedShimura2.locus_closed _ _ _ (e.σ q), fun x u z v => (lie_domain_cover_of_algebraicity a heights_statement_holds u.1 v).symm ▸ u⟩) (MixedShimura2.mem_own_locus _ _ (m q hq))
  have hSigmaProp := MixedShimura2.point_closure_subset_of_mem_closed ((hKFirst _).1 (MixedShimura2.locus_closed _ _ _ (e.σ q))).1 (MixedShimura2.mem_own_locus _ _ (m q hq))
  have j : pointClosureOver (MixedShimura3.hermitianDomain2 D μ₀) (fun μ => stateAt baseWitness.θ θ (e.σ μ)) K q ⊆ pointClosureOver (MixedShimura3.hermitianDomain2 D μ₀) (fun μ => stateAt 𝒟.θ θ (e.σ μ)) K q :=
    fun μ u => (lo _ μ u.1).2 (hSigmaProp (i0 ((lo _ μ u.1).1 u)))
  have j' := MixedShimura2.point_closure_subset_of_mem_closed (MixedShimura2.closed_of_coeff_set_subset (Subfield.closure_le.2 hKProp.1) c') cartanForm_map_one
  have r1 := (hKSecond _ (m q hq)).2.2 fun z v => by
    obtain ⟨μ, u, rfl⟩ := w₁ q hq v
    exact i0 ((lo _ μ u).1 (complement_mul_add (hl.le ⟨q, cartanForm_map_one, (gp.2.2 q hq μ u).2.1 (mem_orbit_hull v)⟩)))
  have hBasePointProp := hBaseKSecond _ (m q hq)
  have d0 := (g₀ K k2 hKProp.2.1 q hq).2
  have d1 := (g₁ K k2 hKProp.2.2 q hq).2
  rw [← complement_mul_add.antisymm (j.trans j')] at d0
  rw [← (complement_mul_add.trans j).antisymm j'] at d1
  rw [finrank_bot, add_zero] at hBasePointProp
  exact d0.trans ((hBasePointProp.1.antisymm hBasePointProp.2.1).trans (r1.trans (congrArg (· + _) d1.symm)))

end ShimuraComponentBounds.IsSaturated2
