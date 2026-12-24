/- Reading edition
Checks that i times the identity lies in the period domain and that the orbit equivalence
is reflexive. It then combines the component model statements into joint domain models and
the final optimal-subvariety conclusions.
-/

import P.Shimura.H.HermitianDomainModelStatements
import P.Shimura.E.ExplicitLieDatumExamples
import P.Shimura.Z.ZilberPinkTransferAlongMaps
import P.Shimura.E.EmbeddingDomainsAndTangentDimensions
import P.MixedShimura.P.ProjectiveClosedSetTransfer
import P.MixedShimura.M.MixedTransferStatementDef

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.FinalAssembly
open Matrix Complex PureShimura2 Set
open Siegel2 (MatrixFamily CoordinateFamily SubFamily)
open MixedShimura2 (siegelBlockMatrices)

theorem i_smul_one_mem_domain (g r : ℕ) : I • (1 : CoordinateFamily (g + r)) ∈ siegelBlockMatrices g r := by
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : CoordinateFamily (g + r))).submatrix (Fin.castAdd r) (Fin.castAdd r) = I • (1 : CoordinateFamily g) from
    Matrix.ext fun i j => by simp [one_apply, (Fin.castAdd_injective g r).eq_iff]]
  refine ⟨isSymm_one.smul I, ?_⟩
  rw [show (I • (1 : CoordinateFamily g)).map im = 1 from Matrix.ext fun i j => by by_cases h : i = j <;> simp [one_apply, h]]
  exact PosDef.one

theorem exists_period_lift2 (a : OptimalSubvarietyInputs) {n g r : ℕ} {𝔲 : MixedShimura2.Sub r} {D : ActionCompatibilityData n} {ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ} (p : RepresentationData 𝔲 D ρ)
    {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) : ∃ μ, IsSiegelLift ρ T μ := by
  obtain ⟨𝔭, q, s⟩ := (a.l.hMatrixInput g r).2.1
  obtain ⟨x, e⟩ := (Submodule.span_le (p := LinearMap.range (growthRate ρ ℂ))).2 (by
    rintro _ ⟨A, m, rfl⟩
    obtain ⟨x, rfl⟩ := (p.mem_range_ev_iff_is_symm A).1 ((q A).1 m)
    exact ⟨_, EmbeddingDomains.complexification_apply_rat_cast ρ x⟩) (s T h).1.2.2
  exact ⟨(2 * I)⁻¹ • x, h, by rw [map_smul, smul_inv_smul₀ (by simp), e]⟩

theorem eqv_refl4 {n : ℕ} (D : ActionCompatibilityData n) (Γ : Subgroup (IntGL n)) (μ : Vec2 n ℂ) : Eqv D Γ μ μ :=
  ⟨1, one_mem _, 0, zero_mem _, by
    rw [L.ad_zero, add_zero, mul_one, show (1 : IntGL n).1.map (Int.cast : ℤ → ℂ) = 1 from L.cast_integral_matrix_one, one_mulVec]⟩

theorem exists_domain_model_of_inputs (a : OptimalSubvarietyInputs) (chartData2 : HasRationalLieModels) (fiberPoint : ScalarExtendedLieEmbedding) (pt : DomainPointsHaveHermitianLifts) (admissible_of_index : sourceThreeBounds) (fr : AnalyticFrameCoordinates) (c1 : PointMorphisms) (c2 : hTwoLeC) (frameEquations : BoundedDefiningMatrices) (hOrderAux : formClosureAndSeparation) :
    HasArithmeticDomainModel := fun g => by
  obtain ⟨M₀, M0, go⟩ := a.b.frobBase g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 => ?_⟩
  obtain ⟨c, 𝒯, go⟩ := go M m0 m1
  have hGoodData := a.b.hMLeB2 g r M c 𝒯 go
  obtain ⟨n, D, ρ, p⟩ := chartData2 g r 𝔲 𝒟.symm
  choose! ε hε using fun T => exists_period_lift2 a p (T := T)
  have u1 : ∀ {T μ}, IsSiegelLift ρ T μ → ε T = μ := fun h => (fiberPoint n g r 𝔲 D ρ p ℂ).1
    (smul_right_injective _ (show 2 * I ≠ 0 by simp) ((hε _ h.1).2.symm.trans h.2))
  have hUniqueT : ∀ {T T' μ}, IsSiegelLift ρ T μ → IsSiegelLift ρ T' μ → T = T' := fun h h' =>
    MixedShimura2.LocalUniformization.eq_of_graph_eq (a.l.hMFourth g r _ h.1).1 (a.l.hMFourth g r _ h'.1).1 (h.2.trans h'.2.symm)
  have h₀ := hε _ (i_smul_one_mem_domain g r)
  generalize ε (I • 1) = μ₀ at h₀
  obtain ⟨p0, p1⟩ := pt n g r 𝔲 D ρ _ _ p h₀
  obtain ⟨Γ, ar, im⟩ := admissible_of_index n g r 𝔲 D ρ _ _ p h₀ (MixedShimura2.degree_closure_realization g r M) (fun β h => ((hGoodData.mem β).1 h).1)
    (hGoodData.fin.imp fun G h β b => (h β b).2)
  replace c1 := c1 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace c2 := c2 n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im 𝒟
  obtain ⟨e1, e2⟩ := frameEquations n g r 𝔲 D ρ _ _ p h₀ M c 𝒯 Γ go im
  replace hOrderAux := (hOrderAux n D μ₀ p0 Γ ar).1
  have hEpsMem : ∀ T ∈ siegelBlockMatrices g r, ε T ∈ hermitianDomain2 D μ₀ := fun T h => (p1 _).2 ⟨T, hε T h⟩
  have hEpsInjOn : InjOn ε (siegelBlockMatrices g r) := fun T h T' h' e => hUniqueT (hε T h) (e ▸ hε T' h')
  have hEpsImage : ∀ S ⊆ siegelBlockMatrices g r, ε '' S = {μ | ∃ T ∈ S, IsSiegelLift ρ T μ} := fun S s => Set.ext fun μ =>
    ⟨fun ⟨T, t, e⟩ => ⟨T, t, e ▸ hε T (s t)⟩, fun ⟨T, t, e⟩ => ⟨T, t, u1 e⟩⟩
  have om : ∀ 𝔥 T, Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus 𝔥 T) ⊆ siegelBlockMatrices g r := by
    rintro 𝔥 T _ ⟨γ, b, T', t, rfl⟩
    exact MixedShimura2.arithmeticAction_mem_of_terms a.G a.l ((hGoodData.mem γ).1 b).1 t.1
  refine ⟨n, D, μ₀, Γ, ε, p0, ar, ⟨hEpsMem, hEpsInjOn, fun μ m => ((p1 μ).1 m).imp fun T t => ⟨t.1, u1 t⟩⟩, (fr n g r 𝔲 D ρ _ _ p h₀).1,
    fun T h T' h' => (e1 T _ _ (hε T h)).trans ⟨fun ⟨T'', t, e⟩ => hUniqueT e (hε T' h') ▸ t, fun t => ⟨T', t, hε T' h'⟩⟩,
    fun W w => ⟨?_, fun h => ?_⟩, ?_, fun S' s => ?_⟩
  · rintro ⟨𝒮, s, rfl⟩
    refine (hOrderAux _).2 ⟨⟨{F ∈ polynomialGrowthFunctions D μ₀ | ∃ f ∈ 𝒮, ∀ T μ, IsSiegelLift ρ T μ → F μ = f T}, fun F h => h.1, Set.ext fun μ => ⟨?_, fun h => ?_⟩⟩,
      Subset.antisymm ?_ fun μ h => ⟨μ, h, eqv_refl4 D Γ μ⟩⟩
    · rintro ⟨T, t, rfl⟩
      exact ⟨hEpsMem T t.1, fun F ⟨_, f, b, e⟩ => (e T _ (hε T t.1)).trans (t.2 f b)⟩
    · obtain ⟨T, t⟩ := (p1 μ).1 h.1
      refine ⟨T, ⟨t.1, fun f b => ?_⟩, u1 t⟩
      obtain ⟨F, k, e⟩ := c2 f (s b)
      exact (e T μ t).symm.trans (h.2 F ⟨k, f, b, e⟩)
    · rintro μ ⟨_, ⟨T, t, rfl⟩, e⟩
      obtain ⟨T', o, t'⟩ := (e1 T _ μ (hε T t.1)).1 e
      exact ⟨T', ⟨t'.1, fun f b => (MixedShimura2.ProjectiveTransfer.eq_zero_iff_of_proportional (s b) ((𝒟.sep T t.1 T' t'.1).2 o)).2 (t.2 f b)⟩, u1 t'⟩
  · have q := (((a.b.hBoundInput3 g r M c 𝒯 go 𝔲 𝒟).2.1 ⊤).2.1 W).2
    rw [Subfield.coe_top] at q
    refine q ⟨⟨{f ∈ Siegel2.F.coordForm (MixedShimura2.co M) | ∀ T ∈ W, f T = 0}, fun f b => b.1, Set.ext fun T =>
      ⟨fun t => ⟨w t, fun f b => b.2 T t⟩, fun t => ?_⟩⟩, fun T t T' t' => ?_⟩
    · obtain ⟨𝒮, s, e⟩ := h
      refine (hEpsInjOn.mem_image_iff w t.1).1 (e.ge ⟨hEpsMem T t.1, fun F b => ?_⟩)
      obtain ⟨𝒰, k, z⟩ := c1 F (s b)
      obtain ⟨μ, i, j⟩ := z.ge ⟨t.1, fun f o => t.2 f ⟨k o, fun Z y =>
        (z.le ⟨_, hε Z (w y), (e.le ⟨Z, y, rfl⟩).2 F b⟩).2 f o⟩⟩
      exact u1 i ▸ j
    · exact (hEpsInjOn.mem_image_iff w t'.1).1 (((hOrderAux _).1 h).2.le ⟨_, ⟨T, t, rfl⟩, (e1 T _ _ (hε T (w t))).2
        ⟨T', ⟨1, one_mem _, T', t', (MixedShimura2.arithmeticAction_one_apply _).symm⟩, hε T' t'.1⟩⟩)
  · rintro _ ⟨𝔥, T, b, k, rfl⟩
    exact ⟨om 𝔥 T, (e2 _).2 ⟨𝔥, T, b, k, hEpsImage _ (om 𝔥 T)⟩⟩
  · obtain ⟨𝔥, T, b, k, rfl⟩ := (e2 S').1 s
    exact ⟨_, ⟨𝔥, T, b, k, rfl⟩, hEpsImage _ (om 𝔥 T)⟩

theorem optimal_statement_of_joint_models (d : HasArithmeticDomainModel) (H : ZilberPink2) : MixedShimura2.ThetaWellDefinednessAndFiniteness MixedShimura2.everyAtom := fun g => by
  obtain ⟨M₀, M0, d⟩ := d g
  refine ⟨M₀, M0, fun M m0 m1 r 𝔲 𝒟 V v _ => ?_⟩
  obtain ⟨n, D, μ₀, Γ, ε, p, ar, b, -, -, c, s1, s2⟩ := d M m0 m1 r 𝔲 𝒟
  have k : ∀ W ⊆ siegelBlockMatrices g r, W = siegelBlockMatrices g r ∩ ε ⁻¹' (ε '' W) := fun W w =>
    ((inter_comm _ _).trans (b.injOn.preimage_image_inter w)).symm
  refine (C.transfer_of_domain_lifts (𝓕 := 𝒟.coordForm) (S := 𝒟.SpecialSet2) (R := fun p q => q ∈ siegelBlockMatrices g r ∧ Eqv D Γ (ε p) (ε q)) b.image_eq
    (fun W w => (c _ inter_subset_left).2 ?_) (fun W w => ?_) (fun W => ⟨fun w => ⟨_, (s1 W w).2, k W (s1 W w).1⟩, ?_⟩)
    (fun _ _ _ => Iff.rfl) (H n D μ₀ Γ p ar)).2.1 V v
  · rwa [image_inter_preimage, b.image_eq, inter_eq_right.2 (w.elim fun T t => t.2.le.trans (sep_subset _ _))]
  · have u : W ⊆ siegelBlockMatrices g r := w.elim fun T t => t.2.le.trans (sep_subset _ _)
    exact ⟨_, (c W u).1 w, k W u⟩
  · rintro ⟨W', w, rfl⟩
    obtain ⟨S, u, rfl⟩ := s2 W' w
    exact k S (s1 S u).1 ▸ u

theorem final_of_joint_models (pure_case_transfer_of_inputs : MixedShimura2.FullFinitenessImpliesMixedStatement) (mixed_transfer_via_descent : MixedShimura2.ProjectiveTransfer.MixedTransferStatement) (d : HasArithmeticDomainModel) : zilberPinkConsequences := fun H => ⟨pure_case_transfer_of_inputs (optimal_statement_of_joint_models d H), mixed_transfer_via_descent (optimal_statement_of_joint_models d H)⟩
end MixedShimura3.FinalAssembly
