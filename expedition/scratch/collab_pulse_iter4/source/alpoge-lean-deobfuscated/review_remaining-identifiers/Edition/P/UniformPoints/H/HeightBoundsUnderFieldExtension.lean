/- Reading edition
Transfers valuation inequalities and height conductor bounds along compatible field
embeddings, controls the dimension of extended spans and preserves field generation.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.C.CountableFieldAndBasisDescent
import P.AdditionalResults.L.LowerComparisonBaseChange
import P.AdditionalResults.P.PureTranscendentalGeneralTypeDescent

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.HeightBaseChange
open MvPolynomial IntermediateField Set Module UniformBounds2
open DerivationHeights.Frame2.J (map_log_jacobian_det)
open Coordinates4 (Qbar)
section
variable {k F L K σ ι : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K]
omit [Field k] [Field F] [Algebra F L] [Algebra k K] in
theorem valuation_le_of_comap_le (φ : K →+* L) (O : ValuationSubring L) {a b : K} (h : (O.comap φ).valuation a ≤ (O.comap φ).valuation b) : O.valuation (φ a) ≤ O.valuation (φ b) := by
  obtain ⟨c, rfl⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 h
  rw [map_mul, map_mul]
  exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 c.2)
theorem height_conductor_bound_map [Fintype σ] [DecidableEq σ] [Fintype ι] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (f : TranscendenceBasisWithDualDerivations z D) (cm : ∀ a x, D' a (φ x) = φ (D a x)) (x : ι → K) (c : ℤ) {m : ℕ} {g : K}
    (h : ∀ O, IsDiscreteValuationRingOver k O → HasLogJacobianValuationBound D O m g (ht x O ^ c)) (O : ValuationSubring L) (hRightO2 : IsDiscreteValuationRingOver F O) : HasLogJacobianValuationBound D' O m (φ g) (ht (φ ∘ x) O ^ c) := by
  have := hRightO2.1
  rcases LowerComparisonBaseChange.map_mem_or_isDVR_comap φ O with t | t
  · refine ⟨φ ∘ z, fun _ => t _, ?_⟩
    rw [LowerComparisonBaseChange.jacobianDet_map3 φ cm, show map_log_jacobian_det D z = 1 from (congrArg Matrix.det (Matrix.ext f.dual)).trans Matrix.det_one, map_one, map_one, one_pow, mul_one,
      show ht (φ ∘ x) O = 1 from le_antisymm (ht_le_of_forall_valuation_le le_rfl fun i => (O.valuation_le_one_iff _).2 (t _)) (one_le_height7 _ _), one_zpow]
    exact (O.valuation_le_one_iff _).2 (t g)
  obtain ⟨u, p, q⟩ := h (O.comap φ) ⟨t, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ hRightO2.2 c'⟩
  obtain ⟨β, b, -, e⟩ := exists_mem_valuation_eq_height x (O.comap φ)
  have e' : O.valuation (φ β) = ht (φ ∘ x) O := by
    refine le_antisymm ?_ (ht_le_of_forall_valuation_le ?_ fun i => valuation_le_of_comap_le φ O ((valuation_le_inv_height x _ i).trans e.ge))
    · rcases b with rfl | ⟨i, rfl⟩
      · rw [map_one, map_one]; exact one_le_height7 _ _
      · exact valuation_le_inv_height (φ ∘ x) O i
    · simpa only [map_one] using valuation_le_of_comap_le φ O (a := 1) (b := β) (by rw [map_one, e]; exact one_le_height7 _ _)
  rw [← e, ← map_zpow₀, ← map_pow, ← map_mul] at q
  refine ⟨φ ∘ u, p, ?_⟩
  rw [LowerComparisonBaseChange.jacobianDet_map3 φ cm, ← e']
  simpa only [map_mul, map_zpow₀, map_pow] using valuation_le_of_comap_le φ O q
variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] (j : K →ₐ[k] L)
theorem finrank_span_image_le (U : Submodule k K) (h : U.FG) : finrank F (Submodule.span F (j '' U)) ≤ finrank k U := by
  haveI : Module.Finite k U := Module.Finite.iff_fg.2 h
  obtain ⟨B⟩ : Nonempty (Basis (Fin (finrank k U)) k U) := ⟨finBasis k U⟩
  have le : Submodule.span F (j '' U) ≤ Submodule.span F (range fun i => j (B i)) := Submodule.span_le.2 (by
    rintro _ ⟨g, m, rfl⟩
    have := congrArg (fun a : U => j a) (B.sum_repr ⟨g, m⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at this
    rw [← this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  haveI := FiniteDimensional.span_of_finite F (finite_range fun i => j (B i))
  exact (Submodule.finrank_mono le).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
theorem adjoin_comp_eq_top_of_range_generates (h : adjoin F (range j) = ⊤) {z : ι → K} (e : adjoin k (range z) = ⊤) : adjoin F (range (j ∘ z)) = ⊤ :=
  top_le_iff.1 (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun _ =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin F (range (j ∘ z))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩))) trivial)))
end
theorem level_bound_transfer_of_base_change (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hBaseChange : UniformBounds2.BaseChangeProperties2) (hDerivationBaseChange : UniformBounds2.DerivationSpaceBaseChange) (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) : UniformPoints2.transferLevelBound := by
  rintro assemble_growth_consequence ⟨c, cc, h⟩
  refine ⟨c, cc, fun s k _ _ ratMatrixQuot K _ _ ge n hn z D l u n0 f top ⟨P, P0, isChartPlace, isIntPolyFamily⟩ ⟨relativeMass, u0, hEq, volume⟩ _ => ?_⟩
  have := charZero_of_algebra Qbar k
  have : Countable Qbar := FieldDescent.countable_of_algebraic_extension ℚ Qbar
  have : Countable k := by
    obtain ⟨T, hT⟩ := id ratMatrixQuot
    have := FieldDescent.countable_adjoin_of_countable (F := Qbar) T.countable_toSet
    rw [hT] at this
    exact (topEquiv (F := Qbar) (E := k)).surjective.countable
  obtain ⟨e⟩ := FieldDescent.copyIndex k
  let _ := e.toAlgebra
  obtain ⟨L, _, _, _, _, j, fr⟩ := hBaseChange.2 k K f.fg ℂ
  have top' := adjoin_comp_eq_top_of_range_generates j fr.1 top
  obtain ⟨D', f', -⟩ := (hDualDerivations ℂ L ((congrArg IntermediateField.FG top').mp (fg_adjoin_of_finite (finite_range _))) (Fin n) _ (ValuationDescent2.vertexProduct fr.1 fr.2 f.tb)).1
  have up := fun (a : ℤ) m g => height_conductor_bound_map (m := m) (g := g) (j : K →+* L) (fun c => ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k ℂ L c)⟩) f (ValuationDescent2.composeLeft j f.tb f.dual f'.dual) z a
  refine h s L (hBaseChange.1 k ℂ L K j f.fg ge fr).1 n hn (j ∘ z) D' l (j u) n0 f' top' ⟨map (algebraMap k ℂ) P, (map_ne_zero_iff _ (map_injective _ (algebraMap k ℂ).injective)).2 P0,
    (Finset.sup_mono (support_map_subset _ _)).trans isChartPlace, ?_⟩ ⟨relativeMass, (map_ne_zero j).2 u0, fun O d => ?_, fun b hMem => ?_⟩ fun _ m m0 => ?_
  · rw [aeval_map_algebraMap]
    exact (comp_aeval_apply z j P).symm.trans (by rw [isIntPolyFamily, map_zero])
  · exact (up (-1) l u (fun O d => (hEq O d).mono (zpow_neg_one _).ge) O d).mono (zpow_neg_one _).le
  · rw [hDerivationBaseChange k ℂ L K j ge fr (Fin n) _ D D' _ f f']
    exact (finrank_span_image_le j _ (derivation_space_properties_proof k K f.fg (Fin n) _ D f _).1).trans (volume b hMem)
  · obtain ⟨g, hgMem, hg⟩ := assemble_growth_consequence k K f.fg (Fin n) _ D f ratMatrixQuot l relativeMass ((Submodule.ne_bot_iff _).2 ⟨u, mem_weightedDerivationSpace_iff.2 fun O d => (hEq O d).mono (inv_le_one_of_one_le₀ (one_le_height7 _ _)), u0⟩) m m0
    rw [Fintype.card_fin] at hg
    exact ⟨j g, (map_ne_zero j).2 hgMem, fun O d => (up (n + 1 : ℕ) m g (fun O d => (hg O d).mono
      ((pow_le_pow_left' (ht_mono_of_range_subset (range_comp_subset_range _ _)) _).trans (zpow_natCast _ _).ge)) O d).mono (zpow_natCast _ _).le⟩
end UniformPoints2.HeightBaseChange
