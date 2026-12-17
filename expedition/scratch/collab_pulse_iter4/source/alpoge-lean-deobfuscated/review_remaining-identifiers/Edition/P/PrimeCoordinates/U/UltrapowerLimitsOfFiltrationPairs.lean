/- Reading edition
Shows ultrapower extensions restrict along group homomorphisms and that flat-tailed
sequences pass continuously to ultralimits in norms, pairings and star norms, yielding
limiting step fibers that inherit bounds.
-/

module

public import P.PrimeCoordinates.S.StepFiberDefectData
import P.PrimeCoordinates.F.FinitaryActionTransitivityAndReindexing
import P.PrimeCoordinates.E.EmbeddingTransferPreservesStructure
import P.Auxiliary.U.UniformApproximabilityAlongUltrafilter

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {I : Type} {𝒰 : Ultrafilter I}
open EquivariantFiltrationPair
def UltrapowerExtension.upper_companion {G G' : Type} [Group G] [Group G'] {S T : admissibleDefect K G} (E : UltrapowerExtension 𝒰 S T) (ρ : G' →* G) :
    UltrapowerExtension 𝒰 (S.upper_companion ρ) (T.upper_companion ρ) :=
  { toExt := E.toExt.upper_companion ρ, U := E.U, U' := E.U', i_eq_const := E.i_eq_const, clsApp := E.clsApp, inducedMap := E.inducedMap
    act := fun g => E.act (ρ g), act' := fun g => E.act' (ρ g) }
section Ultra
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem IsFlatAt.truncate2 {N : I → FiniteRankModel.{0} K} (x : ∀ i, (N i).F) (A : ℝ≥0) :
    IsFlatAt 𝒰 fun i => (x i).truncate2 A :=
  Ultralimit3.uniformlyApproximableAlong.of_bounded (.of_forall fun i => Filtration2.truncate_supportedIn (x i) A)
theorem DimensionUltraproduct.tendsto_scaled_norm {N : I → FiniteRankModel.{0} K} {Ω} (U : DimensionUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).mass2 = 1) {x}
    (hx : IsFlatAt 𝒰 x) : Tendsto (fun i => norm2 (x i)) 𝒰 (𝓝 (norm2 (U.lim x))) := by
  have hsq := (U.tendsto_scaled_inner h hx hx).sqrt
  simpa only [inner_self, Real.sqrt_sq (dist_nonneg : (0 : ℝ) ≤ dist _ _), norm2] using hsq
namespace UltrapowerExtension
variable {G : Type} [Group G] {S T : admissibleDefect K G} (E : UltrapowerExtension 𝒰 S T) {x : I → S.src.M.F}
  (hx : IsFlatAt 𝒰 x)
include hx
theorem tendsto_gram_const (y : S.src.M.F) :
    Tendsto (fun n => pairing2 (x n) y) 𝒰 (𝓝 (pairing2 (E.U.lim x) (E.i.toFiltration3 y))) := by
  rw [E.source_embedding_eq_lim_const]
  exact E.U.tendsto_scaled_inner (fun _ => S.src.one) hx (IsFlatAt.const y)
theorem flat_and_lim_box_const (y : S.src.M.F) :
    IsFlatAt 𝒰 (fun n => x n ⊞₂ y) ∧ E.U.lim (fun n => x n ⊞₂ y) = E.U.lim x ⊞₂ E.i.toFiltration3 y := by
  rw [E.source_embedding_eq_lim_const]
  exact ⟨IsFlatAt.box (fun _ => S.src.one) hx (IsFlatAt.const y),
    E.U.ultraproduct_boxplus (fun _ => S.src.one) hx (IsFlatAt.const y)⟩
theorem tendsto_defect_const (y y' : S.src.M.F) :
    Tendsto (fun n => sectionMassDefect y y' (x n)) 𝒰 (𝓝 (sectionMassDefect (E.i.toFiltration3 y) (E.i.toFiltration3 y') (E.U.lim x))) :=
  ((E.tendsto_gram_const hx y).add (E.tendsto_gram_const hx y')).neg
theorem tendsto_dist_truncate2 (A : ℝ≥0) :
    Tendsto (fun n => dist (x n) ((x n).truncate2 A)) 𝒰 (𝓝 (dist (E.U.lim x) ((E.U.lim x).truncate2 A))) := by
  rw [← E.U.ultraproduct_truncate (fun _ => S.src.one) A hx]
  exact E.U.tendsto_dist_ultraproduct (fun _ => S.src.one) hx (IsFlatAt.truncate2 x A)
end UltrapowerExtension
end Ultra
variable [IsAlgClosed K]
theorem tendsto_projective_star_norm {N : I → FiniteRankModel.{0} K} {Ω} (U : DimensionUltraproduct 𝒰 N Ω) (h : ∀ i, (N i).mass2 = 1)
    (z : OnePoint (ZMod p) → ∀ i, (N i).F) (hz : ∀ s, IsFlatAt 𝒰 (z s)) :
    Tendsto (fun i => projectiveStarNorm fun s => z s i) 𝒰 (𝓝 (projectiveStarNorm fun s => U.lim (z s))) := by
  obtain ⟨V, -, hV⟩ := U.exists_compatible_ultralimit h
  have hy : ∀ v ∈ Finset.univ.map (embed2 (K := K) p), LocalModels.uniformlyApproximableAlong 𝒰 (z (Function.invFun (embed2 p) v)) :=
    fun _ _ => hz _
  have ht := uniformly_approx_support_fiber_limit p _ OnePoint.infty (fun i => (h i).le) _ hy
  have e := support_fiber_limit_ultralimit p _ OnePoint.infty V (fun i => (h i).le) _ hy
  simp only [fun s => hV _ (hz s), hV _ ht] at e
  simpa only [projectiveStarNorm, projectiveStar, e] using U.tendsto_scaled_norm h ht
variable {S T : admissibleDefect K (finitaryGL p)} (E : UltrapowerExtension 𝒰 S T) {X : EquivariantFiltrationPair S.src.a} {ε : I → ℝ}
open EmbeddingTransfer
omit [IsAlgClosed K] in
private theorem EquivariantFamilyData.H_law_eq_H_zero_law {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a} {η : ℝ} (Φ : EquivariantFamilyData X η)
    {j} (hj : j ≠ 0) : (Φ.H j).extendedGroupLaw = Φ.H₀.extendedGroupLaw := by
  obtain ⟨g, rfl⟩ := WeightedCopies.exists_move_weighted_copies hj
  rw [← Φ.H_equivariant g _ (e_ne_zero2 0)]
  exact FiniteRankModel.isoTransfer_preserves_total _ _ _
omit [IsAlgClosed K] in
private theorem flat_H_of_ne_zero (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, EquivariantFamilyData X (ε n)) {j} (hj : j ≠ 0) :
    IsFlatAt 𝒰 fun n => (Φ n).H j := by
  refine IsFlatAt.of_eventually_measure_eq (x := fun n => (Φ n).H₀) (fun δ hδ => ?_) fun n => EquivariantFamilyData.H_law_eq_H_zero_law (Φ n) hj
  refine (IsFlatAt.const (𝒰 := 𝒰) X.vectorStarAtInfinity (δ / 2) (half_pos hδ)).imp fun A hA => ?_
  filter_upwards [hA, hε.eventually (eventually_le_nhds (half_pos hδ))] with n h₁ h₂
  linarith [(Φ n).tail A]
private theorem EquivariantFamilyData.exists_zero_error_fiber_lim_H (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, EquivariantFamilyData X (ε n)) :
    ∃ Φ' : EquivariantFamilyData (X.transfer3 E.i) 0, ∀ j, Φ'.H j = E.U.lim fun n => (Φ n).H j := by
  have one : ∀ _ : I, S.src.M.mass2 = 1 := fun _ => S.src.one
  have t₀ := flat_H_of_ne_zero hε Φ (e_ne_zero2 (p := p) 0)
  have hz := fun s =>
    E.flat_and_lim_box_const (flat_H_of_ne_zero hε Φ (projective_vector_ne_zero s)) (((p : ℝ≥0) / (p + 1)) • X.h 0)
  refine ⟨{
    H j := E.U.lim fun n => (Φ n).H j
    H_equivariant g j hj := by
      rw [E.action_ultralimitFiltration _ (flat_H_of_ne_zero hε Φ hj)]
      exact congrArg E.U.lim (funext fun n => (Φ n).H_equivariant g j hj)
    H_smul_weight c j hc := congrArg E.U.lim (funext fun n => (Φ n).H_smul_weight c j hc)
    tail A := by
      rw [transfer_vectorStarAtInfinity, dist_toFiltration_truncate, add_zero]
      exact le_of_tendsto_of_tendsto' (E.tendsto_dist_truncate2 t₀ A)
        (by simpa using tendsto_const_nhds.add hε) fun n => (Φ n).tail A
    norm := by
      rw [transfer_vectorStarAtInfinity, normFromZero_toFiltration]
      exact le_of_tendsto_of_tendsto' (((E.U.tendsto_scaled_norm one t₀).sub_const _).abs) hε
        fun n => (Φ n).norm
    mean := le_of_tendsto_of_tendsto' (E.U.tendsto_degree_ultraproduct one t₀).abs hε fun n => (Φ n).mean
    admissibleMultiplicityFamilies i hi := le_of_tendsto_of_tendsto' (E.tendsto_defect_const t₀ (X.f i) (X.h i)) hε
      fun n => (Φ n).admissibleMultiplicityFamilies i hi
    tendsto_bound2 := by
      have := (((E.tendsto_gram_const t₀ (X.f 0)).add (E.tendsto_gram_const t₀ (X.f 1))).sub_const
        ((p + 1) * norm2 (X.f 0) ^ 2)).abs
      rw [show (X.transfer3 E.i).f 0 = E.i.toFiltration3 (X.f 0) from rfl, normFromZero_toFiltration]
      exact le_of_tendsto_of_tendsto' this hε fun n => (Φ n).tendsto_bound2
    projectiveStarNormBound := by
      have key := le_of_tendsto_of_tendsto' tendsto_const_nhds
        (((tendsto_projective_star_norm E.U one _ fun s => (hz s).1).pow 2).add hε) fun n => (Φ n).projectiveStarNormBound
      simp only [fun s => (hz s).2, toFiltration_smul2] at key
      rw [transfer_doubleLowerThreshold]
      simpa only [EquivariantFiltrationPair.f, EquivariantFiltrationPair.h, transfer_F, transfer_H, normFromZero_toFiltration] using key }, fun _ => rfl⟩
theorem EquivariantFamilyData.exists_limit_of_cauchy (hε : Tendsto ε 𝒰 (𝓝 0)) (Φ : ∀ n, EquivariantFamilyData X (ε n)) :
    ∃ Φ' : EquivariantFamilyData (X.transfer3 E.i) 0,
      (IsFlatAt 𝒰 (fun n => (Φ n).shiftedVertexProduct) ∧ Φ'.shiftedVertexProduct = E.U.lim fun n => (Φ n).shiftedVertexProduct) ∧
      (IsFlatAt 𝒰 (fun n => (Φ n).sig) ∧ Φ'.sig = E.U.lim fun n => (Φ n).sig) ∧
      (∀ G, (∀ n, (Φ n).HasDefectBound G (ε n)) → Φ'.HasDefectBound (G.transfer3 E.i) 0) ∧
      (∀ Z, (∀ n, (Φ n).SlotIndex (ε n) Z) → Φ'.SlotIndex 0 (E.i.toFiltration3 Z)) ∧
      ∀ Y, (∀ n, (Φ n).CoordIndex (ε n) Y) → Φ'.CoordIndex 0 (Y.transfer3 E.i) := by
  obtain ⟨Φ', hPhiLimit⟩ := EquivariantFamilyData.exists_zero_error_fiber_lim_H E hε Φ
  have t₀ := flat_H_of_ne_zero hε Φ (e_ne_zero2 (p := p) 0)
  have hHZeroLimit : Φ'.H₀ = E.U.lim fun n => (Φ n).H₀ := hPhiLimit _
  have tb := E.U.flat_and_lim_exchangeable_mean (fun _ => S.src.one) (x := fun k n => (Φ n).H (e p k)) t₀
    (fun n => (Φ n).swap_action)
    (fun k n => EquivariantFamilyData.H_law_eq_H_zero_law (Φ n) (e_ne_zero2 k)) (by simp only [← hPhiLimit]; exact Φ'.swap_action)
  have hb := E.flat_and_lim_box_const tb.1 ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  have hs := E.flat_and_lim_box_const t₀ ((((p : ℝ≥0) + 1) / 2) • X.V')
  refine ⟨Φ', ⟨hb.1, ?_⟩, ⟨hs.1, ?_⟩, fun G hG i hi => ?_, fun Z hZ hk => ?_, fun Y hY hk => ?_⟩
  · simp only [← hPhiLimit] at tb
    simp only [EquivariantFamilyData.shiftedVertexProduct, EquivariantFamilyData.b]
    rw [hb.2, tb.2, toFiltration_smul2]
    rfl
  · simp only [EquivariantFamilyData.sig, hs.2, toFiltration_smul2, transfer_V_prime, hHZeroLimit]
  · rw [hHZeroLimit]
    exact le_of_tendsto_of_tendsto' (E.tendsto_defect_const t₀ _ _) hε fun n => hG n i hi
  · have hk' : X.cancelsAt 0 Z := (mapFiltration_cancelsOnSteps_iff E.i.hom (E.i.size2 Unit)).1 hk
    simp only [transfer_F, gram_toFiltration2, normFromZero_toFiltration, hHZeroLimit]
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hε.mul_const _))
      (E.tendsto_gram_const t₀ Z) fun n => hZ n hk'
  · have hk' : X.cancelsAt 0 (Y.f 0) := (mapFiltration_cancelsOnSteps_iff E.i.hom (E.i.size2 Unit)).1 hk
    simp only [transfer_doubleLowerThreshold, EquivariantFiltrationPair.f, EquivariantFiltrationPair.h, transfer_F, transfer_H, ← map_join, normFromZero_toFiltration, hHZeroLimit]
    refine le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := (𝒰 : Filter I))) ?_ fun n => hY n hk'
    exact ((tendsto_const_nhds.add ((E.tendsto_gram_const t₀ _).const_mul _)).add
      tendsto_const_nhds).add (hε.mul_const _)
end AuxiliaryTheory.PrimeCoordinates
