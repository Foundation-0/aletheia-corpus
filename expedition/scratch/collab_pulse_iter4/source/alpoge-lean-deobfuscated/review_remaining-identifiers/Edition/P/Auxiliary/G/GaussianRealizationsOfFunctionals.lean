/- Reading edition
Uses hinge integrals to obtain Gaussian laws, zero means, quantile distances for comparable
paths and positive scaling in a chain-closed path model. Computes dimension limits,
constructs a step-generated representation and lifts renamings on generated models.
-/

module

public import P.Auxiliary.N.NormalizedModelsAndSupportingBounds
import P.Auxiliary.G.GaussianHingeIdentification
import P.Auxiliary.D.DimensionConvergenceOfSpans
import P.Auxiliary.F.FiltrationFirstMomentIntegrals
import P.Auxiliary.C.ConvexPositivePartRepresentation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N]

namespace FunctionalRep
variable {Q : PartitionPath N → Prop} {J : Functional N} {Δ : ℕ → Functional N} {M : FiniteRankModel.{0} ℚ} {F : PartitionPath N → M.F}
  (r : FunctionalRep Q J M F) (hQ : ChainClosure Q) (h : IsPartitionModel Q J Δ)

omit [DecidableEq N] in
private theorem tower_isStandard {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (PathScheme.pairOfPaths x x' ϑ).IsStandard Q :=
  ⟨fun b => by cases b <;> assumption, fun _ => ⟨true, fun _ => rfl⟩⟩

include r in
private theorem eval_eq_functional {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}
    (hWitness : HasStandardBasisColumns v)
    {x : κ → PartitionPath N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) : integratedStepDimension v (fun i => F (x i)) β = J ⟨v, x, β⟩ :=
  (integrated_column_dimension_eq_integral F ⟨v, x, β⟩).symm.trans (r.deg _ ⟨hx, hWitness⟩)

include r h in
private theorem degree_eq_zero {x : PartitionPath N} (hx : Q x) : (F x).firstMoment = 0 := by
  have deg := r.eval_eq_functional (v := (1 : Matrix Unit Unit ℤ)) (fun j => ⟨j, fun _ => rfl⟩) (x := fun _ => x) (fun _ => hx) 0
  have diag := h.functional_axioms.diag (fun _ : Unit => x) 0 fun _ => hx
  rw [identity_column_integral_eq_sum r.mass] at deg
  simpa using deg.trans diag

include r hQ h
theorem tower_value_eq_hinge {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (PathScheme.pairOfPaths x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Filtration2.jointMeasure (F x) (F x') := by
  have snd := Filtration2.integrable_snd (F x) (F x')
  have hIntegrableSnd : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (Filtration2.jointMeasure (F x) (F x')) := snd.add (integrable_const ϑ)
  have hIntegrableMax : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (Filtration2.jointMeasure (F x) (F x')) :=
    PositivePartMoments.integrable_pos_part_sub ((Filtration2.integrable_fst (F x) (F x')).sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  have deg : J (PathScheme.pairOfPaths x x' ϑ) = ∫ p, max p.1 (p.2 + ϑ) ∂Filtration2.jointMeasure (F x) (F x') := by
    rw [← r.deg _ (tower_isStandard hx hx' ϑ), integrated_column_dimension_eq_integral, ← two_column_integral_eq_integral_max r.mass]
    simp only [PathScheme.pairOfPaths, apply_ite F]
  simp only [deg, split]
  rw [integral_add hIntegrableSnd hIntegrableMax, integral_add snd (integrable_const ϑ),
      ← Filtration2.firstMoment_eq_integral_snd, r.degree_eq_zero h hx',
    integral_const, Filtration2.jointMeasure_univ, FiniteRankModel.lattice_unitDim_eq, r.mass, one_smul, zero_add]

private theorem law_eq_gaussian {x : PartitionPath N} (hx : Q x) :
    (F x).marginalMeasure = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine GaussianLimits.eq_gaussian_of_hinge fun ϑ => add_left_cancel (a := ϑ) ?_
  rw [← GaussianLimits.integral_joint_eq_pos_part, ← r.zero, ← r.tower_value_eq_hinge hQ h hx hQ.zero,
      h.pair I _ _ ϑ hx hQ.zero hI.compatible_zero2,
    hI.dist_zero_eq_norm]

theorem size_step_eq_scaledGaussianTail {x : PartitionPath N} (hx : Q x) (b : ℝ) : FiniteRankModel.relativeDimension ((F x).step b) = scaledGaussianTail x.norm b := by
  rw [← FiniteRankModel.val_eq_dim, ← Filtration2.distribution_Ici, r.law_eq_gaussian hQ h hx, GaussianLimits.gaussian_map_Ici_eq]
theorem law_singleton_zero {x : PartitionPath N} (hx : Q x) (h0 : x ≠ PartitionPath.zeroPath) (b : ℝ) :
    (F x).marginalMeasure {b} = 0 := by
  rw [r.law_eq_gaussian hQ h hx, GaussianLimits.gaussian_map_singleton_eq_zero (mt (hQ.plus hx).norm_eq_zero_iff2.1 h0)]

private theorem tower_sub_eq_shiftOverlap {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (hTheta13 : 0 ≤ ϑ) :
    J (PathScheme.pairOfPaths x x' ϑ) - ϑ = Filtration2.shiftOverlap (F x) (F x') ϑ := by
  rw [r.tower_value_eq_hinge hQ h hx hx', Filtration2.shiftOverlap_eq_integral _ _ _ hTheta13, add_sub_cancel_left]

theorem dist_sq_eq_two_mul_integral {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (PathScheme.pairOfPaths x x' ϑ) - ϑ) + (J (PathScheme.pairOfPaths x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (PathScheme.pairOfPaths x x' ϑ) - ϑ) + (J (PathScheme.pairOfPaths x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => Filtration2.shiftOverlap (F x) (F x') ϑ + Filtration2.shiftOverlap (F x') (F x) ϑ)
      (fun ϑ => (J (PathScheme.pairOfPaths x x' ϑ) - ϑ) + (J (PathScheme.pairOfPaths x' x ϑ) - ϑ)) (Set.Ioi 0) := fun ϑ hTheta13 => by
    simp only [r.tower_sub_eq_shiftOverlap hQ h hx hx' (le_of_lt hTheta13), r.tower_sub_eq_shiftOverlap hQ h hx' hx (le_of_lt hTheta13)]
  refine ⟨((Filtration2.integrableOn_shiftOverlap_Ioi _ _).add (Filtration2.integrableOn_shiftOverlap_Ioi _ _)).congr_fun e measurableSet_Ioi, ?_⟩
  have pos : ∀ (y y' : M.F) ϑ, 0 ≤ Filtration2.shiftOverlap y y' ϑ := fun _ _ _ => integral_nonneg fun _ => ValuedLattice.rel_nonneg _ _
  rw [← setIntegral_congr_fun measurableSet_Ioi e, Filtration2.dist_eq_sqrt_shiftOverlap,
    Real.sq_sqrt (mul_nonneg two_pos.le (integral_nonneg fun _ => add_nonneg (pos ..) (pos ..)))]
theorem tower_zero_bounds {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') : J (PathScheme.pairOfPaths x x' 0) ≤ dist (F x) (F x') := by
  have e := r.tower_sub_eq_shiftOverlap hQ h hx hx' le_rfl
  simp only [sub_zero, Filtration2.shiftOverlap] at e
  exact e.trans_le (Filtration2.integral_rel_step_le_dist (L := M.Sub Unit) r.mass _ _)
theorem dist_eq_quantileDist {I : Finset N} {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hc : PartitionPath.ComparableOn I x x') :
    dist (F x) (F x') = PartitionPath.quantileDist I x x' := by
  have comm : PartitionPath.quantileDist I x' x = PartitionPath.quantileDist I x x' := by
    simp only [PartitionPath.quantileDist, sub_sq_comm (x.entropyQuantile I _)]
  have sq := (r.dist_sq_eq_two_mul_integral hQ h hx hx').2
  simp only [h.pair I _ _ _ hx hx' hc, h.pair I _ _ _ hx' hx hc.symm, add_sub_cancel_left, comm,
    GaussianLimits.two_mul_integral_gaussianHinge_add_eq_sq] at sq
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 sq
theorem firstMoment_eq_zero_and_norm_eq {x : PartitionPath N} (hx : Q x) : (F x).firstMoment = 0 ∧ norm2 (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  exact ⟨r.degree_eq_zero h hx, by rw [norm2, ← r.zero, r.dist_eq_quantileDist hQ h hx hQ.zero hI.compatible_zero2, hI.dist_zero_eq_norm]⟩
theorem scale_eq_smul {x : PartitionPath N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.rescaleTime ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.compatible_scales pos one_pos
  have hDistScale := hI.dist_scale_scale2 pos one_pos
  rw [PartitionPath.scale_one] at chain hDistScale
  refine GaussianLimits.eq_smul_of_norm_dist ?_ ?_
  · rw [(r.firstMoment_eq_zero_and_norm_eq hQ h (hQ.scale hx pos)).2, (r.firstMoment_eq_zero_and_norm_eq hQ h hx).2,
      (hQ.plus hx).norm_scale pos]
  · rw [r.dist_eq_quantileDist hQ h (hQ.scale hx pos) hx chain, hDistScale, (r.firstMoment_eq_zero_and_norm_eq hQ h hx).2]
theorem tendsto_dim_of_limit {I : Type*} (l : Filter I) (Q' : PartitionPath N → Prop) (le : ∀ x, Q' x →
    Q x) (z : Q' PartitionPath.zeroPath)
    (M' : I → FiniteRankModel.{0} ℚ) (hM' : ∀ i, (M' i).mass2 = 1) (F' : ∀ i, PartitionPath N → (M' i).F)
    (h0 : ∀ i, F' i PartitionPath.zeroPath = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ), s.IsStandard Q' →
      Tendsto (fun i => integratedColumnDimension (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : LatticeExpr ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => FiniteRankModel.relativeDimension (M := M' i) (w.eval (stepAt Q' (F' i)))) l
      (𝓝 (FiniteRankModel.relativeDimension (M := M) (w.eval (stepAt Q' F)))) := by
  refine LatticeExpr.tendsto_eval_dim l M' _ M _ (fun v a => ?_) w
  refine GaussianLimits.tendsto_dim_span_of_tendsto l M' hM' (fun i (x : {x // Q' x}) => F' i x.1) M r.mass (fun x => F x.1)
    (fun x => x.1 = PartitionPath.zeroPath) (a₀ := ⟨_, z⟩) rfl (fun i x hx => by rw [hx, h0]) (fun x hx => by rw [hx, r.zero])
    (fun x hx => r.law_singleton_zero hQ h (le _ x.2) hx) (fun v c β hWitness => ?_) v a
  rw [r.eval_eq_functional hWitness fun k => le _ (c k).2]
  simpa only [integrated_column_dimension_eq_integral] using lim ⟨v, fun k => (c k).1, β⟩ ⟨fun k => (c k).2, hWitness⟩

private theorem dim_eq_of_functional_eq_aux {Idx : Type} (x x' : Idx → PartitionPath N) (hx : ∀ a,
    Q (x a)) (hx' : ∀ a, Q (x' a))
    {a₀ : Idx} (z : x a₀ = PartitionPath.zeroPath) (z' : ∀ a, x a = PartitionPath.zeroPath → x' a = PartitionPath.zeroPath)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Idx) (β : κ → ℝ),
      HasStandardBasisColumns v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (Idx × ℝ)) :
    FiniteRankModel.relativeDimension (M := M) (SubmoduleModel.Sub.matrixCombination v fun i =>
        (a i).elim ⊤ (indexedStep fun c => F (x' c))) =
      FiniteRankModel.relativeDimension (M := M) (SubmoduleModel.Sub.matrixCombination v fun i =>
          (a i).elim ⊤ (indexedStep fun c => F (x c))) := by
  refine tendsto_const_nhds_iff.1 (GaussianLimits.tendsto_dim_span_of_tendsto (⊤ : Filter Unit) (fun _ => M) (fun _ => r.mass)
    (fun _ c => F (x' c)) M r.mass (fun c => F (x c)) (fun c => x c = PartitionPath.zeroPath) z
    (fun _ c hc => by rw [z' c hc, r.zero]) (fun c hc => by rw [hc, r.zero])
    (fun c hc => r.law_singleton_zero hQ h (hx c) hc) (fun w c β hw => ?_) v a)
  rw [r.eval_eq_functional hw fun k => hx (c k), r.eval_eq_functional hw fun k => hx' (c k), e w c β hw]
  exact tendsto_const_nhds
theorem dim_eq_of_functional_eq {Idx : Type} (x x' : Idx → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zeroPath ∧ x' a = PartitionPath.zeroPath) (z' : ∀ a, x a = PartitionPath.zeroPath ↔
        x' a = PartitionPath.zeroPath)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → Idx) (β : κ → ℝ),
      HasStandardBasisColumns v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Idx) (b : κ → ℝ) :
    FiniteRankModel.relativeDimension (M := M) (SubmoduleModel.Sub.matrixCombination v fun i => (F (x' (a i))).step (b i)) =
      FiniteRankModel.relativeDimension (M := M) (SubmoduleModel.Sub.matrixCombination v fun i => (F (x (a i))).step (b i)) :=
  r.dim_eq_of_functional_eq_aux hQ h x x' hx hx' z.choose_spec.1 (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem exists_generated_rep : ∃ (M' : FiniteRankModel.{0} ℚ) (F' : PartitionPath N → M'.F), FunctionalRep Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.approxClosure (stepSet Q F') ι = Set.univ := by
  have hCover := FiniteRankModel.closureInclusion_preserves (M := M) (𝒰 := stepSet Q F)
  have lift : ∀ x, ∃ y, Q x → FiniteRankModel.mapFiltration (M.closureInclusion (stepSet Q F)) (hCover Unit) y = F x := fun x => by
    by_cases hx : Q x
    · obtain ⟨y, hy⟩ := FiniteRankModel.range_filtrationMap_eq.ge fun a =>
        FiniteRankModel.generated_mem_approxClosure (𝒰 := stepSet Q F) (.gen ⟨x, a, hx, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun hx' => (hx hx').elim⟩
  choose F' hF' using lift
  have step : ∀ x a, Q x → (M.closureInclusion (stepSet Q F)).app Unit ((F' x).step a) = (F x).step a := fun x a hx => by
    rw [← hF' x hx, FiniteRankModel.mapFiltration_step]
  refine ⟨M.gen (stepSet Q F), F', ⟨r.mass, (FiniteRankModel.mapFiltration_isometry _ (hCover Unit)).injective ?_, fun s hs => ?_⟩,
    fun ι _ => ?_⟩
  · rw [hF' _ hQ.zero, r.zero, FiniteRankModel.mapFiltration_zero]
  · rw [← r.deg s hs, integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral,
      ← GaussianLimits.integral_stat_map_eq hCover]
    simp only [fun i => hF' _ (hs.1 i)]
  · rw [← FiniteRankModel.approxClosure_preimage_eq_univ]
    congr 1
    ext U
    exact ⟨fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, e ▸ step x a hx⟩,
      fun ⟨x, a, hx, e⟩ => ⟨x, a, hx, hCover.app_injective2 (e.trans (step x a hx).symm)⟩⟩
theorem exists_lifted_group_action (gen : ∀ (ι : Type) [Fintype ι], M.approxClosure (stepSet Q F) ι = Set.univ) :
    ∃ a : SubmoduleModel.GroupAction2 (finiteRenamingGroup N) M.toSubmoduleModel,
      (∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.relativeDimension (M := M) ((a.hom g).app ι S) = FiniteRankModel.relativeDimension S) ∧
      ∀ (g : finiteRenamingGroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (finiteRenamingGroup N) ({x // Q x} × ℝ) :=
    { smul g p := (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  have range : Set.range (stepAt Q F) = stepSet Q F :=
    Set.ext fun U => ⟨fun ⟨p, e⟩ => ⟨_, _, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨a, ha⟩ := M.exists_lifted_group_action (G := finiteRenamingGroup N) (stepAt Q F) (range ▸ gen) fun g _ _ _ _ c t => by
    rw [← FiniteRankModel.combine_eq_iSup, ← FiniteRankModel.combine_eq_iSup]
    exact (r.dim_eq_of_functional_eq_aux hQ h Subtype.val (fun x : {x // Q x} => x.1.move g.1) Subtype.property
      (fun x => hQ.move x.2 g.2) (a₀ := ⟨_, hQ.zero⟩) rfl (fun x hx => by rw [hx, PartitionPath.move_zero])
      (fun v c β hWitness => h.functional_axioms.move ⟨v, fun i => (c i).1, β⟩ g.1 ⟨fun i => (c i).2, hWitness⟩ g.2) t c).symm
  exact ⟨a.toGroupAction2, a.preservesDimension, fun g x b hx => ha g (⟨x, hx⟩, b)⟩
end FunctionalRep

end AuxiliaryTheory
