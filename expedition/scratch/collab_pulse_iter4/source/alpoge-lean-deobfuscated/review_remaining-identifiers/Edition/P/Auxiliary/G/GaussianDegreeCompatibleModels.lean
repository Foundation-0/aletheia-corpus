/- Reading edition
Studies degree-compatible models where each step law is a centered Gaussian scaled by the
norm, deriving distance formulas, scaling behaviour, limits, generated approximations and
lifted group actions.
-/

module
public import P.Auxiliary.P.PointModelAdditivityAndEntropy
import P.Auxiliary.G.GaussianHingeIntegrals
import P.Auxiliary.D.DimensionLimitsAfterVanishingAtoms
import P.Auxiliary.F.FirstMomentIntegralFormula
import P.Auxiliary.C.ConvexPositivePartMomentRepresentation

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

namespace DegreeCompatible
variable {Q : PartitionPath N → Prop} {J : Functional N} {Δ : ℕ → Functional N} {M : FiniteRankModel.{0} ℚ} {F : PartitionPath N → M.F}
  (r : DegreeCompatible Q J M F) (hQ : ChainClosure Q) (h : IsPartitionModel Q J Δ)

omit [DecidableEq N] in
private theorem tower_isStandard {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    (PathScheme.pairOfPaths x x' ϑ).IsStandard Q :=
  ⟨fun b => by cases b <;> simpa [PathScheme.pairOfPaths], fun _ => ⟨true, fun _ => by simp [PathScheme.pairOfPaths]⟩⟩

include r in
private theorem eval_eq_functional {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {v : Matrix ρ κ ℤ}
    (hWitness : HasStandardBasisColumns v) {x : κ → PartitionPath N} (hx : ∀ i, Q (x i)) (β : κ → ℝ) :
    integratedStepDimension v (fun i => F (x i)) β = J ⟨v, x, β⟩ := by
  rw [← r.deg (⟨v, x, β⟩ : PathScheme N ρ κ) ⟨hx, hWitness⟩, integrated_column_dimension_eq_integral]

include r h in
private theorem degree_eq_zero {x : PartitionPath N} (hx : Q x) : (F x).mean2 = 0 := by
  have hWitness : (PathScheme.diagonal (fun _ : Unit => x) fun _ => 0).IsStandard Q :=
    ⟨fun _ => hx, fun j => ⟨j, fun j' => by simp [PathScheme.diagonal]⟩⟩
  have e := h.functional_axioms.diag (fun _ : Unit => x) (fun _ => 0) fun _ => hx
  rw [← r.deg _ hWitness, integrated_column_dimension_eq_integral] at e
  simpa [PathScheme.diagonal, identity_column_integral_eq_sum r.mass] using e

include r hQ h
theorem tower_value_eq_hinge {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    J (PathScheme.pairOfPaths x x' ϑ) = ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂Filtration2.jointMeasure (F x) (F x') := by
  have hm : (Filtration2.jointMeasure (F x) (F x')).real Set.univ = 1 := by rw [Filtration2.jointMeasure_univ]; exact r.mass
  have i₂ := Filtration2.integrable_snd (F x) (F x')
  calc J (PathScheme.pairOfPaths x x' ϑ) = integratedStepDimension (fun _ _ => 1) (fun b => if b = true then F x' else F x)
        (fun b => if b = true then ϑ else 0) := by
        rw [← r.deg _ (tower_isStandard hx hx' ϑ), integrated_column_dimension_eq_integral]
        congr 1
        funext b
        cases b <;> rfl
    _ = ∫ p, (p.2 + ϑ + max (p.1 - p.2 - ϑ) 0) ∂Filtration2.jointMeasure (F x) (F x') := by
        rw [two_column_integral_eq_integral_max r.mass]
        refine integral_congr_ae (.of_forall fun p =>
          show max p.1 (p.2 + ϑ) = p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 from ?_)
        rw [← max_add_add_left]
        congr 1 <;> ring
    _ = _ := by
        have i₁ : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (Filtration2.jointMeasure (F x) (F x')) :=
          i₂.add (integrable_const ϑ)
        have i₃ : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (Filtration2.jointMeasure (F x) (F x')) :=
          ((((Filtration2.memLp_fst_jointMeasure _ _).sub (Filtration2.memLp_snd_jointMeasure _ _)).integrable one_le_two).sub
            (integrable_const ϑ)).pos_part
        rw [integral_add i₁ i₃, integral_add i₂ (integrable_const ϑ), integral_const, hm,
          ← Filtration2.degree_eq_integral_snd, degree_eq_zero r h hx', one_smul, zero_add]

private theorem law_eq_gaussian {x : PartitionPath N} (hx : Q x) :
    (F x).extendedGroupLaw = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine GaussianLimits.eq_gaussian_of_hinge fun ϑ => ?_
  have e := h.pair I x PartitionPath.zeroPath ϑ hx hQ.zero hI.compatible_zero2
  rw [tower_value_eq_hinge r hQ h hx hQ.zero, hI.dist_zero_eq_norm, r.zero, GaussianLimits.integral_joint_eq_pos_part] at e
  linarith

private theorem tower_sub_eq_shiftOverlap {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') {ϑ : ℝ} (hTheta13 : 0 ≤ ϑ) :
    J (PathScheme.pairOfPaths x x' ϑ) - ϑ = Filtration2.shiftOverlap (F x) (F x') ϑ := by
  rw [tower_value_eq_hinge r hQ h hx hx', Filtration2.pairing_eq_of_comparable _ _ _ hTheta13]
  ring
theorem val_step_embed {x : PartitionPath N} (hx : Q x) (b : ℝ) : FiniteRankModel.size2 ((F x).step b) = scaledGaussianTail x.norm b := by
  rw [← FiniteRankModel.val_eq_dim, ← Filtration2.distribution_Ici, law_eq_gaussian r hQ h hx, GaussianLimits.gaussian_map_Ici_eq]
theorem law_singleton_zero {x : PartitionPath N} (hx : Q x) (h0 : x ≠ PartitionPath.zeroPath) (b : ℝ) : (F x).extendedGroupLaw {b} = 0 := by
  rw [law_eq_gaussian r hQ h hx]
  exact GaussianLimits.gaussian_map_singleton_eq_zero (fun e => h0 ((hQ.plus hx).norm_eq_zero_iff2.1 e)) b
theorem dist_sq_eq_norm_sq_sub_inner {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') :
    IntegrableOn (fun ϑ => (J (PathScheme.pairOfPaths x x' ϑ) - ϑ) + (J (PathScheme.pairOfPaths x' x ϑ) - ϑ)) (Set.Ioi 0) ∧
    dist (F x) (F x') ^ 2 = 2 * ∫ ϑ in Set.Ioi 0, ((J (PathScheme.pairOfPaths x x' ϑ) - ϑ) + (J (PathScheme.pairOfPaths x' x ϑ) - ϑ)) := by
  have e : Set.EqOn (fun ϑ => (J (PathScheme.pairOfPaths x x' ϑ) - ϑ) + (J (PathScheme.pairOfPaths x' x ϑ) - ϑ))
      (fun ϑ => Filtration2.shiftOverlap (F x) (F x') ϑ + Filtration2.shiftOverlap (F x') (F x) ϑ) (Set.Ioi 0) := fun ϑ hTheta13 => by
    simp only [tower_sub_eq_shiftOverlap r hQ h hx hx' (le_of_lt hTheta13), tower_sub_eq_shiftOverlap r hQ h hx' hx (le_of_lt hTheta13)]
  have i₁ := Filtration2.integrableOn_pair (F x) (F x')
  have i₂ := Filtration2.integrableOn_pair (F x') (F x)
  refine ⟨(i₁.add i₂).congr_fun e.symm measurableSet_Ioi, ?_⟩
  have nn : 0 ≤ ∫ ϑ in Set.Ioi 0, (Filtration2.shiftOverlap (F x) (F x') ϑ + Filtration2.shiftOverlap (F x') (F x) ϑ) :=
    integral_nonneg fun _ => add_nonneg (integral_nonneg fun _ => ValuedLattice.rel_nonneg _ _)
      (integral_nonneg fun _ => ValuedLattice.rel_nonneg _ _)
  rw [setIntegral_congr_fun measurableSet_Ioi e, Filtration2.dist_eq_sqrt_shiftOverlap,
    Real.sq_sqrt (mul_nonneg zero_le_two nn)]
theorem tower_zero_bounds {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') : J (PathScheme.pairOfPaths x x' 0) ≤ dist (F x) (F x') := by
  simp only [tower_value_eq_hinge r hQ h hx hx', zero_add, sub_zero, Filtration2.integral_pos_sub_eq_integral_rel]
  exact Filtration2.integral_rel_step_le_dist (L := M.Sub Unit) r.mass _ _
theorem dist_eq_quantileDist {I : Finset N} {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hc : PartitionPath.ComparableOn I x x') :
    dist (F x) (F x') = PartitionPath.quantileDist I x x' := by
  have sym : PartitionPath.quantileDist I x' x = PartitionPath.quantileDist I x x' := by
    simp only [PartitionPath.quantileDist, ← neg_sub (x.entropyQuantile I _), neg_sq]
  have e : Set.EqOn (fun ϑ => (J (PathScheme.pairOfPaths x x' ϑ) - ϑ) + (J (PathScheme.pairOfPaths x' x ϑ) - ϑ))
      (fun ϑ => gaussianHinge (PartitionPath.quantileDist I x x') ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ)
      (Set.Ioi 0) := fun ϑ _ => by
    simp only [h.pair I x x' ϑ hx hx' hc, h.pair I x' x ϑ hx' hx hc.symm, sym, add_sub_cancel_left]
  have d := (dist_sq_eq_norm_sq_sub_inner r hQ h hx hx').2
  rw [setIntegral_congr_fun measurableSet_Ioi e, GaussianLimits.integral_hinge_eq_sq] at d
  exact (pow_left_inj₀ dist_nonneg (Real.sqrt_nonneg _) two_ne_zero).1 d
theorem state_comparison_of_same_subset {x : PartitionPath N} (hx : Q x) : (F x).mean2 = 0 ∧ norm2 (F x) = x.norm := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  refine ⟨degree_eq_zero r h hx, ?_⟩
  rw [norm2, ← r.zero, dist_eq_quantileDist r hQ h hx hQ.zero hI.compatible_zero2, hI.dist_zero_eq_norm]
theorem scale_eq_smul {x : PartitionPath N} (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.rescaleTime ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hXiRealPos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hs : Q (x.rescaleTime ξ) := hQ.scale hx hXiRealPos
  have s₁ : x.rescaleTime 1 = x := funext fun t => by simp [PartitionPath.rescaleTime]
  have c := hI.compatible_scales hXiRealPos one_pos
  have d := hI.dist_scale_scale2 hXiRealPos one_pos
  rw [s₁] at c d
  refine GaussianLimits.eq_smul_of_norm_dist ?_ ?_
  · rw [(state_comparison_of_same_subset r hQ h hs).2, (state_comparison_of_same_subset r hQ h hx).2, (hQ.plus hx).norm_scale hXiRealPos]
  · rw [dist_eq_quantileDist r hQ h hs hx c, d, (state_comparison_of_same_subset r hQ h hx).2]
theorem tendsto_dim_of_limit {I : Type*} (l : Filter I) (Q' : PartitionPath N → Prop) (le : ∀ x, Q' x → Q x) (z : Q' PartitionPath.zeroPath)
    (M' : I → FiniteRankModel.{0} ℚ) (hM' : ∀ i, (M' i).mass2 = 1) (F' : ∀ i, PartitionPath N → (M' i).F)
    (h0 : ∀ i, F' i PartitionPath.zeroPath = 0)
    (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ), s.IsStandard Q' →
      Tendsto (fun i => integratedColumnDimension (F' i) s) l (𝓝 (J s)))
    {ι : Type} [Fintype ι] (w : LatticeExpr ℚ ({x // Q' x} × ℝ) ι) :
    Tendsto (fun i => FiniteRankModel.size2 (M := M' i) (w.eval (stepAt Q' (F' i)))) l
      (𝓝 (FiniteRankModel.size2 (M := M) (w.eval (stepAt Q' F)))) := by
  refine LatticeExpr.tendsto_eval_dim l M' (fun i => stepAt Q' (F' i)) M (stepAt Q' F) (fun v a => ?_) w
  refine GaussianLimits.tendsto_dim_span_of_tendsto l M' hM' (fun i (c : {x // Q' x}) => F' i c.1) M r.mass
    (fun c => F c.1) (fun c => c.1 = PartitionPath.zeroPath) (a₀ := ⟨PartitionPath.zeroPath, z⟩) rfl
    (fun i c (hc : c.1 = _) => show F' i c.1 = 0 by rw [hc, h0])
    (fun c (hc : c.1 = _) => show F c.1 = 0 by rw [hc, r.zero])
    (fun c hc b => law_singleton_zero r hQ h (le _ c.2) hc b) (fun v a β hWitness => ?_) v a
  have t := lim ⟨v, fun k => (a k).1, β⟩ ⟨fun k => (a k).2, hWitness⟩
  rw [← eval_eq_functional r hWitness (fun k => le _ (a k).2) β] at t
  simpa only [integrated_column_dimension_eq_integral] using t

private theorem dim_eq_of_functional_eq_aux {integerShift : Type} (x x' : integerShift → PartitionPath N) (hx : ∀ a, Q (x a))
    (hx' : ∀ a, Q (x' a)) {a₀ : integerShift} (z : x a₀ = PartitionPath.zeroPath)
    (z' : ∀ a, x a = PartitionPath.zeroPath → x' a = PartitionPath.zeroPath)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → integerShift)
      (β : κ → ℝ), HasStandardBasisColumns v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → Option (integerShift × ℝ)) :
    FiniteRankModel.size2 (M := M) (SubmoduleModel.Sub.columnImageSpan v fun i => (a i).elim ⊤ (indexedStep fun c => F (x' c))) =
      FiniteRankModel.size2 (M := M) (SubmoduleModel.Sub.columnImageSpan v fun i => (a i).elim ⊤ (indexedStep fun c => F (x c))) := by
  refine tendsto_nhds_unique tendsto_const_nhds (GaussianLimits.tendsto_dim_span_of_tendsto (⊤ : Filter Unit)
    (fun _ => M) (fun _ => r.mass) (fun _ c => F (x' c)) M r.mass (fun c => F (x c))
    (fun c => x c = PartitionPath.zeroPath) z
    (fun _ c hc => show F (x' c) = 0 by rw [z' c hc, r.zero])
    (fun c hc => show F (x c) = 0 by rw [hc, r.zero])
    (fun c hc b => law_singleton_zero r hQ h (hx c) hc b) (fun v a β hWitness => ?_) v a)
  show Tendsto (fun _ => integratedStepDimension v (fun k => F (x' (a k))) β) ⊤ (𝓝 (integratedStepDimension v (fun k => F (x (a k))) β))
  rw [eval_eq_functional r hWitness (fun k => hx' (a k)), eval_eq_functional r hWitness (fun k => hx (a k)), e v a β hWitness]
  exact tendsto_const_nhds

theorem dim_eq_of_functional_eq {integerShift : Type} (x x' : integerShift → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zeroPath ∧ x' a = PartitionPath.zeroPath) (z' : ∀ a, x a = PartitionPath.zeroPath ↔ x' a = PartitionPath.zeroPath)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → integerShift) (β : κ → ℝ),
      HasStandardBasisColumns v → J ⟨v, fun i => x' (a i), β⟩ = J ⟨v, fun i => x (a i), β⟩)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ) (a : κ → integerShift) (b : κ → ℝ) :
    FiniteRankModel.size2 (M := M) (SubmoduleModel.Sub.columnImageSpan v fun i => (F (x' (a i))).step (b i)) =
      FiniteRankModel.size2 (M := M) (SubmoduleModel.Sub.columnImageSpan v fun i => (F (x (a i))).step (b i)) := by
  obtain ⟨a₀, h₀, -⟩ := z
  exact dim_eq_of_functional_eq_aux r hQ h x x' hx hx' h₀ (fun c => (z' c).1) e v fun i => some (a i, b i)
theorem exists_restricted_action : ∃ (M' : FiniteRankModel.{0} ℚ) (F' : PartitionPath N → M'.F), DegreeCompatible Q J M' F' ∧
    ∀ (ι : Type) [Fintype ι], M'.approxClosure (stepSet Q F') ι = Set.univ := by
  classical
  let φ := FiniteRankModel.mapFiltration (M.closureInclusion (stepSet Q F)) (FiniteRankModel.closureInclusion_preserves Unit)
  have mem : ∀ x, Q x → F x ∈ Set.range φ := fun x hx => by
    rw [FiniteRankModel.range_filtrationMap_eq]
    exact fun a => FiniteRankModel.generated_mem_approxClosure (.gen ⟨x, a, hx, rfl⟩)
  let F' : PartitionPath N → (M.gen (stepSet Q F)).F := fun x => if hx : Q x then (mem x hx).choose else 0
  have hF' : ∀ x, Q x → φ (F' x) = F x := fun x hx => by
    simpa only [F', hx, ↓reduceDIte] using (mem x hx).choose_spec
  refine ⟨_, F', ⟨FiniteRankModel.closureInclusion_preserves.mass2.symm.trans r.mass, ?_, fun s hs => ?_⟩, fun ι _ => ?_⟩
  · refine (FiniteRankModel.isometry_isoTransfer _ _).injective (?_ : φ (F' PartitionPath.zeroPath) = φ 0)
    exact (hF' _ hQ.zero).trans (r.zero.trans (FiniteRankModel.isoTransfer_zero _ _).symm)
  · rw [← r.deg s hs, integrated_column_dimension_eq_integral, integrated_column_dimension_eq_integral,
      ← GaussianLimits.integral_stat_map_eq FiniteRankModel.closureInclusion_preserves s.v (fun i => F' (s.x i)) s.β]
    exact congrArg (integratedStepDimension s.v · s.β) (funext fun i => hF' _ (hs.1 i))
  · refine Set.eq_univ_of_univ_subset ?_
    rw [← FiniteRankModel.approxClosure_preimage_eq_univ (𝒰 := stepSet Q F) (ι := ι)]
    refine FiniteRankModel.approxClosure.mono fun U hU => FiniteRankModel.generated_mem_approxClosure (.gen ?_)
    obtain ⟨x, a, hx, e⟩ := hU
    refine ⟨x, a, hx, FiniteRankModel.closureInclusion_preserves.injective_apply_zero ?_⟩
    rw [e, ← hF' x hx, FiniteRankModel.isoTransfer_step]
theorem exists_lifted_group_action (gen : ∀ (ι : Type) [Fintype ι], M.approxClosure (stepSet Q F) ι = Set.univ) :
    ∃ a : SubmoduleModel.GroupAction2 (finiteRenamingGroup N) M.toSubmoduleModel,
      (∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := M) ((a.hom g).app ι S) = FiniteRankModel.size2 S) ∧
      ∀ (g : finiteRenamingGroup N) x b, Q x → (a.hom g).app Unit ((F x).step b) = (F (x.move g.1)).step b := by
  let _ : MulAction (finiteRenamingGroup N) ({x // Q x} × ℝ) :=
    { smul := fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have hRangeEq : Set.range (stepAt Q F) = stepSet Q F := Set.ext fun U =>
    ⟨fun ⟨p, e⟩ => ⟨p.1.1, p.2, p.1.2, e.symm⟩, fun ⟨x, a, hx, e⟩ => ⟨(⟨x, hx⟩, a), e.symm⟩⟩
  obtain ⟨b, hb⟩ := FiniteRankModel.exists_lifted_group_action (G := finiteRenamingGroup N) M (stepAt Q F)
      (fun ι _ => by rw [hRangeEq]; exact gen ι) (by
    intro g ι κ _ _ a t
    rw [← FiniteRankModel.combine_eq_iSup, ← FiniteRankModel.combine_eq_iSup]
    exact (dim_eq_of_functional_eq_aux r hQ h (fun c : {x // Q x} => c.1) (fun c => c.1.move g.1)
      (fun c => c.2) (fun c => hQ.move c.2 g.2) (a₀ := ⟨PartitionPath.zeroPath, hQ.zero⟩) rfl
      (fun c (hc : c.1 = _) => show c.1.move g.1 = _ by rw [hc, PartitionPath.move_zero])
      (fun v a' β hWitness => h.functional_axioms.move ⟨v, fun i => (a' i).1, β⟩ g.1 ⟨fun i => (a' i).2, hWitness⟩ g.2)
      t a).symm)
  exact ⟨b.toGroupAction2, b.size2, fun g x c hx => hb g (⟨x, hx⟩, c)⟩
end DegreeCompatible

end AuxiliaryTheory
