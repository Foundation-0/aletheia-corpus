/- Reading edition
Derives properties of realizations, showing realized subspaces lie in the lattice and
computing volumes and relative distances of their shifts through the given function, with
scaling compatibility, group actions and nested power bounds.
-/

module
public import P.Auxiliary.R.RealizationUpperRays
import P.Auxiliary.L.LevelPointVolumeRepresentation
import P.Auxiliary.S.ScalarActionAndEigenSubmodules

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [SizedIndex N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}

theorem nonempty_realization (hQ : ChainClosure Q) (h : IsPartitionModel Q J Δ) (hf : NestedPowerBound Q J f) : Nonempty (Realization Q f) :=
  ⟨NestedPowerBound.toShiftValuedLattice2 (hf.toLevelChain hQ h).exists_realization4.some⟩

namespace Realization
variable (R : Realization Q f) (hQ : ChainClosure Q)
theorem U_mem_lattice {x : PartitionPath N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [Closed2.shift_zero (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem volume_shift_U {x : PartitionPath N} (hx : Q x) (hf : IsAdmissibleFunctional Q f) (ϑ : ℝ) :
    R.T.toMeasuredLattice.volume3 (R.T.scale2 (-ϑ) (R.U x)) = ϑ := by
  simpa [PathScheme.diagonal, SubmoduleModel.Sub.span_one_unit] using (R.value (PathScheme.diagonal (fun _ : Unit => x) fun _ => ϑ)
    (PathScheme.isStandard_diagonal (fun _ => hx) _)).trans (hf.diag _ _ fun _ => hx)
private theorem volume_sup_shift_U {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toMeasuredLattice.volume3 (R.T.scale2 (-β) (R.U x) ⊔ R.T.scale2 (-β') (R.U x')) = f (PathScheme.shiftedPair x β x' β') := by
  rw [← R.value _ (PathScheme.admissible_weighted_pair hx hx' β β'), SubmoduleModel.Sub.span_bool_eq_sup]
  simp [PathScheme.shiftedPair, SubmoduleModel.Sub.mapVector_one]
theorem rel_U_level {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : IsAdmissibleFunctional Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.scale2 (-ϑ) (R.U x'))).toReal = f (PathScheme.pairOfPaths x x' ϑ) - ϑ := by
  have e := R.volume_sup_shift_U hx hx' 0 ϑ
  rw [neg_zero, Closed2.shift_zero (R.mem x hx), hf.weighted_pair_eq_tower_add hx hx', sub_zero, add_zero] at e
  rw [Closed2.rel_toReal (R.U_mem_lattice hx) (Closed2.shift_mem_lattice _ (R.U_mem_lattice hx')), e, R.volume_shift_U hx' hf]
private theorem shift_eq_tensor_pow_neg {x : PartitionPath N} (hx : Q x) (s : ℝ) :
    (ShiftValuedLattice.shift s (⟨_, R.U_mem_lattice hx⟩ : R.T.L Unit)).1 = R.T.scale2 (-s) (R.U x) := by
  have e := R.T.tensorPowEqShift (-s) ⟨_, R.U_mem_lattice hx⟩
  rw [neg_neg] at e
  exact e.symm
private theorem le_shift_of_nonneg2 {x : PartitionPath N} (hx : Q x) {s : ℝ} (hs : 0 ≤ s) :
    (⟨_, R.U_mem_lattice hx⟩ : R.T.L Unit) ≤ ShiftValuedLattice.shift s ⟨_, R.U_mem_lattice hx⟩ := by
  exact ((Closed2.shift_zero (R.mem x hx)).symm.le.trans (Closed2.shift_antitone (neg_nonpos.2 hs) (R.mem x hx))).trans
    (R.shift_eq_tensor_pow_neg hx s).ge
private theorem lattice_rel_shift_U {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : IsAdmissibleFunctional Q f) (r : ℝ) :
    ValuedLattice.rel (⟨_, R.U_mem_lattice hx⟩ : R.T.L Unit) (ShiftValuedLattice.shift r ⟨_, R.U_mem_lattice hx'⟩) = f (PathScheme.pairOfPaths x x' r) - r := by
  have m := MeasuredLattice.volume_sup_add_inf (⟨_, R.U_mem_lattice hx⟩ : R.T.L Unit) (ShiftValuedLattice.shift r ⟨_, R.U_mem_lattice hx'⟩)
  have e := R.rel_U_level hx hx' hf r
  rw [Closed2.rel_toReal (R.U_mem_lattice hx) (Closed2.shift_mem_lattice _ (R.U_mem_lattice hx'))] at e
  simp only [Sublattice.coe_sup, Sublattice.coe_inf, R.shift_eq_tensor_pow_neg hx'] at m
  change R.T.toMeasuredLattice.volume3 (R.U x) - R.T.toMeasuredLattice.volume3 (R.U x ⊓ (ShiftValuedLattice.shift r _ : R.T.L Unit).1) = _
  rw [R.shift_eq_tensor_pow_neg hx']
  linarith
private theorem integrable_rel_of_gaussian_bound {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : IsAdmissibleFunctional Q f) {d : ℝ}
    (h : ∀ r, f (PathScheme.pairOfPaths x x' r) - r ≤ gaussianHinge d r) : IntegrableOn (fun r =>
      ValuedLattice.rel (⟨_, R.U_mem_lattice hx⟩ : R.T.L Unit) (ShiftValuedLattice.shift r ⟨_, R.U_mem_lattice hx'⟩)) (Set.Ioi 0) := by
  refine integrableOn_of_le_gaussianHinge (fun r r' hr => ?_) (fun r => ?_) (d := d) fun r => ?_
  · refine sub_le_sub_left (ValuedLattice.val_mono (inf_le_inf_left _ ?_)) _
    rw [show r' = r + (r' - r) by ring, ShiftValuedLattice.shift_add]
    exact (ShiftValuedLattice.shift r).monotone (R.le_shift_of_nonneg2 hx' (sub_nonneg.2 hr))
  · exact sub_nonneg.2 (ValuedLattice.val_mono inf_le_left)
  · exact (R.lattice_rel_shift_U hx hx' hf r).trans_le (h r)
include hQ in
theorem exists_point_of_gaussian_bound (hf : IsAdmissibleFunctional Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → PartitionPath.ComparableOn I x x' →
      f (PathScheme.pairOfPaths x x' ϑ) ≤ ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ) {x : PartitionPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toMeasuredLattice.volume3 (R.U x) = 0 := by
  have hb : (ShiftValuedLattice.base : R.T.L Unit) = ⟨_, R.U_mem_lattice hQ.zero⟩ :=
    Subtype.ext ((SubmoduleModel.Sub.pow_unit R.T.o).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.U_mem_lattice hx⟩, fun s hs => R.le_shift_of_nonneg2 hx hs, ?_, ?_⟩, rfl, ?_⟩
  · exact hb ▸ R.integrable_rel_of_gaussian_bound hx hQ.zero hf fun r => (hQ.tower_zero_bounds hp hx r).1
  · exact hb ▸ R.integrable_rel_of_gaussian_bound hQ.zero hx hf fun r => (hQ.tower_zero_bounds hp hx r).2
  · simpa [Closed2.shift_zero (R.mem x hx)] using R.volume_shift_U hx hf 0
include hQ in
theorem exists_point_of_nested_bound (h : IsPartitionModel Q J Δ) (hf : NestedPowerBound Q J f) {x : PartitionPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toMeasuredLattice.volume3 (R.U x) = 0 :=
  R.exists_point_of_gaussian_bound hQ hf.additionLawsExistIff (fun I x x' ϑ => NestedPowerBound.tower_height_le h hf I x x' ϑ) hx
include hQ in
private theorem volume_join_shifted_unit_eq {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toMeasuredLattice.volume3 (R.T.joinShiftedUnit φ (SubmoduleModel.Sub.columnImageSpan s.v fun i => R.T.scale2 (-s.β i) (R.U (s.x i)))) = f (s.joinShiftedUnit φ) := by
  rw [← R.value _ (PathScheme.admissible_append_identity hQ.zero hx φ)]
  have e : (fun i => R.T.scale2 (-(s.joinShiftedUnit φ).β i) (R.U ((s.joinShiftedUnit φ).x i))) =
      Sum.elim (fun i => R.T.scale2 (-s.β i) (R.U (s.x i))) fun _ => R.T.scale2 φ R.T.o := by
    funext i; rcases i with i | i <;> simp [PathScheme.joinShiftedUnit, R.U_zero]
  rw [e, show (s.joinShiftedUnit φ).v = Matrix.fromCols s.v 1 from rfl, SubmoduleModel.Sub.columnSpan_fromCols, SubmoduleModel.Sub.span_one_eq_pow, Closed2.joinShiftedUnit,
    Closed2.shift_pow _ (R.U_zero ▸ R.mem _ hQ.zero)]
include hQ in
theorem volume_span_shift_scale {integerShift : Type} (x x' : integerShift → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zeroPath ∧ x' a = PartitionPath.zeroPath) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → integerShift) (β : κ → ℝ),
      HasStandardBasisColumns v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (hWitness : IsRightInvertible v) (a : κ → integerShift) (β : κ → ℝ) :
    R.T.toMeasuredLattice.volume3 (SubmoduleModel.Sub.columnImageSpan v fun i => R.T.scale2 (c * β i) (R.U (x' (a i)))) =
      c * R.T.toMeasuredLattice.volume3 (SubmoduleModel.Sub.columnImageSpan v fun i => R.T.scale2 (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨z, hz, hz'⟩ := z
  have mem : ∀ (y : integerShift → PartitionPath N), (∀ a, Q (y a)) → ∀ γ : κ → ℝ,
      SubmoduleModel.Sub.columnImageSpan v (fun i => R.T.scale2 (γ i) (R.U (y (a i)))) ∈ R.T.L ρ := fun y hy γ =>
    R.T.toMeasuredLattice.combine_mem hWitness fun i => Closed2.shift_mem_lattice _ (R.U_mem_lattice (hy _))
  have key : ∀ φ, R.T.toMeasuredLattice.volume3 (R.T.joinShiftedUnit (c * φ) (SubmoduleModel.Sub.columnImageSpan v fun i => R.T.scale2 (c * β i) (R.U (x' (a i))))) =
      c * R.T.toMeasuredLattice.volume3 (R.T.joinShiftedUnit φ (SubmoduleModel.Sub.columnImageSpan v fun i => R.T.scale2 (β i) (R.U (x (a i))))) := fun φ => by
    have h₁ := R.volume_join_shifted_unit_eq hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
    have h₂ := R.volume_join_shifted_unit_eq hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
    simp only [neg_neg] at h₁ h₂
    rw [h₁, h₂]
    have u : HasStandardBasisColumns (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j => ⟨Sum.inr j, fun j' => by
      simp [Matrix.one_apply]⟩
    simp only [PathScheme.joinShiftedUnit]
    convert e _ (Sum.elim a fun _ => z) (Sum.elim (fun i => -β i) fun _ => -φ) u using 3 <;>
      (try simp only [PathScheme.mk.injEq, true_and, and_true]) <;> funext i <;> rcases i with i | i <;> simp [hz, hz']
  refine tendsto_nhds_unique (((Closed2.tendsto_volume_joinShiftedUnit (mem x' hx' _)).comp
    (tendsto_id.const_mul_atTop hc)).congr key) ((Closed2.tendsto_volume_joinShiftedUnit (mem x hx _)).const_mul c)
include hQ in
theorem exists_lifted_group_action (hf : IsAdmissibleFunctional Q f) :
    ∃ a : R.T.GroupAction2 (finiteRenamingGroup N), ∀ (g : finiteRenamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  classical
  have ho : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have hq : ∀ o : Option {x // Q x}, Q (o.elim PartitionPath.zeroPath Subtype.val) := fun o => by
    cases o <;> simp [hQ.zero, Subtype.prop]
  obtain ⟨a, ha⟩ := R.T.exists_lifted_group_action _ R.gen (Γ := finiteRenamingGroup N)
    (fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun p => by simp [PartitionPath.move_one])
    (fun g h p => by simp [PartitionPath.move_mul]) (fun g ρ κ _ _ v p hWitness => by
      simpa using R.volume_span_shift_scale hQ (fun o : Option {x // Q x} => o.elim PartitionPath.zeroPath Subtype.val)
        (fun o => (o.elim PartitionPath.zeroPath Subtype.val).move g.1) hq (fun o => hQ.move (hq o) g.2)
        ⟨none, rfl, PartitionPath.move_zero _⟩ 1 (fun w b γ hw => by
          simp only [one_mul]
          exact hf.move ⟨w, _, γ⟩ g.1 ⟨fun i => hq (b i), hw⟩ g.2)
        one_pos v hWitness (fun i => some (p i).1) fun i => (p i).2)
    ⟨(⟨PartitionPath.zeroPath, hQ.zero⟩, 0), by simp [R.U_zero, Closed2.shift_zero ho], fun g => by
      simp [PartitionPath.move_zero, R.U_zero, Closed2.shift_zero ho]⟩
    (fun t p => ⟨(p.1, t + p.2), Closed2.shift_add5 _ _ (R.mem _ p.1.2),
      fun g => Closed2.shift_add5 _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩)
  exact ⟨a, fun g x hx => by
    simpa [Closed2.shift_zero (R.mem _ hx), Closed2.shift_zero (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)⟩
section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : PathScheme N Unit Bool, s.IsStandard Q → (s.scaleColumn true q t).IsStandard Q → f (s.scaleColumn true q t) = f s)
include H
include hQ
private theorem volume_sup_smul_shift_eq {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toMeasuredLattice.volume3 (R.T.scale2 (-β) (R.U x) ⊔ (R.T.scale2 (-(β' + t)) (R.U x')).smul q) =
      R.T.toMeasuredLattice.volume3 (R.T.scale2 (-β) (R.U x) ⊔ R.T.scale2 (-β') (R.U x')) := by
  have hWitness : ((PathScheme.shiftedPair x β x' β').scaleColumn true q t).IsStandard Q :=
    ⟨fun b => by cases b <;> simpa [PathScheme.scaleColumn, PathScheme.shiftedPair], fun _ => ⟨false, fun _ => by simp [PathScheme.scaleColumn, PathScheme.shiftedPair]⟩⟩
  rw [R.volume_sup_shift_U hx hx', ← H _ (PathScheme.admissible_weighted_pair hx hx' β β') hWitness, ← R.value _ hWitness, SubmoduleModel.Sub.span_bool_eq_sup]
  simp [PathScheme.scaleColumn, PathScheme.shiftedPair, SubmoduleModel.Sub.mapVector_one, SubmoduleModel.Sub.mapVector_const_eq_map_smul_one, SubmoduleModel.Sub.smul_eq_map_smul_one]
private theorem is_eigen_U {x : PartitionPath N} (hx : Q x) : R.T.IsEigen q t (R.U x) := by
  have hU := R.mem x hx
  have hA : (R.T.scale2 (-t) (R.U x)).smul q ∈ R.T.C Unit := Closed2.smul_mem_C q (R.T.tensorPow_mem _ _ hU)
  have le : (R.T.scale2 (-t) (R.U x)).smul q ≤ R.U x := by
    have v := R.volume_sup_smul_shift_eq hQ H hx hx 0 0
    simp only [neg_zero, zero_add, Closed2.shift_zero hU, sup_idem] at v
    have hAB : R.U x ⊔ (R.T.scale2 (-t) (R.U x)).smul q ∈ R.T.L Unit := by
      rw [sup_comm, SubmoduleModel.Sub.smul_eq_map_smul_one]
      exact R.T.map3 _ _ (Closed2.shift_mem_lattice _ (R.U_mem_lattice hx)) _ (R.U_mem_lattice hx)
    exact le_sup_right.trans (Closed2.eq_of_le_of_volume_ge (R.U_mem_lattice hx) hAB le_sup_left v.le).ge
  have e : (R.T.scale2 (-t) (R.U x)).smul q = R.U x := le_antisymm le (Closed2.le_of_le_joinShiftedUnit hU hA fun φ => by
    refine (Closed2.height_le_append_identity _ _).trans (Closed2.eq_of_le_of_volume_ge (Closed2.joinShiftedUnit_mem_lattice _ hA) (Closed2.joinShiftedUnit_mem_lattice _ hU)
      (sup_le_sup_right le _) ?_).ge
    have v := R.volume_sup_smul_shift_eq hQ H hQ.zero hx (-φ) 0
    simp only [neg_neg, zero_add, neg_zero, Closed2.shift_zero hU, R.U_zero] at v
    simp only [Closed2.joinShiftedUnit, SubmoduleModel.Sub.pow_unit, sup_comm _ (R.T.scale2 (φ : ℝ) R.T.o), v, le_refl])
  refine ⟨hU, ?_⟩
  rw [← congrArg (R.T.scale2 t) e, Closed2.shift_smul t q (R.T.tensorPow_mem _ _ hU), ← Closed2.shift_add5 _ _ hU, add_neg_cancel,
    Closed2.shift_zero hU]
private theorem smul_eq_shift_of_mem_closed {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.scale2 t S :=
  (Closed2.IsEigen.of_generated_mem_C (R.U_zero ▸ R.is_eigen_U hQ H hQ.zero) R.gen
    (fun p => (R.is_eigen_U hQ H p.1.2).scale2 p.2) hS).eq
end Scalar
end Realization
theorem Realization.place_tree_compatible {ℓ : ℕ} (hℓ : ℓ.Prime) (R : Realization Q (Δ ℓ)) (hQ : ChainClosure Q) (h : IsPartitionModel Q J Δ) :
    R.T.isPadicScaling ℓ :=
  Closed2.prime_property (fun _ hS => R.smul_eq_shift_of_mem_closed hQ (q := ℓ) (t := 1)
    (fun s hs hs' => h.primeDefects.prime ℓ hℓ s true hs hs') hS) hℓ
theorem Realization.is_trivial_scaling (R : Realization Q J) (hQ : ChainClosure Q) (h : IsPartitionModel Q J Δ) : R.T.isTrivialScaling := by
  intro ι _ _ S hS q hq
  rw [← SubmoduleModel.Sub.smul_eq_map_smul_one, R.smul_eq_shift_of_mem_closed hQ (t := 0) (fun s hs hs' => h.unit s true q hq hs hs') hS, Closed2.shift_zero hS]
set_option linter.unusedVariables false in
theorem NestedPowerBound.scheme_sub_le_sum_pair (hQ : ChainClosure Q) (h : IsPartitionModel Q J Δ) (hf : NestedPowerBound Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : PathScheme N ρ κ) (x' : κ → PartitionPath N) (hs : s.IsStandard Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (PathScheme.pairOfPaths (s.x i) (x' i) 0) := by
  refine sub_le_iff_le_add'.2 ((hf.additionLawsExistIff.height_replace_columns_le (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.additionLawsExistIff.weighted_pair_comm (hx' i) (hs.1 i), hf.additionLawsExistIff.weighted_pair_eq_tower_add (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (PathScheme.admissible_weighted_pair (hs.1 i) (hx' i) 0 0)

end AuxiliaryTheory
