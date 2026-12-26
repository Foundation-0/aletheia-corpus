/- Reading edition
Constructs realizations of shift data from measured lattices and proves an abstract group
action on the data lifts to a lattice group action compatible with the realization map.
-/

module
public import P.Auxiliary.S.ShiftDataAndRealizationsPart2
import P.Auxiliary.C.CorrespondingSubmodulesTransfer
import P.Auxiliary.L.LimitFiltrationTowerCompletion

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

theorem MeasuredLattice.exists_equivalent_closed_lattice (N : MeasuredLattice.{0} ℤ) (h : N.ShiftChainCondition) :
    ∃ T : Closed2, Nonempty (N.EquivariantBasisChanges T.toMeasuredLattice) := by
  obtain ⟨r⟩ := SubmoduleTheory.exists_measurable_rep (M := N.toMeasuredSystem) (SubmoduleTheory.baseSequence_antitone (N := N))
  exact ⟨SubmoduleTheory.closure_subset2 r h, ⟨SubmoduleTheory.copyEquivariantBasisChanges r h⟩⟩

namespace Closed2
variable {C : Closed2} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
private theorem shift_origin_pow (φ : ℝ) : C.scale2 φ (C.o.pow ι) = C.toMeasuredLattice.shiftedBase φ ι := C.tensorPowEqShift φ ⟨_, C.base_mem_closed ι⟩
private theorem eq_of_join_shifted_unit_nat_eq (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.joinShiftedUnit φ S = C.joinShiftedUnit φ S') : S = S' :=
  le_antisymm (le_of_le_joinShiftedUnit hS hS' fun φ => h φ ▸ le_sup_left) (le_of_le_joinShiftedUnit hS' hS fun φ => h φ ▸ le_sup_left)
private theorem join_shifted_unit_shift (t φ : ℝ) (hS : S ∈ C.C ι) : C.joinShiftedUnit φ (C.scale2 t S) = C.scale2 t (C.joinShiftedUnit (φ - t) S) :=
  C.tensorPow_limit_sup_shiftedBase t φ S hS
private theorem base_mem_closed_unit2 : C.o ∈ C.C Unit := pow_unit C.o ▸ base_pow_mem_closed (T := C) (ι := Unit)
private theorem join_shifted_unit_origin {φ : ℝ} (h : 0 ≤ φ) : C.joinShiftedUnit φ C.o = C.o :=
  sup_eq_left.2 ((C.pow_le_pow_of_le φ h _ (base_pow_mem_closed (ι := Unit))).trans (pow_unit C.o).le)
end Closed2

private theorem span_sup_const_sup_pow_eq {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (W : M.Sub Unit) :
    (SubmoduleModel.Sub.columnImageSpan v fun i => U i ⊔ W) ⊔ W.pow ρ = SubmoduleModel.Sub.columnImageSpan v U ⊔ W.pow ρ := by
  have : (SubmoduleModel.Sub.columnImageSpan v fun _ => W) ≤ W.pow ρ := Finset.sup_le fun i _ => SubmoduleTheory.mapVector_le_pow _ _
  rw [SubmoduleTheory.columnSpan_sup, sup_assoc, sup_eq_right.2 this]

namespace ShiftData
variable {T : Type} [Preorder T] (τ : ShiftData T)

private theorem ModelRealization.exists_closed_join_representative {τ : ShiftData T} (P : τ.ModelRealization) {C : Closed2} (e : P.N.EquivariantBasisChanges C.toMeasuredLattice)
    (l : T) : ∃ V ∈ C.C Unit, ∀ φ, e.Corresponds2 (P.U l ⊔ P.N.shiftedBase φ Unit) (C.joinShiftedUnit φ V) := by
  have hc : ∀ n : ℕ, e.Corresponds2 (P.U l ⊔ P.N.shiftedBase n Unit) (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1 := fun n => ⟨_, rfl⟩
  have hp : ∀ φ, e.Corresponds2 (P.N.shiftedBase φ Unit) (C.scale2 φ (C.o.pow Unit)) := fun φ => by rw [Closed2.shift_origin_pow]; exact e.corresponding_shifted_base φ
  obtain ⟨V, hV, hLimit⟩ := C.limit _ (fun n => (hc n).mem_hom_iff_intertwines) fun n => (hc n).unique2 (by
    have := (hc (n + 1)).sup2 (hp n)
    rwa [sup_assoc, sup_eq_right.2 (SubmoduleTheory.shiftedBase_antitone (ι := Unit) (by simp))] at this)
  refine ⟨V, hV, fun φ => ?_⟩
  have hn := Nat.le_ceil φ
  have := (hc ⌈φ⌉₊).sup2 (hp φ)
  rwa [sup_assoc, sup_eq_right.2 (SubmoduleTheory.shiftedBase_antitone hn), ← hLimit, sup_assoc,
    sup_eq_right.2 (Closed2.shift_antitone hn Closed2.base_pow_mem_closed)] at this

theorem ModelRealization.exists_realization4 {τ : ShiftData T} (P : τ.ModelRealization) {C : Closed2} (e : P.N.EquivariantBasisChanges C.toMeasuredLattice) :
    Nonempty τ.Real := by
  choose V hV hInfiniteBound using P.exists_closed_join_representative e
  have hLimitUnique : ∀ {l : T} {S : C.Sub Unit}, S ∈ C.C Unit → (∀ n : ℕ, e.Corresponds2 (P.U l ⊔ P.N.shiftedBase n Unit) (C.joinShiftedUnit n S)) → V l = S :=
    fun hS h => Closed2.eq_of_join_shifted_unit_nat_eq (hV _) hS fun n => (hInfiniteBound _ n).unique2 (h n)
  refine ⟨{
    C := C
    U := V
    mem := hV
    mono := fun l l' hl => Closed2.le_of_le_joinShiftedUnit (hV l) (hV l') fun n =>
      le_sup_left.trans ((hInfiniteBound l n).mono (hInfiniteBound l' n) (sup_le_sup_right (P.mono hl) _))
    origin2 := hLimitUnique Closed2.base_mem_closed_unit2 fun n => ?_
    shift4 := fun ϑ l => hLimitUnique (C.tensorPow_mem _ _ (hV l)) fun n => ?_
    gen := e.gen (fun p => hInfiniteBound p.1 p.2) P.gen
    value := fun φ ρ κ _ _ v l => ?_ }⟩
  · have ho : P.U τ.o = P.N.shiftedBase 0 Unit := by
      rw [← P.origin2 0, neg_zero]
      exact le_antisymm (P.mono (τ.le_shift_of_nonneg 0 le_rfl _)) (P.mono (τ.shift_zero_le _))
    rw [Closed2.join_shifted_unit_origin n.cast_nonneg, ho, sup_eq_left.2 (SubmoduleTheory.shiftedBase_antitone n.cast_nonneg), ← Closed2.pow_unit C.o,
      ← Closed2.shift_zero Closed2.base_pow_mem_closed, Closed2.shift_origin_pow]
    exact e.corresponding_shifted_base 0
  · have h1 : (P.N.shift ϑ Unit ⟨_, (hInfiniteBound l (n + ϑ)).1⟩).1 = P.U (τ.sh ϑ l) ⊔ P.N.shiftedBase (n + ϑ - ϑ) Unit :=
      P.shift ϑ (n + ϑ) l
    have h2 := C.tensorPowEqShift (-ϑ) ⟨_, (hInfiniteBound l (n + ϑ)).mem_hom_iff_intertwines⟩
    rw [neg_neg] at h2
    have := (hInfiniteBound l (n + ϑ)).shift ϑ
    rwa [h1, ← h2, add_sub_cancel_right, ← sub_neg_eq_add, ← Closed2.join_shifted_unit_shift _ _ (hV l)] at this
  · rw [← P.value φ v l]
    have key := MeasuredLattice.EquivariantBasisChanges.Corresponds2.columnSpan_sup v (fun i => hInfiniteBound (l i) φ) (e.corresponding_shifted_base (ι := ρ) φ)
    simp only [Closed2.joinShiftedUnit] at key
    rw [← SubmoduleTheory.pow_shiftedBase_unit (N := P.N) (ι := ρ) φ, span_sup_const_sup_pow_eq, ← SubmoduleTheory.pow_shiftedBase_unit (N := C.toMeasuredLattice) (ι := ρ) φ,
      ← Closed2.shift_origin_pow (ι := Unit), Closed2.pow_unit C.o, span_sup_const_sup_pow_eq] at key
    rw [Closed2.joinShiftedUnit, Closed2.shift_pow φ Closed2.base_mem_closed_unit2, ← SubmoduleTheory.pow_shiftedBase_unit (N := P.N) (ι := ρ) φ]
    exact key.volume3

namespace Real
variable {τ} (R : τ.Real)

private theorem representative_eq_of_antisymm_rel {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem span_join_shifted_unit_eq_from_cols {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.scale2 (φ i) R.C.o) :
    (SubmoduleModel.Sub.columnImageSpan v fun i => R.C.joinShiftedUnit (φ i) (R.U (l i))) = SubmoduleModel.Sub.columnImageSpan (Matrix.fromCols v v) fun i => R.U (l' i) := by
  rw [SubmoduleTheory.columnSpan_fromCols]
  simp only [Closed2.joinShiftedUnit, Closed2.pow_unit, h₁, h₂]
  exact SubmoduleTheory.columnSpan_sup v _ _

private theorem volume_eq_of_r_eq {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (SubmoduleModel.Sub.columnImageSpan v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (SubmoduleModel.Sub.columnImageSpan v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toMeasuredLattice.volume3 (SubmoduleModel.Sub.columnImageSpan v fun i => R.U (l i)) = R.C.toMeasuredLattice.volume3 (SubmoduleModel.Sub.columnImageSpan v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (Closed2.tendsto_volume_joinShiftedUnit hl)
    ((Closed2.tendsto_volume_joinShiftedUnit hl').congr fun φ => by rw [R.value, R.value, h])

end Real

theorem Real.exists_lifted_group_action {τ : ShiftData T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.GroupAction2 Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hShiftTensorPow : ∀ φ, R.U (τ.sh (-φ) τ.o) = R.C.scale2 φ R.C.o := fun φ => by rw [R.shift4, R.origin2, neg_neg]
  have hActionShiftTensorPow : ∀ g φ, R.U (ψ g (τ.sh (-φ) τ.o)) = R.C.scale2 φ R.C.o := fun g φ => by
    rw [R.representative_eq_of_antisymm_rel (shift g _ _), R.shift4, R.representative_eq_of_antisymm_rel (base g), R.origin2, neg_neg]
  obtain ⟨a, ha⟩ := R.C.exists_lifted_group_action (fun p : T × ℝ => R.C.joinShiftedUnit p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.representative_eq_of_antisymm_rel (one p.1)])
    (fun g h p => by simp only [R.representative_eq_of_antisymm_rel (mul g h p.1)])
    (fun g ρ κ _ _ v α hAlpha => by
      let l' : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.span_join_shifted_unit_eq_from_cols v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun j => ψ g (l' j))
        (fun _ => rfl) fun i => hActionShiftTensorPow g _
      have e₂ := R.span_join_shifted_unit_eq_from_cols v (fun i => (α i).1) (fun i => (α i).2) l' (fun _ => rfl) fun i => hShiftTensorPow _
      have hw : ∀ (l : κ → T) (φ : κ → ℝ), (SubmoduleModel.Sub.columnImageSpan v fun i => R.C.joinShiftedUnit (φ i) (R.U (l i))) ∈ R.C.L ρ :=
        fun l φ => R.C.toMeasuredLattice.combine_mem hAlpha fun i => R.C.supShiftedOriginMem _ _ (R.mem _)
      show R.C.toMeasuredLattice.volume3 (SubmoduleModel.Sub.columnImageSpan v fun i => R.C.joinShiftedUnit (α i).2 (R.U (ψ g (α i).1))) = _
      rw [e₁, e₂]
      exact R.volume_eq_of_r_eq _ (e₁ ▸ hw _ _) (e₂ ▸ hw _ _) fun φ => val g φ _ l')
    ⟨(τ.o, 0), by simp only [R.origin2, Closed2.join_shifted_unit_origin le_rfl], fun g => by
      simp only [R.representative_eq_of_antisymm_rel (base g), R.origin2, Closed2.join_shifted_unit_origin le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by
      simp only [R.shift4, neg_neg, Closed2.join_shifted_unit_shift _ _ (R.mem _), add_sub_cancel_right], fun g => by
      simp only [R.representative_eq_of_antisymm_rel (shift g _ _), R.shift4, neg_neg, Closed2.join_shifted_unit_shift _ _ (R.mem _), add_sub_cancel_right]⟩
  refine ⟨a, fun g l => Closed2.eq_of_join_shifted_unit_nat_eq (a.mem g _ (R.mem l)) (R.mem _) fun n => ?_⟩
  rw [← ha g (l, n)]
  show _ = a.app g (R.U l ⊔ _)
  rw [a.sup g _ (R.mem l) _ (R.C.tensorPow_mem _ _ Closed2.base_pow_mem_closed), a.app_tensorPow_base]
  rfl
end ShiftData

end AuxiliaryTheory
