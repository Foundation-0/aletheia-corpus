/- Reading edition
Develops shifts on closed subobjects of an auxiliary theory, showing they are additive,
order-preserving and compatible with joins, meets, maps, comaps, block sums and powers,
then derives step-index additivity and convergence of relative volumes.
-/

module
public import P.Auxiliary.C.ClosedSublatticesAndValuationScalingPart2
import P.Auxiliary.C.ClosedLimitsOfMonotoneSequences

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Closed2
variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem base_pow_mem_closed : T.o.pow ι ∈ T.C ι := T.closure3 ι (T.base_mem_closed ι)
theorem le_of_le_joinShiftedUnit (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.joinShiftedUnit φ S') : S ≤ S' :=
  ClosedSubmoduleTheory.le_of_le_joinShiftedUnit hS hS' h
theorem shift_zero (hS : S ∈ T.C ι) : T.scale2 0 S = S :=
  ClosedSubmoduleTheory.eq_of_joinShiftedUnit_eq (T.tensorPow_mem 0 S hS) hS fun φ => by
    rw [ClosedSubmoduleTheory.joinShiftedUnit_tensorPow 0 φ hS, ClosedSubmoduleTheory.shift_zero3 (ClosedSubmoduleTheory.lowSup_mem _ hS), sub_zero]
theorem shift_add5 (s t : ℝ) (hS : S ∈ T.C ι) : T.scale2 (s + t) S = T.scale2 s (T.scale2 t S) :=
  ClosedSubmoduleTheory.eq_of_joinShiftedUnit_eq (T.tensorPow_mem _ S hS) (T.tensorPow_mem s _ (T.tensorPow_mem t S hS)) fun φ => by
    rw [ClosedSubmoduleTheory.joinShiftedUnit_tensorPow (s + t) φ hS, ClosedSubmoduleTheory.joinShiftedUnit_tensorPow s φ (T.tensorPow_mem t S hS), ClosedSubmoduleTheory.joinShiftedUnit_tensorPow t _ hS,
      ClosedSubmoduleTheory.shift_add4 s t (ClosedSubmoduleTheory.lowSup_mem _ hS), sub_sub]
private theorem shift_neg_shift (t : ℝ) (hS : S ∈ T.C ι) : T.scale2 (-t) (T.scale2 t S) = S := by
  rw [← shift_add5 _ _ hS, neg_add_cancel, shift_zero hS]
private theorem shift_mono (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.scale2 t S ≤ T.scale2 t S' :=
  le_of_le_joinShiftedUnit (T.tensorPow_mem t S hS) (T.tensorPow_mem t S' hS') fun n => by
    rw [ClosedSubmoduleTheory.joinShiftedUnit_tensorPow t _ hS']
    exact ((ClosedSubmoduleTheory.height_le_append_identity (n : ℝ) _).trans (ClosedSubmoduleTheory.joinShiftedUnit_tensorPow t _ hS).le).trans <|
      ClosedSubmoduleTheory.shift_mono3 t (ClosedSubmoduleTheory.lowSup_mem _ hS) (ClosedSubmoduleTheory.lowSup_mem _ hS') (ClosedSubmoduleTheory.joinShiftedUnit_mono _ h)
theorem shift_le_shift_iff (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale2 t S ≤ T.scale2 t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, shift_mono t hS hS'⟩
  have := shift_mono (-t) (T.tensorPow_mem t S hS) (T.tensorPow_mem t S' hS') h
  rwa [shift_neg_shift t hS, shift_neg_shift t hS'] at this
theorem shift_antitone {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.scale2 t S ≤ T.scale2 s S := by
  rw [show t = s + (t - s) by ring, shift_add5 s _ hS]
  exact shift_mono s (T.tensorPow_mem _ S hS) hS (T.pow_le_pow_of_le _ (sub_nonneg.2 h) S hS)
private theorem shift_le_iff_le_neg_shift (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale2 t S ≤ S' ↔ S ≤ T.scale2 (-t) S' := by
  rw [← shift_le_shift_iff (-t) (T.tensorPow_mem t S hS) hS', shift_neg_shift t hS]
private theorem le_shift_iff_neg_shift_le (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.scale2 t S' ↔ T.scale2 (-t) S ≤ S' := by
  rw [← shift_le_shift_iff (-t) hS (T.tensorPow_mem t S' hS'), shift_neg_shift t hS']
theorem shift_bot (t : ℝ) : T.scale2 t (⊥ : T.Sub ι) = ⊥ :=
  le_bot_iff.1 ((shift_le_iff_le_neg_shift t (T.bot_mem' ι) (T.bot_mem' ι)).2 bot_le)
theorem shift_sup (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale2 t (S ⊔ S') = T.scale2 t S ⊔ T.scale2 t S' := by
  have h := (T.C ι).sup_mem hS hS'
  have h' := (T.C ι).sup_mem (T.tensorPow_mem t S hS) (T.tensorPow_mem t S' hS')
  exact le_antisymm
    ((shift_le_iff_le_neg_shift t h h').2 (sup_le ((shift_le_iff_le_neg_shift t hS h').1 le_sup_left) ((shift_le_iff_le_neg_shift t hS' h').1 le_sup_right)))
    (sup_le (shift_mono t hS h le_sup_left) (shift_mono t hS' h le_sup_right))
theorem shift_inf (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale2 t (S ⊓ S') = T.scale2 t S ⊓ T.scale2 t S' := by
  have h := (T.C ι).inf_mem hS hS'
  have h' := (T.C ι).inf_mem (T.tensorPow_mem t S hS) (T.tensorPow_mem t S' hS')
  exact le_antisymm (le_inf (shift_mono t h hS inf_le_left) (shift_mono t h hS' inf_le_right))
    ((le_shift_iff_neg_shift_le t h' h).2 (le_inf ((le_shift_iff_neg_shift_le t h' hS).1 inf_le_left) ((le_shift_iff_neg_shift_le t h' hS').1 inf_le_right)))
theorem shift_map (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.scale2 t (S.map g) = (T.scale2 t S).map g := by
  have hg := T.mapMem g S hS
  refine ClosedSubmoduleTheory.eq_of_joinShiftedUnit_eq (T.tensorPow_mem t _ hg) (T.mapMem g _ (T.tensorPow_mem t S hS)) fun φ => ?_
  rw [ClosedSubmoduleTheory.joinShiftedUnit_tensorPow t φ hg, ClosedSubmoduleTheory.joinShiftedUnit_map (φ - t) g S,
    ClosedSubmoduleTheory.shift_map_sup t g (ClosedSubmoduleTheory.lowSup_mem _ hS) (ClosedSubmoduleTheory.shifted_unit_mem _), ClosedSubmoduleTheory.shift_shift_unit,
    ← ClosedSubmoduleTheory.joinShiftedUnit_tensorPow t φ hS, ClosedSubmoduleTheory.joinShiftedUnit_map φ g (T.scale2 t S)]
private theorem shift_le_comap_iff (t : ℝ) (g : Matrix κ ι ℤ) {X : T.Sub ι} (hX : X ∈ T.C ι) {A : T.Sub κ}
    (hA : A ∈ T.C κ) : X ≤ (T.scale2 t A).comap2 g ↔ T.scale2 (-t) X ≤ A.comap2 g := by
  rw [← SubmoduleModel.Sub.map_le_iff_le_comap2, ← SubmoduleModel.Sub.map_le_iff_le_comap2, ← shift_map _ g hX, le_shift_iff_neg_shift_le t (T.mapMem g X hX) hA]
theorem shift_inf_comap (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.scale2 t (S ⊓ B.comap2 g) = T.scale2 t S ⊓ (T.scale2 t B).comap2 g := by
  have hL := T.inf_comap g S hS B hB
  have hR := T.inf_comap g _ (T.tensorPow_mem t S hS) _ (T.tensorPow_mem t B hB)
  refine le_antisymm ?_ ?_
  · rw [le_inf_iff, shift_le_comap_iff t g (T.tensorPow_mem t _ hL) hB, shift_neg_shift t hL]
    exact ⟨shift_mono t hL hS inf_le_left, inf_le_right⟩
  · rw [le_shift_iff_neg_shift_le t hR hL, le_inf_iff, ← shift_le_comap_iff t g hR hB]
    exact ⟨(le_shift_iff_neg_shift_le t hR hS).1 inf_le_left, inf_le_right⟩
theorem shift_blockSum (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.scale2 t (S.blockSum B) = (T.scale2 t S).blockSum (T.scale2 t B) := by
  have hL := T.sumMem S hS B hB
  have hR := T.sumMem _ (T.tensorPow_mem t S hS) _ (T.tensorPow_mem t B hB)
  have key : ∀ {X}, X ∈ T.C (ι ⊕ κ) → ∀ {A : T.Sub ι} {B' : T.Sub κ}, A ∈ T.C ι → B' ∈ T.C κ →
      (X ≤ (T.scale2 t A).blockSum (T.scale2 t B') ↔ T.scale2 (-t) X ≤ A.blockSum B') := by
    intro X hX A B' hA hB'
    rw [SubmoduleModel.Sub.prod_eq_inf_comap, SubmoduleModel.Sub.prod_eq_inf_comap, le_inf_iff, le_inf_iff, shift_le_comap_iff t _ hX hA, shift_le_comap_iff t _ hX hB']
  refine le_antisymm ((key (T.tensorPow_mem t _ hL) hS hB).2 (shift_neg_shift t hL).le) ?_
  exact (le_shift_iff_neg_shift_le t hR hL).2 ((key hR hS hB).1 le_rfl)
theorem pow_unit (n : T.Sub Unit) : n.pow Unit = n := SubmoduleModel.Sub.pow_unit n
private theorem finset_sup_mem_closed {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem shift_finset_sup (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.scale2 t (s.sup A) = s.sup fun j => T.scale2 t (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact shift_bot t
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, shift_sup t (h j) (finset_sup_mem_closed s h), ih]
theorem matrixSpan_mem_closed (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    SubmoduleModel.Sub.columnImageSpan v V ∈ T.C ι :=
  finset_sup_mem_closed _ fun i => T.mapMem _ _ (h i)
theorem shift_matrixSpan (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.scale2 t (SubmoduleModel.Sub.columnImageSpan v V) = SubmoduleModel.Sub.columnImageSpan v fun i => T.scale2 t (V i) := by
  unfold SubmoduleModel.Sub.columnImageSpan
  rw [shift_finset_sup t Finset.univ (A := fun i => SubmoduleModel.Sub.mapVector (fun j => v j i) (V i)) fun i =>
    T.mapMem _ _ (h i)]
  exact Finset.sup_congr rfl fun i _ => shift_map t _ (h i)
private theorem pow_eq_ones [DecidableEq ι] (n : T.Sub Unit) :
    n.pow ι = SubmoduleModel.Sub.columnImageSpan (1 : Matrix ι ι ℤ) fun _ => n := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · rw [SubmoduleModel.Sub.pow_eq_finset_inf_comap]
    refine SubmoduleModel.Sub.inf_comap_le_of_sum_eq_one (fun j => selectionMatrix ℤ fun _ : Unit => j)
      (fun j => Matrix.of fun i _ => (1 : Matrix ι ι ℤ) i j) ?_ fun j =>
        Finset.le_sup (f := fun j => SubmoduleModel.Sub.mapVector (fun i => (1 : Matrix ι ι ℤ) i j) n) (Finset.mem_univ j)
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, selectionMatrix, Matrix.one_apply]
  · have := SubmoduleModel.Sub.map_pow_le (Matrix.of fun i (_ : Unit) => (1 : Matrix ι ι ℤ) i j) n
    rwa [SubmoduleModel.Sub.pow_unit] at this
theorem pow_mem_scaled_span {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  classical exact pow_eq_ones (ι := ι) n ▸ matrixSpan_mem_closed 1 fun _ => h
theorem pow_mem_lattice {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := T.toMeasuredLattice.pow_mem_scaled_span h
theorem shift_pow (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.scale2 t (n.pow ι) = (T.scale2 t n).pow ι := by
  classical
  rw [pow_eq_ones, shift_matrixSpan t 1 fun _ => h, pow_eq_ones]
theorem shift_mem_lattice (t : ℝ) (hS : S ∈ T.L ι) : T.scale2 t S ∈ T.L ι := ClosedSubmoduleTheory.shift_mem_lattice t hS
private theorem rel_eq_iSup_rel_joinShiftedUnit (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℝ, T.rel (T.joinShiftedUnit φ S) (T.joinShiftedUnit φ S') := by
  rw [ClosedSubmoduleTheory.rel_eq_iSup_join_shifted_unit hS hS']
  exact (ClosedSubmoduleTheory.rel_joinShiftedUnit_mono S S').iSup_comp_tendsto_atTop tendsto_natCast_atTop_atTop
theorem rel_tensor_self (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.scale2 t S) (T.scale2 t S') = T.rel S S' := by
  rw [rel_eq_iSup_rel_joinShiftedUnit (T.tensorPow_mem t S hS) (T.tensorPow_mem t S' hS'), rel_eq_iSup_rel_joinShiftedUnit hS hS']
  simp_rw [ClosedSubmoduleTheory.joinShiftedUnit_tensorPow t _ hS, ClosedSubmoduleTheory.joinShiftedUnit_tensorPow t _ hS',
    ClosedSubmoduleTheory.rel_shift_shift3 t (ClosedSubmoduleTheory.lowSup_mem _ hS) (ClosedSubmoduleTheory.lowSup_mem _ hS')]
  exact (Equiv.subRight t).iSup_comp (g := fun φ => T.rel (T.joinShiftedUnit φ S) (T.joinShiftedUnit φ S'))
theorem volume_shift (t : ℝ) (hS : S ∈ T.L ι) :
    T.toMeasuredLattice.volume3 (T.scale2 t S) = T.toMeasuredLattice.volume3 S - t * Fintype.card ι := by
  rw [ClosedSubmoduleTheory.shift_eq_neg_lattice_shift t hS, MeasuredLattice.volume_shift2]
  ring
theorem mem_lattice_iff_rel_ne_top (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, ClosedSubmoduleTheory.mem_lattice_of_rel_unit_ne_top hS⟩
theorem rel_lowOne_ne_top (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := ClosedSubmoduleTheory.rel_lowOne_ne_top hS
theorem stepIndex_eq_volume_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.stepIndex S S' = T.toMeasuredLattice.volume3 S - T.toMeasuredLattice.volume3 S' :=
  (MeasuredLattice.volume_sub_volume ⟨S, hS⟩ ⟨S', hS'⟩).symm
theorem tendsto_volume_joinShiftedUnit (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toMeasuredLattice.volume3 (T.joinShiftedUnit φ S)) atTop (𝓝 (T.toMeasuredLattice.volume3 S)) := by
  have e : ∀ φ : ℝ, T.toMeasuredLattice.volume3 (T.joinShiftedUnit φ S) = T.toMeasuredLattice.volume3 S + (T.rel (T.joinShiftedUnit φ S) S).toReal := fun φ => by
    have := stepIndex_eq_volume_sub (ClosedSubmoduleTheory.lowSup_mem φ (T.closure3 ι hS)) hS
    rw [stepIndex, T.rel_eq_zero_of_le (ClosedSubmoduleTheory.height_le_append_identity φ S), ENNReal.toReal_zero, sub_zero] at this
    linarith
  have lim : Tendsto (fun φ : ℝ => T.rel (T.joinShiftedUnit φ S) S) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun φ => ?_
    have := T.rel_sup_le (T.scale2 φ (T.o.pow ι)) S S
    rw [sup_idem, sup_comm] at this
    exact this.trans le_add_self
  simpa [e] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_add (T.toMeasuredLattice.volume3 S)
theorem tendsto_rel_joinShiftedUnit (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.joinShiftedUnit φ S) (T.joinShiftedUnit φ S')) atTop (𝓝 (T.rel S S')) := by
  rw [rel_eq_iSup_rel_joinShiftedUnit hS hS']
  exact tendsto_atTop_iSup (ClosedSubmoduleTheory.rel_joinShiftedUnit_mono S S')
private theorem stepIndex_eq_rel_sub_of_le {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞)
    (hRelFinite : T.rel S' D ≠ ∞) : T.stepIndex S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') (inf_le_left : S ⊓ S' ≤ S)
  have e' := T.rel_add (le_inf h' h) (inf_le_left : S' ⊓ S ≤ S')
  rw [T.rel_refl] at e
  rw [T.rel_refl, inf_comm S' S] at e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at hRelFinite
  rw [stepIndex, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add hRelFinite.1 hRelFinite.2]
  ring
theorem stepIndex_add (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.stepIndex S U = T.stepIndex S S' + T.stepIndex S' U := by
  have hRelFiniteTrans : ∀ {X Y Z : T.Sub ι}, T.rel X Y ≠ ∞ → T.rel Y Z ≠ ∞ → T.rel X Z ≠ ∞ := fun h h' =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle _ _ _)
  have f' : T.rel S' (S' ⊓ (S ⊓ U)) ≠ ∞ := by
    rw [T.rel_refl]
    exact hRelFiniteTrans h₂ (by rw [T.rel_refl]; exact hRelFiniteTrans h₁ h₃)
  have hInfLeS : S' ⊓ (S ⊓ U) ≤ S := inf_le_right.trans inf_le_left
  have hInfLeU : S' ⊓ (S ⊓ U) ≤ U := inf_le_right.trans inf_le_right
  rw [stepIndex_eq_rel_sub_of_le hInfLeS hInfLeU (hRelFiniteTrans h₁ f') (hRelFiniteTrans h₄ f'), stepIndex_eq_rel_sub_of_le hInfLeS inf_le_left (hRelFiniteTrans h₁ f') f',
    stepIndex_eq_rel_sub_of_le inf_le_left hInfLeU f' (hRelFiniteTrans h₄ f')]
  ring
theorem closedInf_antitone_tendsto {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.isClosedGLB (Set.range A) (T.closedInf (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.joinShiftedUnit φ (T.closedInf (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := ClosedSubmoduleTheory.exists_closedGLB_of_antitone hA anti
  exact ClosedSubmoduleTheory.closedInf_eq_of_isClosedGLB h ▸ ⟨h, lim⟩
theorem closedSup_monotone_tendsto {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.isClosedLUB (Set.range A) (T.closedSup (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.closedSup (Set.range A)) (T.joinShiftedUnit φ (A t))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := ClosedSubmoduleTheory.exists_closedLUB_of_monotone hA mono hU le
  exact ClosedSubmoduleTheory.closedSup_eq_of_isClosedLUB h ▸ ⟨h, lim⟩
end Closed2

end AuxiliaryTheory
