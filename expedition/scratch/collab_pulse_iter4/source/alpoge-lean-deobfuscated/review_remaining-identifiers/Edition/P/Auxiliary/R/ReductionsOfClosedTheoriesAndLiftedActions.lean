/- Reading edition
Defines reductions of a closed theory to a field-valued dimension theory, constructs them
from lifts over ℚ or 𝔽ₚ, and transports group actions through such reductions when
integers surject onto the field.
-/

module

public import P.Auxiliary.G.GroupActionsOnClosedTheories
import P.Auxiliary.L.LowerLiftsOfClosedDimensionTheories

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace LowerBlock
set_option warn.classDefReducibility false
universe u

namespace Closed2

structure ReductionData6 (T : Closed2) (K : Type) [Field K] where
  M : FiniteRankModel.{0} K
  mass : M.mass2 = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  dimEq : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → FiniteRankModel.size2 (M := M) (ρ S) = T.growthRate S
  map_joinShifted_one : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.joinShiftedUnit 1 S) = ρ S
  supCompat : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  matrixCompat : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (intMatrixCast K t)
  map_comap3 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.joinShiftedUnit 1 S ⊓ (T.joinShiftedUnit 1 B).comap2 t) = ρ S ⊓ (ρ B).comap2 (intMatrixCast K t)
  prodCompat : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ,
    B ≤ T.o.pow κ →
    ρ (S.blockSum B) = ((ρ S).blockSum (ρ B) : M.Sub (ι ⊕ κ))

section Reduction13
variable {T : Closed2} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def liftOrderHom (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.joinShiftedUnit 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem above_reduction_eq_join_low (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (liftOrderHom l S) = T.joinShiftedUnit 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.joinShiftedUnit 1 S)).2 ⟨lowSup_mem hS, le_sup_right, lowSup_le_pow ho⟩
  have e : sSup {Y | l.above Y ≤ T.joinShiftedUnit 1 S} = X :=
    le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 ((show l.above Y ≤ _ from hY).trans hX.ge))
      (le_sSup hX.le)
  exact (congrArg l.above e).trans hX
private def reductionOfLift (l : Lift T K) : T.ReductionData6 K where
  M := l.M
  mass := l.mass2
  ρ := liftOrderHom l
  surj B := ⟨l.above B, l.mem_hom_iff_intertwines B, l.above_le_pow B,
    l.above.injective ((above_reduction_eq_join_low l (l.mem_hom_iff_intertwines B) (l.above_le_pow B)).trans (lowSup_eq_of_le (l.low_le B)))⟩
  dimEq S hS ho := by rw [l.size2, above_reduction_eq_join_low l hS ho, growthRate, joinShiftedUnit, T.rel_sup_left, growthRate]
  map_joinShifted_one S hS ho := l.above.injective <| by
    rw [above_reduction_eq_join_low l (lowSup_mem hS) (lowSup_le_pow ho), above_reduction_eq_join_low l hS ho]
    exact lowSup_eq_of_le le_sup_right
  supCompat {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [above_reduction_eq_join_low l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.above_sup, above_reduction_eq_join_low l hS ho,
      above_reduction_eq_join_low l hS' ho']
    exact sup_sup_distrib_right _ _ _
  matrixCompat t S hS ho := l.above.injective <| by
    rw [above_reduction_eq_join_low l (T.mapMem t S hS) (map_le_pow_of_le t ho), l.map, above_reduction_eq_join_low l hS ho, joinShiftedUnit, joinShiftedUnit,
      SubmoduleModel.Sub.map_sup2,
      sup_assoc, sup_eq_right.2 (map_low_le t)]
  map_comap3 t S hS ho B hB ho' := l.above.injective <| by
    rw [above_reduction_eq_join_low l (T.inf_comap t _ (lowSup_mem hS) _ (lowSup_mem hB)) (inf_le_of_left_le (lowSup_le_pow ho)),
      l.above_inf, l.comap, above_reduction_eq_join_low l hS ho, above_reduction_eq_join_low l hB ho', ← inf_assoc,
      inf_eq_left.2 (inf_le_of_left_le (lowSup_le_pow ho))]
    exact lowSup_eq_of_le (le_inf le_sup_right (SubmoduleModel.Sub.map_le_iff_le_comap2.1 ((map_low_le t).trans le_sup_right)))
  prodCompat S hS ho B hB ho' := l.above.injective <| by
    rw [above_reduction_eq_join_low l (T.sumMem S hS B hB) (sum_le_pow ho ho'), l.above_sum, above_reduction_eq_join_low l hS ho,
      above_reduction_eq_join_low l hB ho', joinShiftedUnit, joinShiftedUnit, joinShiftedUnit, SubmoduleModel.Sub.prod_sup, ← low_sum]
end Reduction13

theorem nonempty_rational_reduction (T : Closed2) (h : T.isTrivialScaling) : Nonempty (T.ReductionData6 ℚ) :=
  (nonempty_lift_rat h).map reductionOfLift
theorem nonempty_prime_field_reduction (T : Closed2) (P : ℕ) [Fact P.Prime] (h : T.isPadicScaling P) :
    Nonempty (T.ReductionData6 (ZMod P)) :=
  (nonempty_lift_zmod P h).map reductionOfLift
namespace ReductionData6
variable {T : Closed2} {K : Type} [Field K] (r : T.ReductionData6 K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem reduce_origin_pow_eq_top : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, hS, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_le_iff.1 (e.ge.trans (r.ρ.monotone hS))
theorem rel_reduce_eq_rel_join_low {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.joinShiftedUnit 1 S') := by
  have e : T.rel (S ⊔ T.joinShiftedUnit 1 S') (low T ι) =
      T.rel S (T.joinShiftedUnit 1 S') + T.rel (T.joinShiftedUnit 1 S') (low T ι) := by
    rw [T.rel_add (B := T.joinShiftedUnit 1 S') le_sup_right le_sup_right, T.rel_sup_left]
  have fin := rel_low_ne_top (sup_le ho (lowSup_le_pow ho'))
  rw [e, ENNReal.add_ne_top] at fin
  have l1 := r.dimEq _ ((T.C ι).sup_mem hS hS') (sup_le ho ho')
  rw [r.supCompat S hS ho S' hS' ho'] at l1
  rw [joinShiftedUnit] at e fin ⊢
  rw [← ENNReal.toReal_eq_toReal_iff' (FiniteRankModel.rel_ne_top _ _) fin.1, FiniteRankModel.rel_toReal,
    ValuedLattice.rel_eq_val_sup_sub,
    FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim, l1, r.dimEq S' hS' ho', growthRate, growthRate, ← T.rel_sup_left S',
    ← T.rel_sup_left (S ⊔ S'),
    sup_assoc, e, ENNReal.toReal_add fin.1 fin.2, add_sub_cancel_right]
private theorem reduce_bot : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  have h := r.dimEq _ (T.bot_mem' ι) bot_le
  rw [saturated_bot_growth_rate.2, FiniteRankModel.size2, ENNReal.toReal_eq_zero_iff] at h
  exact le_bot_iff.1 (r.M.strict (h.resolve_right (FiniteRankModel.rel_ne_top _ _)))
private theorem reduce_finset_sup (s : Finset κ) (f : κ → T.Sub ι)
    (h : ∀ i, f i ∈ T.C ι ∧ f i ≤ T.o.pow ι) :
    r.ρ (s.sup f) = s.sup (r.ρ ∘ f) ∧ s.sup f ∈ T.C ι ∧ s.sup f ≤ T.o.pow ι := by
  classical
  refine Finset.induction_on s ?_ fun i s _ ih => ?_
  · rw [Finset.sup_empty, Finset.sup_empty]
    exact ⟨r.reduce_bot, T.bot_mem' ι, bot_le⟩
  rw [Finset.sup_insert, Finset.sup_insert, r.supCompat _ (h i).1 (h i).2 _ ih.2.1 ih.2.2, ih.1]
  exact ⟨rfl, (T.C ι).sup_mem (h i).1 ih.2.1, sup_le (h i).2 ih.2.2⟩
theorem reduce_matrix_span (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit}
    (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (SubmoduleModel.Sub.columnImageSpan v V) = SubmoduleModel.Sub.columnImageSpan (intMatrixCast K v) fun i => r.ρ (V i) := by
  exact (r.reduce_finset_sup _ _ fun i => ⟨T.mapMem _ _ (h i).1, map_le_pow_of_le _ (h i).2⟩).1.trans
    (Finset.sup_congr rfl fun i _ => r.matrixCompat _ _ (h i).1 (h i).2)
section GroupAction2
variable {Γ : Type} [Group Γ] (a : T.GroupAction2 Γ) (g : Γ) {S S' : T.Sub ι}

private theorem action_le_origin_pow (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  a.o g ι ▸ (a.app_le_app_iff g hS base_pow_mem_closed).2 ho
private theorem action_join_low (hS : S ∈ T.C ι) : a.app g (T.joinShiftedUnit 1 S) = T.joinShiftedUnit 1 (a.app g S) := by
  rw [joinShiftedUnit, joinShiftedUnit, a.sup g S hS _ (T.tensorPow_mem 1 _ base_pow_mem_closed), a.app_tensorPow_base]
private theorem reduce_action_le_of_reduce_le (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  refine r.M.strict ((r.rel_reduce_eq_rel_join_low (a.mem g S hS) (action_le_origin_pow a g hS ho) (a.mem g S' hS')
    (action_le_origin_pow a g hS' ho')).trans
      (T.rel_eq_zero_of_le (((a.app_le_app_iff g hS (lowSup_mem hS')).2 ?_).trans_eq (action_join_low a g hS'))))
  exact T.strict ((r.rel_reduce_eq_rel_join_low hS ho hS' ho').symm.trans (r.M.rel_eq_zero_of_le h))
private def inducedAction (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem induced_action_reduce (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    r.inducedAction a g (r.ρ S) = r.ρ (a.app g S) := by
  obtain ⟨h0, hChosenOrd, e⟩ := (r.surj (r.ρ S)).choose_spec
  exact le_antisymm (r.reduce_action_le_of_reduce_le a g h0 hChosenOrd hS ho e.le) (r.reduce_action_le_of_reduce_le a g hS ho h0 hChosenOrd e.ge)
private theorem induced_action_top : r.inducedAction a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.reduce_origin_pow_eq_top, r.induced_action_reduce a g base_pow_mem_closed le_rfl, a.o]
private theorem induced_action_bot : r.inducedAction a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.reduce_bot, r.induced_action_reduce a g (T.bot_mem' ι) bot_le, a.map_const_bot]
private theorem induced_action_sup (X Y : r.M.Sub ι) : r.inducedAction a g (X ⊔ Y) = r.inducedAction a g X ⊔ r.inducedAction a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.supCompat S hS ho S' hS' ho', r.induced_action_reduce a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.induced_action_reduce a g hS ho, r.induced_action_reduce a g hS' ho', a.sup g S hS S' hS',
    r.supCompat _ (a.mem g S hS) (action_le_origin_pow a g hS ho) _ (a.mem g S' hS') (action_le_origin_pow a g hS' ho')]
private theorem induced_action_map_int_matrix (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.inducedAction a g (X.map (intMatrixCast K t)) = (r.inducedAction a g X).map (intMatrixCast K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.matrixCompat t S hS ho, r.induced_action_reduce a g (T.mapMem t S hS) (map_le_pow_of_le t ho), r.induced_action_reduce a g hS ho,
    a.map g t S hS, r.matrixCompat t _ (a.mem g S hS) (action_le_origin_pow a g hS ho)]
private theorem induced_action_inf_comap (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.inducedAction a g (X ⊓ Y.comap2 (intMatrixCast K t)) = r.inducedAction a g X ⊓ (r.inducedAction a g Y).comap2 (intMatrixCast K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.map_comap3 t S hS ho B hB ho',
    r.induced_action_reduce a g (T.inf_comap t _ (lowSup_mem hS) _ (lowSup_mem hB)) (inf_le_of_left_le (lowSup_le_pow ho)),
    r.induced_action_reduce a g hS ho, r.induced_action_reduce a g hB ho', a.inf_comap g t _ (lowSup_mem hS) _ (lowSup_mem hB),
    action_join_low a g hS, action_join_low a g hB,
    r.map_comap3 t _ (a.mem g S hS) (action_le_origin_pow a g hS ho) _ (a.mem g B hB) (action_le_origin_pow a g hB ho')]
private theorem induced_action_inf (X Y : r.M.Sub ι) : r.inducedAction a g (X ⊓ Y) = r.inducedAction a g X ⊓ r.inducedAction a g Y := by
  classical
  have e : intMatrixCast K (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have h := r.induced_action_inf_comap a g 1 X Y
  rwa [e, SubmoduleModel.Sub.comap_one, SubmoduleModel.Sub.comap_one] at h
private theorem induced_action_comap_int_matrix (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.inducedAction a g (Y.comap2 (intMatrixCast K t)) = (r.inducedAction a g Y).comap2 (intMatrixCast K t) := by
  simpa only [top_inf_eq, r.induced_action_top] using r.induced_action_inf_comap a g t ⊤ Y
end GroupAction2

theorem exists_lifted_group_action (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ]
    (a : T.GroupAction2 Γ) :
    ∃ b : SubmoduleModel.GroupAction2 Γ r.M.toSubmoduleModel,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), FiniteRankModel.size2 (M := r.M) ((b.hom g).app ι B) = FiniteRankModel.size2 B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
        (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {ι κ} (t : Matrix κ ι K), ∃ t' : Matrix κ ι ℤ, intMatrixCast K t' = t := fun t =>
    ⟨fun i j => (hK (t i j)).choose, Matrix.ext fun i j => (hK (t i j)).choose_spec⟩
  let hom : Γ → r.M.toSubmoduleModel.Hom r.M.toSubmoduleModel := fun g =>
    { app := fun ι _ =>
        { toFun := r.inducedAction a g
          map_sup' := r.induced_action_sup a g
          map_inf' := r.induced_action_inf a g
          map_top' := r.induced_action_top a g
          map_bot' := r.induced_action_bot a g }
      mapComm := fun t X => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.induced_action_map_int_matrix a g t' X
      comapComm := fun t Y => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.induced_action_comap_int_matrix a g t' Y }
  refine ⟨⟨hom, fun ι _ B => ?_, fun g h ι _ B => ?_⟩, fun g ι _ B => ?_,
    fun g ι _ S hS ho => r.induced_action_reduce a g hS ho⟩
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    exact (r.induced_action_reduce a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show r.inducedAction a (g * h) (r.ρ S) = r.inducedAction a g (r.inducedAction a h (r.ρ S))
    rw [r.induced_action_reduce a _ hS ho, r.induced_action_reduce a h hS ho, r.induced_action_reduce a g (a.mem h S hS) (action_le_origin_pow a h hS ho),
      a.mul g h S hS]
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show FiniteRankModel.size2 (r.inducedAction a g (r.ρ S)) = _
    rw [r.induced_action_reduce a g hS ho, r.dimEq _ (a.mem g S hS) (action_le_origin_pow a g hS ho), r.dimEq S hS ho, growthRate, growthRate,
      ← a.rel g S hS _ (T.tensorPow_mem 1 _ base_pow_mem_closed), a.app_tensorPow_base]
end ReductionData6
end Closed2

end AuxiliaryTheory
