module

public import AbcConjecture.Foundations.Places.Bars
public import AbcConjecture.Foundations.Places.ModelTags.SpansAndVolumes
import AbcConjecture.Foundations.Preliminaries.Filtrations.MeanIntegral

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AbcFoundations

theorem Fil.mean_sup_add_mean_inf {L : Type*} [RkLat L] (y y' : Fil L) :
    (y ⊔ y').mean + (y ⊓ y').mean = y.mean + y'.mean := by
  simp only [Fil.mean_eq_integral_val]
  rw [← integral_add (Fil.integrable_val_step_sub _) (Fil.integrable_val_step_sub _),
    ← integral_add (Fil.integrable_val_step_sub _) (Fil.integrable_val_step_sub _)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Fil.sup_step, Fil.inf_step]
  linarith [ValLat.modular (y.step a) (y'.step a)]

theorem Fil.sup_inf_zero {L : Type*} [RkLat L] (y y' : Fil L) : (y ⊔ y') ⊓ 0 = y ⊓ 0 ⊔ y' ⊓ 0 := by
  ext a
  simp only [Fil.sup_step, Fil.inf_step, Fil.zero_step]
  split_ifs <;> simp

namespace Closed
variable {T : Closed} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

private theorem IsCSup.unique {s : Set (T.Sub ι)} (h : T.IsCSup s S) (h' : T.IsCSup s S') : S = S' :=
  le_antisymm (h.2.2 S' h'.1 h'.2.1) (h'.2.2 S h.1 h.2.1)

private theorem vol_modular (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.toNormSys.vol (S ⊔ S') + T.toNormSys.vol (S ⊓ S') = T.toNormSys.vol S + T.toNormSys.vol S' :=
  NormSys.vol_modular ⟨S, hS⟩ ⟨S', hS'⟩
end Closed

namespace Bars
variable {M : FiniteLengthSystem.{0} ℚ} {T : Closed} (b : Bars M T)

def IsJoin (y : M.F) (n : T.Sub Unit) : Prop := T.IsCSup (Set.range fun β => T.pw (-β) (b.bar (y.step β))) n

variable {b} {y y' : M.F} {n n' : T.Sub Unit}

private theorem bar_mem (S : M.Sub Unit) : b.bar S ∈ T.C Unit := (b.pure S).1.1

theorem IsJoin.le (h : b.IsJoin y n) (β : ℝ) : T.pw (-β) (b.bar (y.step β)) ≤ n := h.2.1 _ ⟨β, rfl⟩

theorem IsJoin.bar_le (h : b.IsJoin y n) : b.bar (y.step 0) ≤ n := by
  simpa only [neg_zero, Closed.uniformizerPow_zero (bar_mem _)] using h.le 0

theorem IsJoin.mono (h : b.IsJoin y n) (h' : b.IsJoin y' n') (le : y ≤ y') : n ≤ n' :=
  h.2.2 _ h'.1 <| Set.forall_mem_range.2 fun β =>
    ((Closed.uniformizerPow_le_uniformizerPow_iff _ (bar_mem _) (bar_mem _)).2 (b.bar.mono (le β))).trans (h'.le β)

theorem IsJoin.addConst (h : b.IsJoin y n) (c : ℝ) : b.IsJoin (y.addConst c) (T.pw (-c) n) := by
  have term : ∀ β, T.pw (-(β + c)) (b.bar ((y.addConst c).step (β + c))) =
      T.pw (-c) (T.pw (-β) (b.bar (y.step β))) := fun β => by
    rw [Fil.addConst_step, add_sub_cancel_right, ← Closed.uniformizerPow_add _ _ (bar_mem _), neg_add, add_comm]
  refine ⟨T.power_mem_aux _ _ h.1, ?_, fun B hB up => ?_⟩
  · refine Set.forall_mem_range.2 ((add_right_surjective c).forall.2 fun β => ?_)
    rw [term]
    exact (Closed.uniformizerPow_le_uniformizerPow_iff _ (T.power_mem_aux _ _ (bar_mem _)) h.1).2 (h.le β)
  · have back : B = T.pw (-c) (T.pw c B) := by rw [← Closed.uniformizerPow_add _ _ hB, neg_add_cancel, Closed.uniformizerPow_zero hB]
    have hcB := T.power_mem_aux c B hB
    rw [back, Closed.uniformizerPow_le_uniformizerPow_iff _ h.1 hcB]
    refine h.2.2 _ hcB (Set.forall_mem_range.2 fun β => ?_)
    rw [← Closed.uniformizerPow_le_uniformizerPow_iff (-c) (T.power_mem_aux _ _ (bar_mem _)) hcB, ← back, ← term]
    exact up _ ⟨β + c, rfl⟩

variable (hm : M.mass = 1)
include hm

theorem isJoin_zero : b.IsJoin 0 T.o := by
  have ho : T.o ∈ T.C Unit := PP.Sub.pow_unit T.o ▸ Closed.o_mem_C
  have top : b.bar (⊤ : M.Sub Unit) = T.o := (b.bar_top hm).trans (PP.Sub.pow_unit _)
  refine ⟨ho, Set.forall_mem_range.2 fun β => ?_, fun B _ up => ?_⟩
  · rw [Fil.zero_step]
    split_ifs with hβ
    · rw [top]
      exact T.powUniformizerLe _ (neg_nonneg.2 hβ) _ ho
    · rw [b.bar_bot, Closed.uniformizerPow_bot]
      exact bot_le
  · simpa only [Fil.zero_step, le_refl, ite_true, top, neg_zero, Closed.uniformizerPow_zero ho] using up _ ⟨0, rfl⟩

variable (b) in
theorem exists_isJoin (y : M.F) : ∃ n ∈ T.L Unit, b.IsJoin y n ∧ T.toNormSys.vol n = y.mean := by
  have mass : mass (M.Sub Unit) = 1 := hm
  have e : (fun β => T.rk (b.bar (y.step β)) - if β < 0 then (Fintype.card Unit : ℝ) else 0) =
      fun β => val (y.step β) - if β < 0 then AbcFoundations.mass (M.Sub Unit) else 0 := by
    simp only [(b.pure _).2, Fintype.card_unit, Nat.cast_one, mass, FiniteLengthSystem.val_eq_length]
  rw [Fil.mean_eq_integral_val, ← e]
  exact Closed.exists_chainJoin (fun β => (b.pure _).1) (fun _ _ le => b.bar.mono (y.anti le))
    (e ▸ Fil.integrable_val_step_sub y)

theorem IsJoin.mem (h : b.IsJoin y n) : n ∈ T.L Unit :=
  let ⟨_, mem, h', _⟩ := b.exists_isJoin hm y
  Closed.IsCSup.unique h' h ▸ mem

theorem IsJoin.vol (h : b.IsJoin y n) : T.toNormSys.vol n = y.mean :=
  let ⟨_, _, h', vol⟩ := b.exists_isJoin hm y
  Closed.IsCSup.unique h' h ▸ vol

theorem IsJoin.sup_o (h : b.IsJoin y n) : b.IsJoin (y ⊔ 0) (n ⊔ T.o) := by
  have zero := isJoin_zero (b := b) hm
  obtain ⟨N, -, hN, -⟩ := b.exists_isJoin hm (y ⊔ 0)
  suffices e : N = n ⊔ T.o from e ▸ hN
  refine le_antisymm (hN.2.2 _ ((T.C _).sup_mem h.1 zero.1) (Set.forall_mem_range.2 fun β => ?_))
    (sup_le (h.mono hN le_sup_left) (zero.mono hN le_sup_right))
  have term := zero.le β
  rw [Fil.zero_step] at term
  rw [Fil.sup_step, Fil.zero_step]
  split_ifs at term ⊢
  · exact le_sup_of_le_right (by rwa [sup_top_eq])
  · exact le_sup_of_le_left (by simpa only [sup_bot_eq] using h.le β)

theorem IsJoin.vol_inf_o (h : b.IsJoin y n) : T.toNormSys.vol (n ⊓ T.o) = (y ⊓ 0).mean := by
  have zero := isJoin_zero (b := b) hm
  have e := Closed.vol_modular (h.mem hm) (zero.mem hm)
  rw [(h.sup_o hm).vol hm, h.vol hm, zero.vol hm] at e
  linarith [Fil.mean_sup_add_mean_inf y 0]

theorem IsJoin.inf (h : b.IsJoin y n) (h' : b.IsJoin y' n') (e : (y ⊔ y').mean ≤ T.toNormSys.vol (n ⊔ n')) :
    b.IsJoin (y ⊓ y') (n ⊓ n') := by
  obtain ⟨m, mem, hm', vol⟩ := b.exists_isJoin hm (y ⊓ y')
  refine Closed.eq_of_vol_le mem ((T.L _).inf_mem (h.mem hm) (h'.mem hm))
    (le_inf (hm'.mono h inf_le_left) (hm'.mono h' inf_le_right)) ?_ ▸ hm'
  have modular := Closed.vol_modular (h.mem hm) (h'.mem hm)
  rw [h.vol hm, h'.vol hm] at modular
  linarith [Fil.mean_sup_add_mean_inf y y']

theorem IsJoin.bar_sup_le (h : b.IsJoin y n) (h' : b.IsJoin y' n')
    (e : (y ⊔ y').mean ≤ T.toNormSys.vol (n ⊔ n')) : b.bar (y.step 0 ⊔ y'.step 0) ≤ n ⊓ T.o ⊔ n' ⊓ T.o := by
  have ho := (isJoin_zero (b := b) hm).mem hm
  have hn := (T.L _).inf_mem (h.mem hm) ho
  have hn' := (T.L _).inf_mem (h'.mem hm) ho
  obtain ⟨N, mem, hN, -⟩ := b.exists_isJoin hm (y ⊔ y')
  have eq : n ⊓ T.o ⊔ n' ⊓ T.o = N ⊓ T.o := by
    refine Closed.eq_of_vol_le ((T.L _).sup_mem hn hn') ((T.L _).inf_mem mem ho)
      (sup_le (inf_le_inf_right _ (h.mono hN le_sup_left)) (inf_le_inf_right _ (h'.mono hN le_sup_right))) ?_
    have modular := Closed.vol_modular hn hn'
    have modular' := Fil.mean_sup_add_mean_inf (y ⊓ 0) (y' ⊓ 0)
    rw [← inf_inf_distrib_right, h.vol_inf_o hm, h'.vol_inf_o hm, (h.inf hm h' e).vol_inf_o hm] at modular
    rw [← inf_inf_distrib_right, ← Fil.sup_inf_zero] at modular'
    rw [hN.vol_inf_o hm]
    linarith
  rw [eq]
  exact le_inf hN.bar_le ((b.pure _).1.2.1.trans (PP.Sub.pow_unit _).le)
end Bars

end AbcFoundations
