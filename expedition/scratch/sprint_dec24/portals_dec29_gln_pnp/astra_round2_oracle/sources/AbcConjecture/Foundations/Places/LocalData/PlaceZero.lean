module

public import AbcConjecture.Foundations.Places.Folner.Defs
public import AbcConjecture.Foundations.Places.VariableFiltrationPartyModel
import AbcConjecture.Foundations.Preliminaries.Probability.NormalCorner

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

namespace Full
variable (Z : Full)

theorem chain : ChainNormal LeveledPartitionParty.Plus Z.F := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  obtain ⟨p', q', r', h⟩ := Z.normal x x' hx hx'
  obtain ⟨left, prod, right⟩ := Fil.cov_of_normalCorner (L := Z.M.Sub Unit) h
  have norm : ∀ {y : LeveledPartitionParty Name}, y.IsOn I → nrm (Z.F y) ^ 2 = LeveledPartitionParty.entropyInner I y y := fun hy => by
    rw [(Z.rep.mean_eq isLeveledPartitionPartyClass_plus Z.model ⟨I, hy⟩).2, hy.norm_sq]
  rw [ip, Z.rep.dist_chain isLeveledPartitionPartyClass_plus Z.model hx hx' hc, LeveledPartitionParty.entropyDist_sq hc.1 hc.2.1, norm hc.1,
    norm hc.2.1] at prod
  rw [h]
  exact normalCorner_congr (by rw [← left, norm hc.1, hp]) (by linarith) (by rw [← right, norm hc.2.1, hr]) a b
theorem power {m : ℕ} (c : Copies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℚ)
    (x : κ → Fin m → LeveledPartitionParty Name) (a : κ → ℝ) (h : ∀ i j, (x i j).IsOn (c.I j)) :
    FiniteLengthSystem.lg (M := Z.M) (⨆ i, PP.Sub.col (fun r => v r i) ((Z.F (c.pow (x i))).step (a i))) =
      FiniteLengthSystem.lg (M := Z.M) (⨆ i, PP.Sub.col (fun r => v r i)
        ((Z.F (LeveledPartitionParty.addList (List.ofFn (x i)))).step (a i))) := by
  let X : Option κ → Fin m → LeveledPartitionParty Name := fun o => o.elim (fun _ => .zero) x
  have on : ∀ o j, (X o j).IsOn (c.I j) := fun o j => by
    cases o
    exacts [LeveledPartitionParty.isOn_zero, h _ j]
  rw [← FiniteLengthSystem.span_eq_iSup, ← FiniteLengthSystem.span_eq_iSup]
  refine Z.rep.length_span_congr isLeveledPartitionPartyClass_plus Z.model (fun o => LeveledPartitionParty.addList (List.ofFn (X o)))
    (fun o => c.pow (X o)) (fun o => (c.plus_pow (on o)).2) (fun o => (c.plus_pow (on o)).1)
    ⟨none, c.pow_zero.2, c.pow_zero.1⟩ (fun o => ?_)
    (fun w s β hw => Z.powJ c w (fun i => X (s i)) β hw fun i => on (s i)) v some a
  rw [← (c.plus_pow (on o)).2.norm_eq_zero, ← (c.plus_pow (on o)).1.norm_eq_zero, c.norm_pow (on o)]

def partitionPartyModelAtZero : LeveledPartitionPartyModel ℚ where
  M := Z.M
  mass := Z.rep.mass
  F := Z.F
  act := (Z.rep.exists_act isLeveledPartitionPartyClass_plus Z.model Z.gen).choose
  act_length := (Z.rep.exists_act isLeveledPartitionPartyClass_plus Z.model Z.gen).choose_spec.1
  act_F g x a h := (Z.rep.exists_act isLeveledPartitionPartyClass_plus Z.model Z.gen).choose_spec.2 g x a h
  chain := Z.chain
  normal := Z.normal
  scale _ _ hξ hx := Z.rep.F_scale isLeveledPartitionPartyClass_plus Z.model hx hξ
  add := Z.add
  lift := Z.lift
  lift_dist := Z.lift_dist
  power := Z.power

end Full

end AbcFoundations
