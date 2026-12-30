import AbcConjecture.NumberFields.Effective.Exact.StatementCurveLemma
import AbcConjecture.Foundations.Places.ClosedAction
import AbcConjecture.Foundations.Places.PureIndexFunction

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone

section ClosedAction
variable {T : Closed} {Γ : Type} [Group Γ] (a : T.Act Γ) (g : Γ)

theorem bSub_act {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.bSub (a.app g S) (a.app g n) = T.bSub S n := by
  unfold Closed.bSub
  congr 1
  funext φ
  simp only [PP.Sub.pow_unit]
  have hp : T.pw (-φ) S ∈ T.C Unit := T.power_mem_aux _ _ hS
  have hi : n ⊓ T.pw (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.pw g (-φ) S hS, ← a.inf g hn hp]
  unfold Closed.idx
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]

theorem finsetSup_act {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.bot g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩

end ClosedAction

theorem bar_mem_C (A : Arith) (q : Nat.Primes) (S : A.M.Sub Unit) : A.bar q S ∈ (A.pl q).T.C Unit :=
  (A.bar_pure q S).1.1

theorem localBusemann_renaming_smul (A : Arith) (q : Nat.Primes) (g : GG Name) (n : A.X q) (S : A.M.Sub Unit) :
    A.bAt q (mvS A g S) (g • n) = A.bAt q S n := by
  unfold Arith.bAt mvS
  rw [← A.actT_bar q g Unit S]
  exact bSub_act (A.actT q) g (bar_mem_C A q S) ((A.pl q).T.L_le Unit n.pt.2)

theorem col_mv (A : Arith) (q : Nat.Primes) (g : GG Name) (y z : A.M.F) :
    A.col q (A.toLeveledPartitionPartyModel.mv g y) (A.toLeveledPartitionPartyModel.mv g z) = A.col q y z := by
  unfold Arith.col
  congr 1
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toLeveledPartitionPartyModel.mv_box]
  simp only [LeveledPartitionPartyModel.mv_step, ← map_inf, ← A.actT_bar q g Unit]
  have h := finsetSup_act (A.actT q) g s (fun a => A.bar q (y.step a ⊓ z.step (c - a))) fun a => bar_mem_C A q _
  rw [h.1, (A.actT q).rel g _ (bar_mem_C A q _) _ h.2]

theorem twist_smul_invariant : T1 := by
  intro A d q g n
  refine ⟨fun S => localBusemann_renaming_smul A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z => col_mv A q g y z⟩
  · unfold Phi
    rw [localBusemann_renaming_smul, mvS, d.act g S hS]
  · unfold TwistedHeight₂
    rw [d.D_mv g hy, (A.nu_smul q g y y n).2]

end AbcNumberFields.E.Exact
