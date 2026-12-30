import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement
import AbcConjecture.Foundations.JetTheory.OrthogonalCopies.Independence

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace ModelOffKeeps
open JetTheory
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense]

private theorem keepsSub_step {I : Finset Name} {x x' : W.M.F} (h : Fil.Opp x x') (hx : LivesOn I x)
    (hx' : LivesOn I x') {U : W.M.Sub Unit} (hU : U ∈ stepsOff W I) : Fil.KeepsSub x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, LivesOn I y → ∀ a, FiniteLengthSystem.lg (U ⊓ y.step a) = FiniteLengthSystem.lg U * FiniteLengthSystem.lg (y.step a) := fun hy a => by
    have := length_inf_pow_of_subOff hU (hy.off hd.symm a)
    rwa [PP.Sub.pow_unit, inf_comm, mul_comm] at this
  rw [Fil.KeepsSub, inner_ind_eq_mul_mean_of_indep (indep hx), inner_ind_eq_mul_mean_of_indep (indep hx'), h.mean]
  ring

private theorem keepsSub_off {I : Finset Name} {x x' : W.M.F} (h : Fil.Opp x x') (hx : LivesOn I x)
    (hx' : LivesOn I x') {S : W.M.Sub Unit} (hS : SubOff W I S) : Fil.KeepsSub x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      Fil.KeepsSub x x' U ↔ Fil.KeepsSub (x.addConst (-x.mean)) (x'.addConst (-(-x.mean))) U := fun {U} => by
    rw [Fil.KeepsSub, Fil.KeepsSub, Fil.inner_addConst_right, Fil.inner_addConst_right]
    constructor <;> intro e <;> linarith
  have mass : mass (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (FiniteLengthSystem.keepsSub_of_mem_cl (h.addConst _) ?_ (fun U hU => shift.1 (keepsSub_step h hx hx' hU)) hS)
  rw [Fil.mean_addConst, mass]
  ring

end ModelOffKeeps

theorem modelOffKeeps : ModelOffKeeps := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up dn
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.adms]
  obtain ⟨d, on⟩ := S.livesOn_of_livesOffFrameVector ok hN
  exact fun t => ModelOffKeeps.keepsSub_off n.opp up dn (on.off disjoint_others t)

end AbcNumberFields.DegreeFree.Continued.Line
