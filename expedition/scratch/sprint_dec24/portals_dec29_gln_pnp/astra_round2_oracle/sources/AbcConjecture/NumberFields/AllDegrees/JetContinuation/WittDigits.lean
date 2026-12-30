import AbcConjecture.NumberFields.AllDegrees.JetContinuation.WittDigitsStatement
import Mathlib.RingTheory.WittVector.TeichmullerSeries

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb)

theorem wittDigits : WittDigits := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end AbcNumberFields.DegreeFree.Continued
