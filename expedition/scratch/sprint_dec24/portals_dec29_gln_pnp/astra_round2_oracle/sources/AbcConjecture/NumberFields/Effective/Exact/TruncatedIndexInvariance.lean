import AbcConjecture.NumberFields.Effective.Exact.StatementStages
import AbcConjecture.Foundations.Places.ClosedAction
import AbcConjecture.Foundations.WittJets.LiouvillePoints.RelativeLengths.OnePrime

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone

theorem window_app_eq_app_window {T : Closed} {Γ : Type} [Group Γ] (a : T.Act Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.win φ (a.app g S) = a.app g (T.win φ S) := by
  unfold Closed.win
  rw [a.sup g _ hS _ (T.power_mem_aux _ _ Closed.o_mem_C), a.app_uniformizerPow_integers]

theorem windowLengthAtPrime_mvS (A : Arith) (ℓ : Nat.Primes) (g : GG Name) (φ : ℝ) (U U' : A.M.Sub Unit) :
    WindowLength.windowLengthAtPrime ℓ φ (mvS A g U) (mvS A g U') = WindowLength.windowLengthAtPrime ℓ φ U U' := by
  have hU : A.bar ℓ U ∈ (A.pl ℓ).T.C Unit := (A.bar_pure ℓ U).1.1
  have hU' : A.bar ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.bar_pure ℓ U').1.1
  have hW : (A.pl ℓ).T.win φ (A.bar ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold Closed.win
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.power_mem_aux _ _ Closed.o_mem_C)
  unfold WindowLength.windowLengthAtPrime mvS
  rw [← A.actT_bar ℓ g Unit U, ← A.actT_bar ℓ g Unit U', window_app_eq_app_window (A.actT ℓ) g φ hU',
    (A.actT ℓ).rel g _ hU _ hW]

theorem truncatedIndex_renaming_invariant : T8 := by
  intro A g m φ U U'
  unfold Steps.lenAt
  exact Finset.sum_congr rfl fun ℓ _ => by rw [windowLengthAtPrime_mvS]

end AbcNumberFields.E.Exact
