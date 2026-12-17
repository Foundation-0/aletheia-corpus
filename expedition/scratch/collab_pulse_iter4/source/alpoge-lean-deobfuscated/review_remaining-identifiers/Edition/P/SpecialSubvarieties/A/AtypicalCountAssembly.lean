/- Reading edition
Combines key vanishing, level change, product, descent, iteration and base-case statements
with further inputs to derive a conditional small point count.
-/

import P.SpecialPoints.C.CoreStatementInterfaces
import P.SpecialSubvarieties.A.AckermannLevelBounds

set_option autoImplicit false
namespace GrowthBounds.U
open Siegel2

theorem unmatched_card_bound_of_mixing (key : KeyVanishingStatement) (lv : uniformGeneralTypeBound) (par : ProductEquationBound) (down : DescentVanishing) (derive_level_vanishing_bound : IterationCountBound) (baseSquaring2 : BaseCaseAndSquaring) (cut : EquationHeightBound) (good : unipotentGrowth) (weight_bound_assembly : ThetaSystemFromGrowthBounds) (finalBound6 : ThreeCirclesBound) :
    PureShimuraBounds2.B.EffectiveTowerAndOptimalityBounds := fun g M hM hd => by
  obtain ⟨bM, hBMSpec⟩ := large_and_ge_of_level_dvd hM hd
  obtain ⟨hInitialBound, eq, -⟩ := baseSquaring2.1 g M 0 hM hd
  have hEOneLeBound : E 1 M ≤ ackermannBound2 M := (E_le_ack_five2 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := derive_level_vanishing_bound g M _ (fun e => ack 6 (e + M + 40)) hInitialBound eq ((bM.E 1).mono hEOneLeBound)
    ((le_E_one_of_Le bM (Le.pow (Le.pairSub le_rfl) (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub hBMSpec)))).trans hEOneLeBound)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (vanishing_witness_ack_bound key lv par down baseSquaring2 hM hd)
  have hGood := good g M hM hd
  have t' := finalBound6 g M _ (le_E_of_le _ (hGood.low.trans hGood.le.1)) (weight_bound_assembly g M _ hGood)
  rw [E_comp, E_comp] at t'
  refine ⟨hInitialBound, t', fun δ V hc => ?_⟩
  obtain ⟨a, b, c⟩ := t δ V hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[ackermannBound2 M + 2] (δ + ackermannBound2 M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ ackermannBound2 M := (le_E 1 M).trans hEOneLeBound
    have it : ∀ y, ScaleAtLeast65536 y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y hYCondition my n => by
      induction n with
      | zero => exact A.pairSub le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.hKPow hYCondition (A.toSubmodule2 hYCondition (Le.add (Le.add (Le.pairSub ih) (Le.pairSub (A.pairSub my))) Le.discriminant_estimates_le_bound)).ack_step
    have my : M ≤ δ + ackermannBound2 M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.toSubmodule2 (bM.mono my) (Le.pow (Le.pairSub (it _ (bM.mono my) my (ackermannBound2 M + 2))) (Le.discriminant_estimates_le_bound (a := 2)))
    refine h1.trans ?_
    have boxFinset : ScaleAtLeast65536 (δ + M) := bM.mono (Nat.le_add_left _ _)
    have hAckBound : A 0 (δ + M) 3 (ackermannBound2 M) := (A.toSubmodule2 boxFinset (Le.add (Le.pairSub (A.pairSub (Nat.le_add_left M δ))) Le.discriminant_estimates_le_bound)).ack_step
    have h2 : A 0 (δ + M) 5 (δ + ackermannBound2 M + 1 + (5 * (ackermannBound2 M + 2) + 2)) :=
      A.toSubmodule2 boxFinset (Le.add (Le.add (Le.add (Le.pairSub (A.pairSub (Nat.le_add_right δ M))) (Le.pairSub hAckBound)) Le.discriminant_estimates_le_bound)
        (Le.add (Le.mul Le.discriminant_estimates_le_bound (Le.add (Le.pairSub hAckBound) Le.discriminant_estimates_le_bound)) Le.discriminant_estimates_le_bound))
    generalize δ + ackermannBound2 M + 1 + (5 * (ackermannBound2 M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := boxFinset; omega⟩
    rw [hw] at h2 ⊢
    refine ack_le_ack_succ_of_le 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ack_le_ack_succ_of_le 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  replace n := (Nat.le_self_pow two_ne_zero _).trans n
  have boxFinset : ScaleAtLeast65536 (δ + M) := bM.mono (Nat.le_add_left _ _)
  have m1 : A 2 (δ + M) 1 (M ^ (2 * g)) := (le_E_one_of_Le bM (Le.pow (Le.pairSub le_rfl) (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub hBMSpec)))).trans ((E_le_ack_five2 1 M).trans
    ((ack_le_ack (show 5 ≤ 7 by norm_num) le_rfl).trans (ack_le_ack_succ_of_le 7 (le_trans (by omega) (add_lt_ack (7 + 1) (δ + M)).le))))
  refine ⟨a, b.trans (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 3))), fun W hW => ?_⟩
  obtain ⟨𝒢, g1, g2⟩ := cut g M _ _ W hInitialBound (A.hundred_le_lam boxFinset) m1 (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 1))) hW.1 (c W hW)
  exact ⟨𝒢, fun P p => ⟨(g1 P p).1.imp fun _ h => ⟨h.1.trans (A.of_le_E_ack boxFinset le_rfl), h.2⟩, (g1 P p).2⟩, g2⟩

end GrowthBounds.U
