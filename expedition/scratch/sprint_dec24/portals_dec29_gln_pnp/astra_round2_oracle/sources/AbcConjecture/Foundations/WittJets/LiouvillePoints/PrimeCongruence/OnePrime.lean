module

public import AbcConjecture.Foundations.Places.Places
import AbcConjecture.Foundations.Places.Place.RayIntegralFormula
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open Set
open scoped NNReal

noncomputable section

namespace AbcFoundations.Place.PrimeCongruence
open Closed Closed.PureBar
variable {𝔏 : Type} [RkLat 𝔏] (v : Place 𝔏) {z z' : Fil 𝔏}

theorem bar_mem (S : 𝔏) : v.bar S ∈ v.T.C Unit := (v.pure S).1

theorem bar_le_o (S : 𝔏) : v.bar S ≤ v.T.o := pow_unit v.T.o ▸ (v.pure S).2.1

theorem nuTilde_mem (z : Fil 𝔏) : (v.joinMap z).pt.1 ∈ v.T.C Unit := v.T.L_le _ (v.joinMap z).pt.2

theorem bar_step_le (hz : (range z.step).Finite) (c : ℝ) : v.bar (z.step c) ≤ v.T.pw c (v.joinMap z).pt.1 := by
  have le := (uniformizerPow_le_uniformizerPow_iff c (v.T.power_mem_aux _ _ (bar_mem v _)) (nuTilde_mem v z)).2 ((v.nuTilde_isLUB z hz).1 (mem_range_self c))
  rwa [← uniformizerPow_add _ _ (bar_mem v _), add_neg_cancel, uniformizerPow_zero (bar_mem v _)] at le

theorem nuTilde_le_pow_sup_pow (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.joinMap z).pt.1 ≤ v.T.pw (-M) (v.bar (z.step c)) ⊔ v.T.pw (-c) v.T.o := by
  have hs := Fil.stair_of_finite hz
  obtain ⟨R, -, -, top⟩ := hs.exists_range
  refine ⟨max M₀ R, le_max_left _ _, (v.nuTilde_isLUB z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((uniformizerPow_le_uniformizerPow_iff _ (bar_mem v _) o_mem_C_unit).2 (bar_le_o v _)).trans
      (uniformizerPow_anti (neg_le_neg h₁) o_mem_C_unit)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((uniformizerPow_le_uniformizerPow_iff _ (bar_mem v _) (bar_mem v _)).2 (v.bar.monotone (hs.anti h₁))).trans
      (uniformizerPow_anti (neg_le_neg (h₂.trans (le_max_right _ _))) (bar_mem v _))).trans le_sup_left
  · rw [top β h₂, v.bar_bot, uniformizerPow_bot]
    exact bot_le

theorem o_inf_pw_nut_le_win_bar_step (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.pw c (v.joinMap z).pt.1 ≤ v.T.win φ (v.bar (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := nuTilde_le_pow_sup_pow v hz (c - φ) c
  set S := v.bar (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := bar_mem v _
  have ho : v.T.o ∈ v.T.C Unit := o_mem_C_unit
  have moved := (uniformizerPow_le_uniformizerPow_iff c (nuTilde_mem v z) ((v.T.C Unit).sup_mem (v.T.power_mem_aux _ _ hS) (v.T.power_mem_aux _ _ ho))).2 le
  rw [uniformizerPow_sup _ (v.T.power_mem_aux _ _ hS) (v.T.power_mem_aux _ _ ho), ← uniformizerPow_add _ _ hS, ← uniformizerPow_add _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at moved
  have pure := piPow_inf_piPow_o (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, uniformizerPow_zero ho, uniformizerPow_zero hS] at pure
  refine (inf_le_inf_left _ moved).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.powUniformizerLe φ hφ _ ho), inf_comm, pure, win, pow_unit]

theorem rel_step_window_le_dist (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.bar (z.step c)) (v.T.win φ (v.bar (z'.step (c - φ))))).toReal ≤ dist (v.joinMap z) (v.joinMap z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toNormSys.rel_ne_top (v.joinMap z).pt (v.joinMap z').pt) ?_) (rel_le_dist _ _)
  calc v.T.rel (v.bar (z.step c)) (v.T.win φ (v.bar (z'.step (c - φ))))
      ≤ v.T.rel (v.bar (z.step c)) (v.bar (z.step c) ⊓ v.T.pw c (v.joinMap z').pt.1) :=
        v.T.rel_anti_right _ ((inf_le_inf_right _ (bar_le_o v _)).trans (o_inf_pw_nut_le_win_bar_step v hz' c hφ))
    _ = v.T.rel (v.bar (z.step c)) (v.T.pw c (v.joinMap z').pt.1) := v.T.rel_inf _ _
    _ ≤ v.T.rel (v.T.pw c (v.joinMap z).pt.1) (v.T.pw c (v.joinMap z').pt.1) := v.T.rel_mono_left (bar_step_le v hz c) _
    _ = v.T.rel (v.joinMap z).pt.1 (v.joinMap z').pt.1 := rel_uniformizerPow_eq_rel c (nuTilde_mem v z) (nuTilde_mem v z')

end AbcFoundations.Place.PrimeCongruence
