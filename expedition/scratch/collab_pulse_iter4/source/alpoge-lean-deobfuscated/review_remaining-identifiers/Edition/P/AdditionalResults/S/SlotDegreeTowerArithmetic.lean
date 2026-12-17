/- Reading edition
Develops monotonicity and closure bounds for a tower-type growth function under sums,
products and powers, then bounds composite parameter functions and assembles an effective
count of optimal subvarieties from these inputs.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.T.TowerExponentialGrowthLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations

namespace SlotBound

open EffectiveZilberPink

theorem lift {y k k' a : ℕ} (ha : a ≤ slotDegree k y) (h : k ≤ k') : a ≤ slotDegree k' y :=
  ha.trans (tower_mono_height h y)

theorem val_prod_le_add {y k a b : ℕ} (hy : ScaleAtLeast65536 y) (ha : a ≤ slotDegree k y) (hb : b ≤ slotDegree k y) : a * b ≤ slotDegree (k + 1) y :=
  up hy (c := 2) (by norm_num) (by rw [sq]; exact Nat.mul_le_mul ha hb)

theorem valuation_add_le_one2 {y k a b : ℕ} (hy : ScaleAtLeast65536 y) (ha : a ≤ slotDegree k y) (hb : b ≤ slotDegree k y) : a + b ≤ slotDegree (k + 1) y := by
  have ht : 65536 ≤ slotDegree k y := hy.slotDegree k
  refine up hy (c := 2) (by norm_num) ?_
  nlinarith

theorem twice_pow_le {y k a b : ℕ} (hy : ScaleAtLeast65536 y) (ha : a ≤ slotDegree k y) (hb : b ≤ slotDegree k y) : a ^ b ≤ slotDegree (k + 2) y :=
  pow_le_tower_add_two hy (c := 1) (by norm_num) (ha.trans (slotDegree_le_succ k y)) (by rw [pow_one]; exact hb)

theorem small {y c : ℕ} (hy : ScaleAtLeast65536 y) (hc : c ≤ 65536) (k : ℕ) : c ≤ slotDegree k y :=
  le_trans (le_trans hc hy) (exponent_le_slotDegree k y)

theorem ackermannBound_le_slotDegree {y B : ℕ} (hy : ScaleAtLeast65536 y) (hB : B ≤ y) : ackermannBound2 B ≤ slotDegree 2 y := by
  have h1 : 10 ^ 58 ≤ slotDegree 1 y := by
    rw [tower_succ2, slot_degree_zero]
    calc (10 : ℕ) ^ 58 ≤ 2 ^ 200 := by norm_num
      _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hy)
  have h2 : B + 4 ≤ slotDegree 1 y := valuation_add_le_one2 hy hB (small hy (by norm_num) 0)
  unfold ackermannBound2
  exact val_prod_le_add hy h1 h2

theorem nu_monotone (n h : ℕ) : Monotone (nu2 n h) := fun a b hab => by
  unfold nu2; exact tower_mono_base _ (by omega)

theorem le_nu (n h : ℕ) (x : ℕ) : x ≤ nu2 n h x := by
  unfold nu2; exact le_trans (by omega) (exponent_le_slotDegree _ _)

theorem leftOutputKeys_monotone {ν : ℕ → ℕ} (hν : Monotone ν) (A B D n : ℕ) : Monotone (iteratedBound3 ν A B D n) := fun a b hab => by
  unfold iteratedBound3
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))) _

theorem leftOutputKeys_le_slotDegree {n A B D y : ℕ} (hy : ScaleAtLeast65536 y) (hn : n + 10 ≤ y) (hA : A ≤ y) (hB : B ≤ y) (hD : D ≤ y) :
    iteratedBound3 (nu2 n (4 * ackermannBound2 B)) A B D n y ≤ slotDegree (4 * n + 33) y := by
  have h0 : ∀ c, c ≤ 65536 → ∀ k, c ≤ slotDegree k y := fun c hc k => small hy hc k
  have hy0 : ∀ k, y ≤ slotDegree k y := fun k => exponent_le_slotDegree k y
  have hk := ackermannBound_le_slotDegree hy hB
  have h1 : ex n ≤ slotDegree 3 y := by unfold ex; exact tower_mono_base 3 (by omega)
  have h2 : n + 1 ≤ slotDegree 3 y := le_trans (by omega) (hy0 3)
  have hE : ex n ^ (n + 1) ≤ slotDegree 5 y := twice_pow_le hy h1 h2
  have hz : y ^ ex n ^ (n + 1) ≤ slotDegree 7 y := twice_pow_le hy (hy0 5) hE
  have hEightMulPowLe : 8 * y ^ ex n ^ (n + 1) ≤ slotDegree 8 y := val_prod_le_add hy (h0 8 (by norm_num) 7) hz
  have hFourMulAckLe : 4 * ackermannBound2 B ≤ slotDegree 8 y := lift (val_prod_le_add hy (h0 4 (by norm_num) 2) hk) (by norm_num)
  have hSixMulNLe : 6 * n ≤ slotDegree 9 y := lift (val_prod_le_add hy (h0 6 (by norm_num) 0) (by rw [slot_degree_zero]; omega)) (by norm_num)
  have hSumLeSlotDegree : 8 * y ^ ex n ^ (n + 1) + 4 * ackermannBound2 B + 6 * n + 16 ≤ slotDegree 11 y :=
    valuation_add_le_one2 hy (valuation_add_le_one2 hy (valuation_add_le_one2 hy hEightMulPowLe hFourMulAckLe) hSixMulNLe) (h0 16 (by norm_num) 10)
  have hAuxLeSlotDegree : nu2 n (4 * ackermannBound2 B) (y ^ ex n ^ (n + 1)) ≤ slotDegree (4 * n + 30) y := by
    unfold nu2
    calc slotDegree (4 * n + 19) (8 * y ^ ex n ^ (n + 1) + 4 * ackermannBound2 B + 6 * n + 16)
        ≤ slotDegree (4 * n + 19) (slotDegree 11 y) := tower_mono_base _ hSumLeSlotDegree
      _ = slotDegree (4 * n + 30) y := by rw [tower_comp]
  have hAD : 4 * A * D ≤ slotDegree (4 * n + 30) y :=
    lift (val_prod_le_add hy (val_prod_le_add hy (h0 4 (by norm_num) 0) hA) (le_trans hD (hy0 1))) (by omega)
  have hV : 4 * A * D * nu2 n (4 * ackermannBound2 B) (y ^ ex n ^ (n + 1)) ≤ slotDegree (4 * n + 31) y := val_prod_le_add hy hAD hAuxLeSlotDegree
  have h2p : 2 ^ (n + 10) ≤ slotDegree 2 y := by
    refine le_trans ?_ (slotDegree_le_succ 1 y)
    rw [tower_succ2, slot_degree_zero]; exact Nat.pow_le_pow_right (by norm_num) hn
  have hex : ackermannBound2 B * 2 ^ (n + 10) ≤ slotDegree (4 * n + 31) y := lift (val_prod_le_add hy hk h2p) (by omega)
  have := twice_pow_le hy hV hex
  unfold iteratedBound3
  simpa [show 4 * n + 31 + 2 = 4 * n + 33 by omega] using this

theorem iterate_le_slotDegree {f : ℕ → ℕ} (hf : Monotone f) {M c : ℕ} (hM : ∀ y, M ≤ y → f y ≤ slotDegree c y) :
    ∀ j, f^[j] M ≤ slotDegree (j * c) M
  | 0 => by rw [Function.iterate_zero_apply, Nat.zero_mul, slot_degree_zero]
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    calc f (f^[j] M) ≤ f (slotDegree (j * c) M) := hf (iterate_le_slotDegree hf hM j)
      _ ≤ slotDegree c (slotDegree (j * c) M) := hM _ (exponent_le_slotDegree _ _)
      _ = slotDegree ((j + 1) * c) M := by rw [tower_comp]; congr 1; ring

theorem isCutOut_mono {n : ℕ} {K : Set ℂ} {δ δ' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : IsCutOutByThetaEquations K δ p)
    (hδ : δ ≤ δ') : IsCutOutByThetaEquations K δ' p := by
  unfold IsCutOutByThetaEquations at h ⊢
  have hp : p.radical = p := by
    conv_lhs => rw [h]
    rw [Ideal.radical_idem]; exact h.symm
  apply le_antisymm
  · calc p = _ := h
      _ ≤ (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical :=
        Ideal.radical_mono (Ideal.span_mono fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) =>
          (⟨hF.1, hF.2.1.trans hδ, hF.2.2⟩ : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K))
  · calc (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical ≤ p.radical :=
        Ideal.radical_mono (Ideal.span_le.2 fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K) => hF.1)
      _ = p := hp

theorem fewOptimal_mono2 {n : ℕ} {K : Set ℂ} {ω ω' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : FewOptimal2 K ω p)
    (hω : ω ≤ ω') : FewOptimal2 K ω' p := by
  unfold FewOptimal2 at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.trans hω, fun q hq => ?_⟩
  obtain ⟨a, b, c⟩ := h3 q hq
  refine ⟨fun S hS => ?_, fun i x hx hWitness => ?_, fun i k N h1 h2 => (c i k N h1 h2).trans hω⟩
  · unfold HasBoundedThetaRelations at a
    obtain ⟨G, hG, h0, hd, hWitness, hc⟩ := a S hS
    exact ⟨G, hG, h0, hd.trans hω, hWitness, hc⟩
  · have hb := b i x hx hWitness
    unfold HasBoundedCMDisc at hb ⊢
    obtain ⟨τ, a', b', c', e1, e2, hTripleSpec, hOmegaBound⟩ := hb
    exact ⟨τ, a', b', c', e1, e2, hTripleSpec, hOmegaBound.trans (by exact_mod_cast hω)⟩

end SlotBound

open EffectiveZilberPink SlotBound

theorem effectiveOptimalLoci_of_bound : auxiliaryStatement2 → EffectiveOptimalSubvarietyBound → effectiveOptimalLociBound := by
  intro hFirstInput hSecondInput A B hA habc n δ D r t K₀ p ht hfd hfr hParameterCondition
  have hFG : FinitelyGeneratedOfDegree2 D (K₀.restrictScalars ℚ) := ⟨r, t, K₀, ht, hfd, hfr, rfl⟩
  have hk : 1 ≤ ackermannBound2 B := Nat.succ_le_of_lt (by unfold ackermannBound2; positivity)
  have hyp : Assumptions A B (nu2 n (4 * ackermannBound2 B)) n :=
    ⟨hA, habc, nu_monotone n _, le_nu n _, hFirstInput n _ (by omega)⟩
  have hRestrictScalarsSpec : IsCutOutByThetaEquations ((K₀.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ)
      (n + δ + A + B + D + 65536) p := isCutOut_mono hParameterCondition (by omega)
  have hf := hSecondInput A B (nu2 n (4 * ackermannBound2 B)) n (n + δ + A + B + D + 65536) D (K₀.restrictScalars ℚ) p hyp hFG
    (by omega) (by omega) hRestrictScalarsSpec
  refine fewOptimal_mono2 hf ?_
  have hTwoPowSixteen : (2 : ℕ) ^ 16 = 65536 := by norm_num
  unfold SampleDomain
  rw [hTwoPowSixteen]
  calc (iteratedBound3 (nu2 n (4 * ackermannBound2 B)) A B D n)^[n + 2] (n + δ + A + B + D + 65536)
      ≤ slotDegree ((n + 2) * (4 * n + 33)) (n + δ + A + B + D + 65536) :=
        iterate_le_slotDegree (leftOutputKeys_monotone (nu_monotone n _) A B D n)
          (fun y hy => leftOutputKeys_le_slotDegree (show ScaleAtLeast65536 y from le_trans (by omega) hy) (by omega) (by omega) (by omega)
            (by omega)) (n + 2)
    _ ≤ slotDegree ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 65536) := tower_mono_height (by nlinarith) _

end EffectiveModularRelations
