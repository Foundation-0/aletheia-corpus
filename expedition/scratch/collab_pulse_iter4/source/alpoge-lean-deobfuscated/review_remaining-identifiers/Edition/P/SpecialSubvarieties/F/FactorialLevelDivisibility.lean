/- Reading edition
Proves properties of the level condition requiring a large factorial to divide M. These
include transfer to multiples, divisibility by small integers, largeness of M, and the
bound g ≤ M.
-/

import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs

set_option autoImplicit false

namespace ZilberPink3.logT
open GrowthBounds

variable {k k' g g' M M' : ℕ}

theorem hundred_le_lam (g : ℕ) : ScaleAtLeast65536 (g + 65536) := Nat.le_add_left _ _

theorem of_le2 (h : logT k g M) (l : E k' (g' + 65536) ≤ E k (g + 65536)) : logT k' g' M :=
  ⟨h.1, (Nat.factorial_dvd_factorial l).trans h.2⟩

theorem mono (h : logT k g M) (hk : k' ≤ k) (hg : g' ≤ g) : logT k' g' M :=
  h.of_le2 ((E_mono k' (Nat.add_le_add_right hg _)).trans (E_mono_index hk _))

theorem of_dvd2 (h : logT k g M) (h0 : 0 < M') (d : M ∣ M') : logT k g M' := ⟨h0, h.2.trans d⟩

theorem dvd_of_le (h : logT k g M) {a : ℕ} (h0 : 0 < a) (l : a ≤ E k (g + 65536)) : a ∣ M :=
  (Nat.dvd_factorial h0 l).trans h.2

theorem le (h : logT k g M) : E k (g + 65536) ≤ M := (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)

theorem large_level (h : logT k g M) : ScaleAtLeast65536 M := ((hundred_le_lam g).E k).mono h.le

theorem le_bound (h : logT k g M) : g ≤ M := (le_E_of_le k (Nat.le_add_right _ _)).trans h.le

theorem step_of_le (h : logT (k + 1) g M) (l : Le 98 (g + 65536) g') : logT k g' M :=
  h.of_le2 (E_comp k 1 _ ▸ E_mono k (le_E_one_of_Le (hundred_le_lam g) (Le.add l Le.discriminant_estimates_le_bound)))

theorem approximable_level_step_sub_inv (h : logT (k + 1) g M) : logT k (g + g) M :=
  h.step_of_le (Le.add (Le.pairSub (Nat.le_add_right _ _)) (Le.pairSub (Nat.le_add_right _ _)))

theorem succ_of_scale_by_q (h : logT (k + 1) g M) : logT k (g + 1) M := h.step_of_le (Le.add (Le.pairSub (Nat.le_add_right _ _)) Le.discriminant_estimates_le_bound)

theorem level2 {P : ℕ → Prop} (h : ∀ M, logT k g M → P M) : Siegel2.EventuallyOnPositiveMultiples P :=
  ⟨_, Nat.factorial_pos _, fun M h0 d => h M ⟨h0, d⟩⟩

end ZilberPink3.logT
