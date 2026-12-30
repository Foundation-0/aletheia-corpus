import PCurvature.ConjugateConnections.Frames.Norms
import PCurvature.Hull.Use.Volume

namespace PCurvatureTheory.Conjugate
open Filter Real Module

structure Expo (f : ℕ → ℝ) : Prop where
  out : ∃ C : ℝ, ∀ N ≥ 1, |f N| ≤ exp (C * N)

namespace Expo
variable {f g : ℕ → ℝ}

theorem base (c : ℝ) : Expo fun N => c ^ N :=
  ⟨|c|, fun N _ => by rw [abs_pow, mul_comm, exp_nat_mul]; gcongr; linarith [add_one_le_exp |c|]⟩

theorem of_le (hg : Expo g) (h : ∀ N ≥ 1, |f N| ≤ g N) : Expo f :=
  ⟨hg.out.imp fun _ hC N hN => (h N hN).trans ((le_abs_self _).trans (hC N hN))⟩

theorem base_mul (c : ℝ) (k : ℕ) : Expo fun N => c ^ (k * N) := by simpa only [pow_mul] using base (c ^ k)
theorem exp_mul (c : ℝ) : Expo fun N => exp (c * N) := ⟨c, by simp⟩
theorem self : Expo fun N => N := (base 2).of_le fun N _ => by rw [Nat.abs_cast]; exact_mod_cast N.lt_two_pow_self.le
theorem const (c : ℝ) : Expo fun _ => c := (base (|c| + 1)).of_le fun N hN => (lt_add_one _).le.trans (le_self_pow₀ (by simp) (by omega))

theorem mul (hf : Expo f) (hg : Expo g) : Expo fun N => f N * g N := by
  obtain ⟨⟨C, hC⟩, D, hD⟩ := And.intro hf.out hg.out
  exact ⟨C + D, fun N hN => by grw [abs_mul, add_mul, exp_add, hC N hN, hD N hN]⟩

theorem add (hf : Expo f) (hg : Expo g) : Expo fun N => f N + g N := by
  obtain ⟨⟨C, hC⟩, D, hD⟩ := And.intro hf.out hg.out
  refine ((const 2).mul (exp_mul (max C D))).of_le fun N hN => ?_
  grw [abs_add_le, hC N hN, hD N hN, two_mul]
  gcongr <;> simp

theorem pow (hf : Expo f) (k : ℕ) : Expo fun N => f N ^ k := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem le (hf : Expo f) : ∀ᶠ C : ℝ in atTop, ∀ N ≥ 1, f N ≤ exp (C * N) := by
  obtain ⟨C, hC⟩ := hf
  filter_upwards [eventually_ge_atTop C] with D hD N hN
  grw [le_abs_self (f N), hC N hN, hD]

theorem absorb (hf : Expo f) (L : ℝ) : ∀ᶠ L' : ℝ in atTop, ∀ N ≥ 1, f N * exp (-L' * N) ≤ exp (-L * N) := by
  filter_upwards [(hf.mul (exp_mul L)).le] with L' h N hN
  simpa [exp_neg, mul_inv_le_iff₀, exp_pos, le_inv_mul_iff₀'] using h N hN

end Expo

macro "expo" : tactic =>
  `(tactic| ((try simp only [Nat.cast_add, Nat.cast_mul, pow_add, ← Nat.mul_assoc]); repeat' with_reducible first
    | exact Expo.const _ | exact Expo.self | exact Expo.base _ | exact Expo.base_mul _ _ | exact Expo.exp_mul _ | assumption
    | apply Expo.mul | apply Expo.add | apply Expo.pow))

variable {F : Type} [Field F] [NumberField F]

open Hull in
theorem rank_le (e : F →+* ℂ) (a : ℝ) (w : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℝ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ (κ : Type) [Fintype κ], Fintype.card κ ≤ w * N → ∀ (V : Set (κ → F)) (E : Submodule ℂ (κ → ℂ)),
      (∀ v ∈ V, Low (exp (a * N)) v ∧ ∃ z ∈ E, ∀ k, ‖e (v k) - z k‖ ≤ exp (-L * N)) → finrank F (Submodule.span F V) ≤ (1 + ε) * finrank ℂ E := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ((1 + ε) * (finrank ℚ F * (|a| + 1)) / ε)] with L h0 hL
  filter_upwards [poly_le_exp (6 * w) 1 one_pos] with N hN κ _ hκ V E h
  have near : Near e (E : Set (κ → ℂ)) ⊥ (exp (-L * N)) (finrank ℂ E) :=
    ⟨E, le_rfl, fun x hx => ⟨x, Submodule.mem_sup_right hx, by simp [exp_nonneg]⟩⟩
  have key := near.finrank_hull_le (a := |a|) h0.le (by grw [hκ]; simpa [mul_assoc] using hN)
  have le : Submodule.span F V ≤ hull e (conv E) L |a| N := Submodule.span_mono fun v hv => by
    obtain ⟨low, z, hz, h⟩ := h v hv
    refine ⟨fun k => ⟨(low k).1, by grw [(low k).2, ← le_abs_self]⟩, (exp (|a| * N))⁻¹ • z, Combo.mem (E.smul_of_tower_mem _ hz), ?_⟩
    rw [smul_inv_smul₀ (exp_ne_zero _), pi_norm_le_iff_of_nonneg (exp_nonneg _)]
    exact fun k => (h k).trans (by gcongr; simp)
  grw [Submodule.finrank_mono le]
  rw [finrank_bot, Nat.cast_zero, zero_add] at key
  generalize finrank F (hull e (conv (E : Set (κ → ℂ))) L |a| N) = r at key
  refine le_of_mul_le_mul_left ?_ h0
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 hL) r.cast_nonneg, mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 1 + ε)]

end PCurvatureTheory.Conjugate
