module

public import AbcConjecture.Foundations.JetTheory.Lifts.Variables

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
open HCone

structure Large (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem ev_large : ∀ᶠ s : Sc in adm, Large s := by
  filter_upwards [ev_t 100, ev_lam 100 2, ev_pos] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩

namespace Large
variable {s : Sc} (h : Large s)
include h
theorem t_pos : 0 < s.t := by linarith [h.t]
theorem t_le_sq : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem big : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.t_le_sq]
theorem one_le : 1 ≤ s.lam := by linarith [h.big]
theorem lam_pos : 0 < s.lam := by linarith [h.big]
theorem error_pos₂ (a : ℕ) : 0 < s.er a := pow_pos (inv_pos.2 h.t_pos) a
theorem invPow_pos (c : ℕ) : 0 < s.ti c := pow_pos (inv_pos.2 h.lam_pos) c
theorem error_antitone {a b : ℕ} (hab : a ≤ b) : s.er b ≤ s.er a :=
  pow_le_pow_of_le_one (inv_pos.2 h.t_pos).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem invPow_antitone {a b : ℕ} (hab : a ≤ b) : s.ti b ≤ s.ti a :=
  pow_le_pow_of_le_one (inv_pos.2 h.lam_pos).le (inv_le_one_of_one_le₀ h.one_le) hab
theorem invPow_le_one (c : ℕ) : s.ti c ≤ 1 := h.invPow_antitone (Nat.zero_le c)
theorem lam_mul_invPow_one : s.lam * s.ti 1 = 1 := by rw [Sc.ti, pow_one, mul_inv_cancel₀ h.lam_pos.ne']
theorem pow_mul_error_add (r a : ℕ) : s.t ^ r * s.er (a + r) = s.er a := by
  rw [Sc.er, Sc.er, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.t_pos.ne', one_pow, mul_one]
theorem hundred_mul_error_succ_le (a : ℕ) : 100 * s.er (a + 1) ≤ s.er a := by
  rw [← h.pow_mul_error_add 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.error_pos₂ _).le
theorem hundred_mul_error_le_of_lt {a b : ℕ} (hab : a < b) : 100 * s.er b ≤ s.er a :=
  le_trans (mul_le_mul_of_nonneg_left (h.error_antitone hab) (by norm_num)) (h.hundred_mul_error_succ_le a)
theorem hundred_mul_error_le_one {a : ℕ} (ha : 0 < a) : 100 * s.er a ≤ 1 := h.hundred_mul_error_le_of_lt ha
theorem pow_le {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.one_le hab
theorem pow_lt {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.big (pow_pos h.lam_pos a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.pow_le hab
theorem one_le_pow (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.one_le
theorem pow_add_le {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.pow_lt ha, h.pow_lt hb, h.one_le_pow m]
theorem lam_t_sq : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lam_pos]
theorem J_le_cube : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.one_le.trans h.J) three_ne_zero
theorem J_le_two_sq : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.one_le]
end Large

theorem ev_log_size (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in adm, ∀ k ≤ m,
    400 * Real.log (s.base n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [ev_Del n h, ev_t (400 * ((m + 1) * ((n + 4) * C₀ + 21))), ev_t 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.base n C₀ := by
    have := Real.log_le_self (x := s.base n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.Del at this
    linarith
  have hpow : (1 : ℝ) ≤ s.base n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.base n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.base n C₀ ^ (m + 1) :=
    calc ((s.base n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.base n C₀ * s.base n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.base n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by omega)
  calc 400 * Real.log (s.base n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.Del n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.Del
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem ev_base (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in adm, 1 ≤ s.base n C₀ := by
  filter_upwards [ev_Del n h, ev_t 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.Del, h0, Nat.cast_zero, Real.log_zero] at this
  linarith

theorem most_choose {C₀ : ℕ} {J ε : ℝ} {α : PrimeWindow₂ C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : Most ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, Most ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩

theorem unif_name {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : Unif (coord q l) :=
  (unif_coord hq (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (balanced_equiv (Equiv.funUnique Unit _))
theorem local_intValue {q : ℕ} {X : NameSampleSpace → ZMod q} (h : Loc X) : Loc (iv X) := h.comp fun x => (x.val : ℤ)
theorem abs_intValue_le {q : ℕ} [NeZero q] (X : NameSampleSpace → ZMod q) (ω : NameSampleSpace) : |(iv X ω : ℝ)| ≤ q := by
  rw [iv, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
theorem unif_sh {q : ℕ} [NeZero q] {X : NameSampleSpace → ZMod q} {V : NameSampleSpace → ℤ} (hX : Unif X) (hi : Indep X V) : Unif (sh X V) :=
  (Indep.shear hX hi fun v => Equiv.addRight (v : ZMod q)).1
theorem varMove_inv_cancel_left {Γ : Type} (g : Ren) (Z : NameSampleSpace → Γ) : variableMap₂ g⁻¹ (variableMap₂ g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
theorem varMove_cancel_inv {Γ : Type} (g : Ren) (Z : NameSampleSpace → Γ) : variableMap₂ g (variableMap₂ g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem exists_name_ne (q : ℕ) (m : Name) : ∃ l, m ≠ nm q l :=
  (exists_name_notMem q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)

theorem exists_good_step {Y : Type*} {St : ℕ → Y → Prop} {Good : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → Good y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ Good y := by
  by_contra none
  have fall : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, hNy⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := fall M le_rfl
  linarith [hN y]

end AbcFoundations.JetTheory.Chain
