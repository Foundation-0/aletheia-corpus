module

public import AbcConjecture.Foundations.JetTheory.Lifts.Shadow

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.Step

theorem coe_th {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.th c : ℝ) = s.ti c :=
  Real.coe_toNNReal _ (by unfold Sc.ti; positivity)

theorem ti_add_mul_lam_pow {s : Sc} (h : 0 < s.lam) (a b : ℕ) : s.ti (a + b) * s.lam ^ b = s.ti a := by
  rw [Sc.ti, Sc.ti, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem upperEnd_le_two_mul {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) : (hiN s.eta s.lam : ℝ) ≤ 2 * s.lam := by
  have η₁ : s.eta ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [hiN, Real.coe_toNNReal', max_le_iff, hi]
  exact ⟨by nlinarith, by positivity⟩

theorem ev_sizes {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in adm, ∀ r : ℕ, (r : ℝ) * s.th 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.nS C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.nS C₀ + 1 ∧
      ∀ p : PrimeWindow₂ C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.nS C₀ + 1 := by
  filter_upwards [ev_lam_ge 1, ev_J 80 60, ev_J 16 52, ev_J 8 20, ev_J_ge 8, ev_lam (3 * C₀ + 1) 1]
    with s hl h₁ h₂ h₃ hJ hlog r hr
  have pos : 0 < s.lam := one_pos.trans_le hl
  have J₁ : 1 ≤ s.J := by linarith
  have count : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg pos.le 16)
    rwa [coe_th pos.le, mul_assoc, ti_add_mul_lam_pow pos 0 16, Sc.ti, pow_zero, mul_one, ← pow_add] at this
  have low : s.J ^ (3 * C₀) ≤ s.nS C₀ + 1 := (Nat.lt_floor_add_one _).le
  have high : (s.nS C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have one : 1 ≤ s.J ^ (3 * C₀) := one_le_pow₀ J₁
  have self : ∀ k, k ≠ 0 → s.J ≤ s.J ^ k := fun k hk => le_self_pow₀ J₁ hk
  refine ⟨count, ?_, ?_, fun p => ⟨h₂.trans ((self C₀ (by omega)).trans p.2.1), ?_⟩⟩
  · have le : 2 * ((s.nS C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 1) :=
      calc 2 * ((s.nS C₀ : ℝ) + 1) * (2 * r) ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.lam ^ 20) := by gcongr; linarith
        _ = s.J ^ (3 * C₀) * (8 * s.lam ^ 20) := by ring
        _ ≤ s.J ^ (3 * C₀) * s.J := by gcongr
        _ = s.J ^ (3 * C₀ + 1) := (pow_succ _ _).symm
    rcases r.eq_zero_or_pos with rfl | hr₀
    · simpa using pos.le
    refine (Real.log_le_log (by positivity) le).trans ?_
    rw [Real.log_pow]
    simpa [Sc.t] using hlog
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.nS C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.nS C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact hJ.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.nS C₀ + 1 := low
    exact_mod_cast this

end AbcFoundations.JetTheory.Step
