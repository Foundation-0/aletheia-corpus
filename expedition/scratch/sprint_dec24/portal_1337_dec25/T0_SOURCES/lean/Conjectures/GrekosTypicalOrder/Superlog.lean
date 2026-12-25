import Conjectures.GrekosTypicalOrder.LogGroups
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Super-logarithmic growth

`Superlog f` says that `f` eventually dominates every power of `Nat.log 2 s + 1`.  The thinning
step replaces `f` by `(f s - c₀) / Gf Δ s - c₁`, and this class is preserved.
-/

namespace GrekosTypicalOrder

open Filter Topology

def Superlog (f : ℕ → ℕ) : Prop := ∀ t, ∃ L, ∀ s, L ≤ s → (Nat.log 2 s + 1) ^ t ≤ f s

theorem poly_le_two_pow (t C : ℕ) : ∃ n0, ∀ n, n0 ≤ n → C * (n + 1) ^ t ≤ 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt t (one_lt_two : (1 : ℝ) < 2)
  have h2 := h.comp (tendsto_add_atTop_nat 1)
  have h3 := (h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * (C + 1)) by positivity)))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 h3
  refine ⟨n0, fun n hn => ?_⟩
  have h4 := hn0 n hn
  simp only [Function.comp] at h4
  have hpos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  rw [div_lt_iff₀ hpos] at h4
  have h5 : ((C : ℝ) + 1) * ((n : ℝ) + 1) ^ t ≤ 2 ^ n := by
    have : (2 * ((C : ℝ) + 1)) * (((n + 1 : ℕ) : ℝ) ^ t) ≤ 2 * 2 ^ n := by
      have h6 : ((n + 1 : ℕ) : ℝ) ^ t * (2 * ((C : ℝ) + 1)) ≤ 2 ^ (n + 1) := by
        have := mul_le_mul_of_nonneg_right h4.le (show (0 : ℝ) ≤ 2 * ((C : ℝ) + 1) by positivity)
        have h7 : (1 / (2 * ((C : ℝ) + 1)) * 2 ^ (n + 1)) * (2 * ((C : ℝ) + 1)) = 2 ^ (n + 1) := by
          field_simp
        linarith
      calc (2 * ((C : ℝ) + 1)) * (((n + 1 : ℕ) : ℝ) ^ t)
          = ((n + 1 : ℕ) : ℝ) ^ t * (2 * ((C : ℝ) + 1)) := by ring
        _ ≤ 2 ^ (n + 1) := h6
        _ = 2 * 2 ^ n := by ring
    push_cast at this
    linarith
  have h8 : (C + 1) * (n + 1) ^ t ≤ 2 ^ n := by exact_mod_cast h5
  nlinarith [Nat.zero_le ((n + 1) ^ t)]

theorem exists_poly_le (t C : ℕ) : ∃ L, ∀ s, L ≤ s → C * (Nat.log 2 s + 1) ^ t ≤ s := by
  obtain ⟨n0, hn0⟩ := poly_le_two_pow t C
  refine ⟨2 ^ n0, fun s hs => ?_⟩
  have hs0 : s ≠ 0 := by have := Nat.one_le_two_pow (n := n0); omega
  have h1 : n0 ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by norm_num) hs
  have h2 : 2 ^ Nat.log 2 s ≤ s := Nat.pow_log_le_self 2 hs0
  exact (hn0 _ h1).trans h2

theorem superlog_window (J B : ℕ) (hB : 0 < B) :
    Superlog (fun s => ((s + 1) / 2 - J) / B) := by
  intro t
  obtain ⟨L, hL⟩ := exists_poly_le t (2 * B + 2 * J + 2)
  refine ⟨L, fun s hs => ?_⟩
  have h := hL s hs
  have hX : 1 ≤ (Nat.log 2 s + 1) ^ t := Nat.one_le_pow _ _ (by omega)
  set X := (Nat.log 2 s + 1) ^ t with hXdef
  show X ≤ ((s + 1) / 2 - J) / B
  rw [Nat.le_div_iff_mul_le hB]
  have h1 : J ≤ J * X := Nat.le_mul_of_pos_right _ hX
  have h2 : (2 * B + 2 * J + 2) * X = 2 * (X * B) + 2 * (J * X) + 2 * X := by ring
  omega

/-- The thinning step preserves super-logarithmic growth. -/
theorem superlog_thin {f : ℕ → ℕ} (hf : Superlog f) (c0 c1 Δ : ℕ) :
    Superlog (fun s => (f s - c0) / Gf Δ s - c1) := by
  intro t
  obtain ⟨L1, hL1⟩ := hf (t + 2)
  set K := 6 * (Δ + 1) ^ 2 * 2 ^ (2 * Δ + 2) with hK
  set R := (1 + c1) * K + c0 with hR
  refine ⟨max L1 (2 ^ R), fun s hs => ?_⟩
  have hs1 : L1 ≤ s := (le_max_left _ _).trans hs
  have hs2 : 2 ^ R ≤ s := (le_max_right _ _).trans hs
  have hs0 : s ≠ 0 := by have := Nat.one_le_two_pow (n := R); omega
  have hlog : R ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by norm_num) hs2
  set ℓ := Nat.log 2 s + 1 with hℓ
  have hG : Gf Δ s = K * ℓ := by unfold Gf; rw [hK]; ring
  have hf1 := hL1 s hs1
  have hX : 1 ≤ ℓ ^ t := Nat.one_le_pow _ _ (by omega)
  have hGpos : 0 < K * ℓ := by rw [hK]; positivity
  show ℓ ^ t ≤ (f s - c0) / Gf Δ s - c1
  have key : (ℓ ^ t + c1) * Gf Δ s ≤ f s - c0 := by
    rw [hG]
    have e : ℓ ^ (t + 2) = ℓ ^ t * ℓ * ℓ := by ring
    have h1 : (ℓ ^ t + c1) * (K * ℓ) + c0 ≤ ℓ ^ t * ℓ * ℓ := by
      have h2 : (ℓ ^ t + c1) ≤ (1 + c1) * ℓ ^ t := by nlinarith
      have h3 : (ℓ ^ t + c1) * (K * ℓ) ≤ (1 + c1) * K * (ℓ ^ t * ℓ) := by
        calc (ℓ ^ t + c1) * (K * ℓ) ≤ ((1 + c1) * ℓ ^ t) * (K * ℓ) :=
              Nat.mul_le_mul_right _ h2
          _ = (1 + c1) * K * (ℓ ^ t * ℓ) := by ring
      have h4 : c0 ≤ c0 * (ℓ ^ t * ℓ) := Nat.le_mul_of_pos_right _ (by nlinarith)
      have h5 : ((1 + c1) * K + c0) * (ℓ ^ t * ℓ) ≤ ℓ * (ℓ ^ t * ℓ) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    rw [e] at hf1
    exact Nat.le_sub_of_add_le (h1.trans hf1)
  have h6 : ℓ ^ t + c1 ≤ (f s - c0) / Gf Δ s := by
    rw [Nat.le_div_iff_mul_le (by rw [hG]; exact hGpos)]
    exact key
  omega

end GrekosTypicalOrder
