import Conjectures.SzymanskiAlmostAll.Packing

/-!
# Drift estimates in the modified law

The exponential potential of one resource load and the moment potential of a
joint load (`results/szymanski-almost-all/PROOF.md`, sections 3 and 4).
-/

namespace SzymanskiRouting.Setup

open Finset

variable {I ρ : Type*} [Fintype I] [Fintype ρ] [DecidableEq I] [DecidableEq ρ]
variable {P : Setup I ρ}

/-- The drop of the load of `a` caused by an event. -/
noncomputable def u (P : Setup I ρ) (w : I → ℝ) (a : ρ) (y : I ⊕ ρ) : ℝ :=
  ∑ E, if a ∈ P.s E ∧ ¬ Disjoint (P.sup (some y)) (P.s E) then w E else 0

theorem u_nonneg {w : I → ℝ} (hw : ∀ E, 0 ≤ w E) (a : ρ) (y : I ⊕ ρ) : 0 ≤ P.u w a y :=
  sum_nonneg fun E _ => by split <;> simp [hw]

/-- The total weighted drop from the events avoiding `a`. -/
noncomputable def S1 (P : Setup I ρ) (w : I → ℝ) (a : ρ) : ℝ :=
  ∑ y, if a ∈ P.sup (some y) then 0 else P.rate w y * P.u w a y

/-- The second moment of the drops. -/
noncomputable def S2 (P : Setup I ρ) (w : I → ℝ) (a : ρ) : ℝ :=
  ∑ y, if a ∈ P.sup (some y) then 0 else P.rate w y * P.u w a y ^ 2

/-- The part of the weighted drop which the modified law suppresses. -/
noncomputable def SF (P : Setup I ρ) (w : I → ℝ) (a : ρ) (F : I) : ℝ :=
  ∑ y, if a ∈ P.sup (some y) ∨ Disjoint (P.sup (some y)) (P.s F) then 0
    else P.rate w y * P.u w a y

/-- The derivative identity for one load. -/
theorem S1_eq (w : I → ℝ) (a : ρ) :
    P.S1 w a = ∑ E, if a ∈ P.s E then w E * (P.R w (P.s E) - P.L) else 0 := by
  have h1 : ∀ E, a ∈ P.s E → P.R w (P.s E) - P.L
      = ∑ y, if a ∈ P.sup (some y) then 0
          else if Disjoint (P.sup (some y)) (P.s E) then 0 else P.rate w y := by
    intro E ha
    rw [← R_singleton (P := P) w a, R, R, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : a ∈ P.sup (some y)
    · have : ¬ Disjoint (P.sup (some y)) (P.s E) := not_disjoint_iff.2 ⟨a, hy, ha⟩
      simp [hy, this]
    · simp [hy]
  have h2 : (∑ E, if a ∈ P.s E then w E * (P.R w (P.s E) - P.L) else 0)
      = ∑ E, ∑ y, if a ∈ P.s E then (w E * if a ∈ P.sup (some y) then 0
          else if Disjoint (P.sup (some y)) (P.s E) then 0 else P.rate w y) else 0 := by
    refine sum_congr rfl fun E _ => ?_
    split
    · rename_i ha
      rw [h1 E ha, mul_sum]
    · simp
  rw [h2, sum_comm, S1]
  refine sum_congr rfl fun y _ => ?_
  split
  · simp
  · rw [u, mul_sum]
    refine sum_congr rfl fun E _ => ?_
    by_cases ha : a ∈ P.s E <;> by_cases hd : Disjoint (P.sup (some y)) (P.s E) <;>
      simp [ha, hd, mul_comm]

theorem u_le_D {w : I → ℝ} (hw : ∀ E, 0 ≤ w E) (a : ρ) (y : I ⊕ ρ) : P.u w a y ≤ P.D w a :=
  sum_le_sum fun E _ => by
    by_cases ha : a ∈ P.s E
    · simp only [ha, true_and, ite_true]
      split
      · exact le_rfl
      · exact hw E
    · simp [ha]

theorem S1_le (h : P.Base) {w : I → ℝ} (hw : P.Good w) (a : ρ) : P.S1 w a ≤ 2 * P.K := by
  have hK := P.K_ge_two
  rw [S1_eq]
  have h1 : (∑ E, if a ∈ P.s E then w E * (P.R w (P.s E) - P.L) else 0) ≤ P.D w a * P.K := by
    rw [D, sum_mul]
    refine sum_le_sum fun E _ => ?_
    split
    · refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg E)
      have := R_le_K h hw (P.s E)
      have := h.one_le_L
      linarith
    · simp
  refine h1.trans (mul_le_mul_of_nonneg_right ((hw.le_L a).trans h.L_le_two) (by linarith))

theorem S1_nonneg {w : I → ℝ} (hw : P.Good w) (a : ρ) : 0 ≤ P.S1 w a :=
  sum_nonneg fun y _ => by
    split
    · exact le_rfl
    · exact mul_nonneg (rate_nonneg hw y) (u_nonneg hw.nonneg a y)

/-- The relative growth of a surviving weight. -/
noncomputable def g (P : Setup I ρ) (δ : ℝ) (w : I → ℝ) (E : I) : ℝ :=
  (1 - δ * P.L) / (1 - δ * P.R w (P.s E)) - 1

theorem g_eq (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w) (E : I) :
    P.g δ w E = δ * (P.R w (P.s E) - P.L) / (1 - δ * P.R w (P.s E)) := by
  have : (1 - δ * P.R w (P.s E)) ≠ 0 := by
    have := hδ.δR h hw (P.s E); linarith
  unfold g
  rw [div_sub_one this]
  ring

theorem g_nonneg (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w)
    (E : I) : 0 ≤ P.g δ w E := by
  rw [g_eq h hδ hw]
  have h1 := hδ.δR h hw (P.s E)
  have h2 := L_le_R hw (h.ne E)
  exact div_nonneg (mul_nonneg hδ.pos.le (by linarith)) (by linarith)

theorem g_le (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w)
    (E : I) : P.g δ w E ≤ δ * (P.R w (P.s E) - P.L) * (1 + 2 * δ * P.K) := by
  rw [g_eq h hδ hw]
  have h1 := hδ.δR h hw (P.s E)
  have h2 := L_le_R hw (h.ne E)
  have h3 : δ * P.R w (P.s E) ≤ δ * P.K :=
    mul_le_mul_of_nonneg_left (R_le_K h hw _) hδ.pos.le
  have h4 := hδ.le
  have h5 : 0 ≤ δ * P.R w (P.s E) := mul_nonneg hδ.pos.le (R_nonneg hw _)
  rw [div_le_iff₀ (by linarith)]
  have h6 : 1 ≤ (1 + 2 * δ * P.K) * (1 - δ * P.R w (P.s E)) := by
    nlinarith
  have h7 : 0 ≤ δ * (P.R w (P.s E) - P.L) := mul_nonneg hδ.pos.le (by linarith)
  calc δ * (P.R w (P.s E) - P.L)
      = δ * (P.R w (P.s E) - P.L) * 1 := (mul_one _).symm
    _ ≤ δ * (P.R w (P.s E) - P.L) * ((1 + 2 * δ * P.K) * (1 - δ * P.R w (P.s E))) :=
        mul_le_mul_of_nonneg_left h6 h7
    _ = _ := by ring

theorem upd_eq (δ : ℝ) (w : I → ℝ) (Y : Option (I ⊕ ρ)) (E : I) :
    P.upd δ w Y E = if Disjoint (P.sup Y) (P.s E) then w E * (1 + P.g δ w E) else 0 := by
  unfold upd g
  rw [add_sub_cancel]

/-- The jump of one load. -/
theorem D_upd_sub_le (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w)
    (a : ρ) (y : I ⊕ ρ) (_ha : a ∉ P.sup (some y)) :
    P.D (P.upd δ w (some y)) a - P.D w a
      ≤ (∑ E, if a ∈ P.s E then w E * P.g δ w E else 0) - P.u w a y := by
  rw [D, D, u, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun E _ => ?_
  have h1 := mul_nonneg (hw.nonneg E) (g_nonneg h hδ hw E)
  by_cases haE : a ∈ P.s E
  · by_cases hd : Disjoint (P.sup (some y)) (P.s E)
    · simp only [haE, ite_true, upd_eq, hd, not_true_eq_false, and_false, ite_false]
      nlinarith
    · simp only [haE, ite_true, upd_eq, hd, not_false_eq_true, and_self, ite_false, ite_true]
      linarith
  · simp [haE]

theorem D_upd_none_sub_le (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ}
    (hw : P.Good w) (a : ρ) :
    P.D (P.upd δ w none) a - P.D w a
      ≤ ∑ E, if a ∈ P.s E then w E * P.g δ w E else 0 := by
  rw [D, D, ← sum_sub_distrib]
  refine sum_le_sum fun E _ => ?_
  have h0 : Disjoint (P.sup none) (P.s E) := disjoint_empty_left _
  split
  · rw [upd_eq, ite_eq_left h0]
    linarith
  · have := mul_nonneg (hw.nonneg E) (g_nonneg h hδ hw E)
    simp

theorem D_upd_of_mem (δ : ℝ) (w : I → ℝ) (a : ρ) (Y : Option (I ⊕ ρ)) (ha : a ∈ P.sup Y) :
    P.D (P.upd δ w Y) a = 0 := by
  refine sum_eq_zero fun E _ => ?_
  split
  · rename_i haE
    exact ite_eq_right (not_disjoint_iff.2 ⟨a, ha, haE⟩)
  · rfl

/-- The error constant in the drift of one load. -/
noncomputable def K1 (P : Setup I ρ) (θ c : ℝ) : ℝ :=
  4 * θ * P.K ^ 2 + 16 * θ ^ 2 * P.K ^ 2 + 8 * θ ^ 3 * P.K * c

theorem exp_neg_le {z : ℝ} (hz : 0 ≤ z) : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
  have h1 : 1 + z + z ^ 2 / 2 ≤ Real.exp z := Real.quadratic_le_exp_of_nonneg hz
  have h2 : 0 ≤ 1 - z + z ^ 2 / 2 := by nlinarith [sq_nonneg (z - 1)]
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos z)]
  have h3 := mul_le_mul_of_nonneg_left h1 h2
  nlinarith [sq_nonneg (z ^ 2)]

set_option maxHeartbeats 1000000 in
-- the drift computation is one long chain of estimates
/-- Drift of the exponential of one load in the modified law. -/
theorem drift_load (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w)
    (F : I) (a : ρ) {θ c : ℝ} (hθ : 0 ≤ θ) (hδθ : δ * (4 * θ * P.K) ≤ 1)
    (hS2 : P.S2 w a ≤ c) (hSF : P.SF w a F ≤ c) :
    ∑ Y, P.q δ F w Y * Real.exp (θ * (P.D (P.upd δ w Y) a - P.D w a))
      ≤ Real.exp (δ * ((θ + θ ^ 2) * c) + δ ^ 2 * P.K1 θ c) := by
  have hK := P.K_ge_two
  have hδ0 := hδ.pos
  set A := ∑ E, if a ∈ P.s E then w E * P.g δ w E else 0 with hA
  have hA0 : 0 ≤ A := sum_nonneg fun E _ => by
    split
    · exact mul_nonneg (hw.nonneg E) (g_nonneg h hδ hw E)
    · exact le_rfl
  have hS1n := S1_nonneg hw a
  have hS1 := S1_le h hw a
  have hAS : A ≤ δ * (1 + 2 * δ * P.K) * P.S1 w a := by
    rw [S1_eq, mul_sum]
    refine sum_le_sum fun E _ => ?_
    split
    · refine (mul_le_mul_of_nonneg_left (g_le h hδ hw E) (hw.nonneg E)).trans (le_of_eq ?_)
      ring
    · simp
  set x1 := θ * A with hx1
  have hx10 : 0 ≤ x1 := mul_nonneg hθ hA0
  have hδK : δ * P.K ≤ 1 / 2 := hδ.le
  have hx1le : x1 ≤ δ * (4 * θ * P.K) := by
    have h1 : A ≤ δ * 2 * (2 * P.K) := by
      refine hAS.trans (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hδ0.le) hS1 hS1n
        (by positivity))
    have := mul_le_mul_of_nonneg_left h1 hθ
    rw [hx1]
    linarith
  have hx11 : x1 ≤ 1 := hx1le.trans hδθ
  -- the pointwise bound on the events
  set v : Option (I ⊕ ρ) → ℝ := fun Y => Y.elim 0 fun y =>
    if a ∈ P.sup (some y) then 0 else P.u w a y with hv
  set m : Option (I ⊕ ρ) → ℝ := fun Y => if a ∈ P.sup Y then 1 else
    Real.exp x1 * (1 - θ * v Y + θ ^ 2 * v Y ^ 2 / 2) with hm
  have hv0 : ∀ Y, 0 ≤ v Y := by
    intro Y
    cases Y with
    | none => exact le_rfl
    | some y =>
      simp only [hv, Option.elim]
      split
      · exact le_rfl
      · exact u_nonneg hw.nonneg _ _
  have hpt : ∀ Y, Real.exp (θ * (P.D (P.upd δ w Y) a - P.D w a)) ≤ m Y := by
    intro Y
    simp only [hm]
    split
    · rename_i ha
      rw [D_upd_of_mem δ w a Y ha, zero_sub, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hθ (neg_nonpos.2 (D_nonneg hw.nonneg a))
    · rename_i ha
      have hΔ : P.D (P.upd δ w Y) a - P.D w a ≤ A - v Y := by
        cases Y with
        | none =>
          simp only [hv, Option.elim, sub_zero]
          exact D_upd_none_sub_le h hδ hw a
        | some y =>
          simp only [hv, Option.elim, ite_eq_right ha]
          exact D_upd_sub_le h hδ hw a y ha
      refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hΔ hθ)).trans ?_
      have : θ * (A - v Y) = x1 + -(θ * v Y) := by rw [hx1]; ring
      rw [this, Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      refine (exp_neg_le (mul_nonneg hθ (hv0 Y))).trans (le_of_eq ?_)
      ring
  refine (sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left (hpt Y) (q_nonneg h hδ hw F Y)).trans ?_
  -- moments of the drop in the modified law
  set M1 := ∑ Y, P.q δ F w Y * v Y with hM1
  set M2 := ∑ Y, P.q δ F w Y * v Y ^ 2 with hM2
  set Q := ∑ Y, if a ∈ P.sup Y then 0 else P.q δ F w Y with hQ
  have hM10 : 0 ≤ M1 := sum_nonneg fun Y _ => mul_nonneg (q_nonneg h hδ hw F Y) (hv0 Y)
  have hM20 : 0 ≤ M2 := sum_nonneg fun Y _ => mul_nonneg (q_nonneg h hδ hw F Y) (sq_nonneg _)
  have hQ0 : 0 ≤ Q := sum_nonneg fun Y _ => by
    split
    · exact le_rfl
    · exact q_nonneg h hδ hw F Y
  have hQ1 : Q ≤ 1 := by
    rw [← sum_q h hδ hw F]
    refine sum_le_sum fun Y _ => ?_
    split
    · exact q_nonneg h hδ hw F Y
    · exact le_rfl
  have hsplit : ∑ Y, P.q δ F w Y * m Y
      = (1 - Q) + Real.exp x1 * (Q - θ * M1 + θ ^ 2 / 2 * M2) := by
    have h1 : ∀ Y, P.q δ F w Y * m Y
        = (P.q δ F w Y - if a ∈ P.sup Y then 0 else P.q δ F w Y)
          + Real.exp x1 * ((if a ∈ P.sup Y then 0 else P.q δ F w Y)
            - θ * (P.q δ F w Y * v Y) + θ ^ 2 / 2 * (P.q δ F w Y * v Y ^ 2)) := by
      intro Y
      have hv' : a ∈ P.sup Y → v Y = 0 := by
        intro ha
        cases Y with
        | none => rfl
        | some y => simp only [hv, Option.elim, ite_eq_left ha]
      simp only [hm]
      split
      · rename_i ha
        rw [hv' ha]; ring
      · ring
    rw [sum_congr rfl fun Y _ => h1 Y, sum_add_distrib, sum_sub_distrib, sum_q h hδ hw F,
      ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have hpos : 0 < 1 - δ * P.R w (P.s F) := by
    have := hδ.δR h hw (P.s F); linarith
  have hq1 : ∀ Y, P.q δ F w (some Y) * v (some Y)
      = δ / (1 - δ * P.R w (P.s F)) *
        (if a ∈ P.sup (some Y) ∨ ¬ Disjoint (P.sup (some Y)) (P.s F) then 0
          else P.rate w Y * P.u w a Y) := by
    intro y
    simp only [q, hv, Option.elim, pr]
    by_cases ha : a ∈ P.sup (some y) <;> by_cases hd : Disjoint (P.sup (some y)) (P.s F) <;>
      simp [ha, hd]
    all_goals ring
  have hM1low : δ * (P.S1 w a - P.SF w a F) ≤ M1 := by
    have h1 : M1 = δ / (1 - δ * P.R w (P.s F)) *
        ∑ y, if a ∈ P.sup (some y) ∨ ¬ Disjoint (P.sup (some y)) (P.s F) then 0
          else P.rate w y * P.u w a y := by
      rw [hM1, Fintype.sum_option, mul_sum]
      have h0 : v none = 0 := rfl
      rw [h0, mul_zero, zero_add]
      exact sum_congr rfl fun y _ => hq1 y
    have h2 : P.S1 w a - P.SF w a F
        = ∑ y, if a ∈ P.sup (some y) ∨ ¬ Disjoint (P.sup (some y)) (P.s F) then 0
          else P.rate w y * P.u w a y := by
      rw [S1, SF, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases ha : a ∈ P.sup (some y) <;> by_cases hd : Disjoint (P.sup (some y)) (P.s F) <;>
        simp [ha, hd]
    rw [h1, ← h2]
    refine mul_le_mul_of_nonneg_right ?_ ?_
    · rw [le_div_iff₀ hpos]
      have := mul_nonneg hδ0.le (R_nonneg hw (P.s F))
      nlinarith
    · rw [h2]
      refine sum_nonneg fun y _ => ?_
      split
      · exact le_rfl
      · exact mul_nonneg (rate_nonneg hw y) (u_nonneg hw.nonneg a y)
  have hM2up : M2 ≤ δ * 2 * P.S2 w a := by
    rw [hM2, Fintype.sum_option]
    have h0 : v none = 0 := rfl
    rw [h0, S2, mul_sum]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    refine sum_le_sum fun y _ => ?_
    have hr := rate_nonneg hw y
    by_cases ha : a ∈ P.sup (some y)
    · simp [hv, ha]
    rw [ite_eq_right ha]
    have h3 : 0 ≤ P.rate w y * P.u w a y ^ 2 := mul_nonneg hr (sq_nonneg _)
    have h4 : P.q δ F w (some y) ≤ δ * 2 * P.rate w y := by
      unfold q
      split
      · rw [pr, div_le_iff₀ hpos]
        have h5 := hδ.δR h hw (P.s F)
        have h6 : 0 ≤ δ * P.rate w y := mul_nonneg hδ0.le hr
        nlinarith
      · exact mul_nonneg (mul_nonneg hδ0.le zero_le_two) hr
    have h7 : v (some y) = P.u w a y := by simp only [hv, Option.elim, ite_eq_right ha]
    rw [h7]
    refine (mul_le_mul_of_nonneg_right h4 (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  have hc0 : 0 ≤ c := by
    refine le_trans (sum_nonneg fun y _ => ?_) hS2
    split
    · exact le_rfl
    · exact mul_nonneg (rate_nonneg hw y) (sq_nonneg _)
  have hex : Real.exp x1 ≤ 1 + x1 + x1 ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := x1) (by rwa [abs_of_nonneg hx10])
    have := (abs_le.1 this).2
    linarith
  have hex1 : 1 ≤ Real.exp x1 := Real.one_le_exp hx10
  set V := -(θ * M1) + θ ^ 2 / 2 * M2 with hV
  have hPV : 0 ≤ Q + V := by
    have h1 : 0 ≤ ∑ Y, P.q δ F w Y * m Y :=
      sum_nonneg fun Y _ => mul_nonneg (q_nonneg h hδ hw F Y) ((Real.exp_pos _).le.trans (hpt Y))
    have h2 : Q - θ * M1 + θ ^ 2 / 2 * M2 = Q + V := by rw [hV]; ring
    have h3 : ∀ Y, 0 ≤ (if a ∈ P.sup Y then 0 else
        P.q δ F w Y * (1 - θ * v Y + θ ^ 2 * v Y ^ 2 / 2)) := by
      intro Y
      split
      · exact le_rfl
      · refine mul_nonneg (q_nonneg h hδ hw F Y) ?_
        nlinarith [sq_nonneg (θ * v Y - 1)]
    have h4 : Q + V = ∑ Y, (if a ∈ P.sup Y then 0 else
        P.q δ F w Y * (1 - θ * v Y + θ ^ 2 * v Y ^ 2 / 2)) := by
      have h5 : ∀ Y, (if a ∈ P.sup Y then 0 else
          P.q δ F w Y * (1 - θ * v Y + θ ^ 2 * v Y ^ 2 / 2))
          = (if a ∈ P.sup Y then 0 else P.q δ F w Y)
            - θ * (P.q δ F w Y * v Y) + θ ^ 2 / 2 * (P.q δ F w Y * v Y ^ 2) := by
        intro Y
        have hv' : a ∈ P.sup Y → v Y = 0 := by
          intro ha
          cases Y with
          | none => rfl
          | some y => simp only [hv, Option.elim, ite_eq_left ha]
        split
        · rename_i ha
          rw [hv' ha]; ring
        · ring
      rw [sum_congr rfl fun Y _ => h5 Y, sum_add_distrib, sum_sub_distrib, ← mul_sum,
        ← mul_sum, ← h2]
    rw [h4]
    exact sum_nonneg fun Y _ => h3 Y
  have h1 : ∑ Y, P.q δ F w Y * m Y ≤ 1 + V + (x1 + x1 ^ 2) * (1 + θ ^ 2 / 2 * M2) := by
    have h2 : ∑ Y, P.q δ F w Y * m Y = 1 + V + (Real.exp x1 - 1) * (Q + V) := by
      rw [hsplit, hV]; ring
    rw [h2]
    refine add_le_add le_rfl (mul_le_mul (by linarith) ?_ hPV (by positivity))
    rw [hV]
    have := mul_nonneg hθ hM10
    linarith
  refine h1.trans ?_
  have h3 : 1 + (δ * ((θ + θ ^ 2) * c) + δ ^ 2 * P.K1 θ c)
      ≤ Real.exp (δ * ((θ + θ ^ 2) * c) + δ ^ 2 * P.K1 θ c) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine le_trans ?_ h3
  have hS2n : 0 ≤ P.S2 w a := sum_nonneg fun y _ => by
    split
    · exact le_rfl
    · exact mul_nonneg (rate_nonneg hw y) (sq_nonneg _)
  have hM2c : M2 ≤ δ * 2 * c :=
    hM2up.trans (mul_le_mul_of_nonneg_left hS2 (by linarith))
  have hx1S : x1 ≤ θ * (δ * (1 + 2 * δ * P.K) * P.S1 w a) := mul_le_mul_of_nonneg_left hAS hθ
  have hVx : V + x1 ≤ δ * ((θ + θ ^ 2) * c) + δ ^ 2 * (4 * θ * P.K ^ 2) := by
    have e1 : θ * (δ * (P.S1 w a - P.SF w a F)) ≤ θ * M1 := mul_le_mul_of_nonneg_left hM1low hθ
    have e2 : θ ^ 2 / 2 * M2 ≤ θ ^ 2 / 2 * (δ * 2 * c) :=
      mul_le_mul_of_nonneg_left hM2c (by positivity)
    have e3 : θ * δ * P.SF w a F ≤ θ * δ * c :=
      mul_le_mul_of_nonneg_left hSF (mul_nonneg hθ hδ0.le)
    have e4 : 2 * θ * δ ^ 2 * P.K * P.S1 w a ≤ 2 * θ * δ ^ 2 * P.K * (2 * P.K) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    rw [hV]
    nlinarith
  have hsq : x1 ^ 2 ≤ δ ^ 2 * (16 * θ ^ 2 * P.K ^ 2) := by
    refine (pow_le_pow_left₀ hx10 hx1le 2).trans (le_of_eq ?_)
    ring
  have hcross : (x1 + x1 ^ 2) * (θ ^ 2 / 2 * M2) ≤ δ ^ 2 * (8 * θ ^ 3 * P.K * c) := by
    have e1 : x1 + x1 ^ 2 ≤ 2 * (δ * (4 * θ * P.K)) := by
      have : x1 ^ 2 ≤ x1 := by nlinarith
      linarith
    have e2 : θ ^ 2 / 2 * M2 ≤ θ ^ 2 / 2 * (δ * 2 * c) :=
      mul_le_mul_of_nonneg_left hM2c (by positivity)
    refine (mul_le_mul e1 e2 (mul_nonneg (by positivity) hM20) (by positivity)).trans
      (le_of_eq ?_)
    ring
  unfold K1
  nlinarith

/-! ### Joint loads -/

/-- The bound on the total rate of the events meeting two routes. -/
noncomputable def A2 (P : Setup I ρ) (G H : I) : ℝ :=
  P.L * ((P.s G ∩ P.s H).card : ℝ)
    + ∑ a ∈ P.s G, ∑ b ∈ P.s H, if a = b then 0 else P.B a b

/-- The sum of `A2` over the pairs of entries of a list of routes. -/
noncomputable def Astar (P : Setup I ρ) : List I → ℝ
  | [] => 0
  | E :: l => Astar P l + (l.map (P.A2 E)).sum

theorem A2_nonneg (h : P.Base) (G H : I) : 0 ≤ P.A2 G H := by
  have := h.one_le_L
  refine add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    (sum_nonneg fun a _ => sum_nonneg fun b _ => ?_)
  split
  · exact le_rfl
  · exact (B_pos h a b).le

theorem Astar_nonneg (h : P.Base) (l : List I) : 0 ≤ P.Astar l := by
  induction l with
  | nil => exact le_rfl
  | cons E l ih =>
    refine add_nonneg ih (List.sum_nonneg fun z hz => ?_)
    obtain ⟨G, _, rfl⟩ := List.mem_map.1 hz
    exact A2_nonneg h E G

/-- The events meeting two routes have total rate at most `A2`. -/
theorem meet_rate_le (_h : P.Base) {w : I → ℝ} (hw : P.Good w) (G H : I) :
    (∑ y, if ¬ Disjoint (P.sup (some y)) (P.s G) ∧ ¬ Disjoint (P.sup (some y)) (P.s H)
      then P.rate w y else 0) ≤ P.A2 G H := by
  have hpt : ∀ y, (if ¬ Disjoint (P.sup (some y)) (P.s G) ∧ ¬ Disjoint (P.sup (some y)) (P.s H)
      then P.rate w y else 0)
      ≤ (∑ a ∈ P.s G ∩ P.s H, if a ∈ P.sup (some y) then P.rate w y else 0)
        + ∑ a ∈ P.s G, ∑ b ∈ P.s H,
          if a ≠ b ∧ a ∈ P.sup (some y) ∧ b ∈ P.sup (some y) then P.rate w y else 0 := by
    intro y
    have hr := rate_nonneg hw y
    have hn1 : ∀ a : ρ, 0 ≤ (if a ∈ P.sup (some y) then P.rate w y else 0) := by
      intro a; split <;> simp [hr]
    have hn2 : ∀ a b : ρ, 0 ≤ (if a ≠ b ∧ a ∈ P.sup (some y) ∧ b ∈ P.sup (some y)
        then P.rate w y else 0) := by
      intro a b; split <;> simp [hr]
    have s1 : 0 ≤ ∑ a ∈ P.s G ∩ P.s H, if a ∈ P.sup (some y) then P.rate w y else 0 :=
      sum_nonneg fun a _ => hn1 a
    have s2 : 0 ≤ ∑ a ∈ P.s G, ∑ b ∈ P.s H,
        if a ≠ b ∧ a ∈ P.sup (some y) ∧ b ∈ P.sup (some y) then P.rate w y else 0 :=
      sum_nonneg fun a _ => sum_nonneg fun b _ => hn2 a b
    split
    swap
    · exact add_nonneg s1 s2
    rename_i hm
    obtain ⟨a, ha, haG⟩ := not_disjoint_iff.1 hm.1
    obtain ⟨b, hb, hbH⟩ := not_disjoint_iff.1 hm.2
    by_cases hab : a = b
    · subst hab
      refine le_add_of_le_of_nonneg ?_ s2
      refine le_trans (le_of_eq (ite_eq_left ha).symm)
        (single_le_sum (f := fun a => if a ∈ P.sup (some y) then P.rate w y else 0)
          (fun c _ => hn1 c) (mem_inter.2 ⟨haG, hbH⟩))
    · refine le_add_of_nonneg_of_le s1 ?_
      refine le_trans ?_ (single_le_sum (f := fun a => ∑ b ∈ P.s H,
        if a ≠ b ∧ a ∈ P.sup (some y) ∧ b ∈ P.sup (some y) then P.rate w y else 0)
          (fun c _ => sum_nonneg fun b _ => hn2 c b) haG)
      refine le_trans ?_ (single_le_sum (f := fun b =>
        if a ≠ b ∧ a ∈ P.sup (some y) ∧ b ∈ P.sup (some y) then P.rate w y else 0)
          (fun c _ => hn2 a c) hbH)
      exact le_of_eq (ite_eq_left ⟨hab, ha, hb⟩).symm
  refine (sum_le_sum fun y _ => hpt y).trans ?_
  rw [sum_add_distrib, A2]
  refine add_le_add ?_ ?_
  · rw [sum_comm, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun a _ => le_of_eq ?_
    rw [← R_singleton (P := P) w a, R]
    refine sum_congr rfl fun y _ => ?_
    simp [disjoint_singleton_right]
  · rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    rw [sum_comm]
    refine sum_le_sum fun b _ => ?_
    by_cases hab : a = b
    · simp [hab]
    rw [ite_eq_right hab]
    refine le_trans (le_of_eq ?_) (hw.le_B a b)
    rw [D2, ite_eq_right hab, Fintype.sum_sum_type]
    have h2 : (∑ c, if a ≠ b ∧ a ∈ P.sup (some (Sum.inr c : I ⊕ ρ)) ∧
        b ∈ P.sup (some (Sum.inr c : I ⊕ ρ)) then P.rate w (.inr c) else 0) = 0 := by
      refine sum_eq_zero fun c _ => ite_eq_right ?_
      rintro ⟨_, ha, hb⟩
      simp only [sup, mem_singleton] at ha hb
      exact hab (ha.trans hb.symm)
    rw [h2, add_zero]
    refine sum_congr rfl fun E _ => ?_
    simp [sup, hab, rate]

/-- The resources of a list of routes. -/
def supp (P : Setup I ρ) (l : List I) : Finset ρ := l.foldr (fun E U => P.s E ∪ U) ∅

theorem disjoint_supp (V : Finset ρ) (l : List I) :
    Disjoint V (P.supp l) ↔ ∀ E ∈ l, Disjoint V (P.s E) := by
  induction l with
  | nil => simp [supp]
  | cons E l ih =>
    have : P.supp (E :: l) = P.s E ∪ P.supp l := rfl
    rw [this, disjoint_union_right, ih, List.forall_mem_cons]

/-- Bonferroni's inequality for the rates. -/
theorem sum_R_le (h : P.Base) {w : I → ℝ} (hw : P.Good w) (l : List I) :
    (l.map fun E => P.R w (P.s E)).sum - P.Astar l ≤ P.R w (P.supp l) := by
  induction l with
  | nil => simp [supp, Astar, R]
  | cons E l ih =>
    have h1 : P.R w (P.s E) + P.R w (P.supp l) - (l.map (P.A2 E)).sum
        ≤ P.R w (P.supp (E :: l)) := by
      have h2 : ∀ y, (if Disjoint (P.sup (some y)) (P.s E) then 0 else P.rate w y)
          + (if Disjoint (P.sup (some y)) (P.supp l) then 0 else P.rate w y)
          - (l.map fun H => if ¬ Disjoint (P.sup (some y)) (P.s E) ∧
              ¬ Disjoint (P.sup (some y)) (P.s H) then P.rate w y else 0).sum
          ≤ if Disjoint (P.sup (some y)) (P.supp (E :: l)) then 0 else P.rate w y := by
        intro y
        have hr := rate_nonneg hw y
        have hc : P.supp (E :: l) = P.s E ∪ P.supp l := rfl
        rw [hc]
        simp only [disjoint_union_right]
        have hsum : 0 ≤ (l.map fun H => if ¬ Disjoint (P.sup (some y)) (P.s E) ∧
            ¬ Disjoint (P.sup (some y)) (P.s H) then P.rate w y else 0).sum := by
          refine List.sum_nonneg fun z hz => ?_
          obtain ⟨H, _, rfl⟩ := List.mem_map.1 hz
          split <;> simp [hr]
        by_cases hE : Disjoint (P.sup (some y)) (P.s E)
        · by_cases hl : Disjoint (P.sup (some y)) (P.supp l) <;> simp [hE, hl]
        have hEU : ¬ (Disjoint (P.sup (some y)) (P.s E) ∧ Disjoint (P.sup (some y)) (P.supp l)) :=
          fun h => hE h.1
        rw [ite_eq_right hE, ite_eq_right hEU]
        by_cases hl : Disjoint (P.sup (some y)) (P.supp l)
        · rw [ite_eq_left hl]
          linarith
        have h3 : P.rate w y ≤ (l.map fun H => if ¬ Disjoint (P.sup (some y)) (P.s E) ∧
            ¬ Disjoint (P.sup (some y)) (P.s H) then P.rate w y else 0).sum := by
          rw [disjoint_supp] at hl
          push Not at hl
          obtain ⟨H, hH, hd⟩ := hl
          refine List.single_le_sum (fun z hz => ?_) _ (List.mem_map.2 ⟨H, hH, ?_⟩)
          · obtain ⟨H, _, rfl⟩ := List.mem_map.1 hz
            split <;> simp [hr]
          · exact ite_eq_left ⟨hE, hd⟩
        rw [ite_eq_right hl]
        linarith
      have h4 : (∑ y, (l.map fun H => if ¬ Disjoint (P.sup (some y)) (P.s E) ∧
          ¬ Disjoint (P.sup (some y)) (P.s H) then P.rate w y else 0).sum)
          ≤ (l.map (P.A2 E)).sum := by
        have h5 : ∀ l' : List I, (∑ y, (l'.map fun H => if ¬ Disjoint (P.sup (some y)) (P.s E) ∧
            ¬ Disjoint (P.sup (some y)) (P.s H) then P.rate w y else 0).sum)
            ≤ (l'.map (P.A2 E)).sum := by
          intro l'
          induction l' with
          | nil => simp
          | cons H l' ih' =>
            simp only [List.map_cons, List.sum_cons, sum_add_distrib]
            exact add_le_add (meet_rate_le h hw E H) ih'
        exact h5 l
      have h6 := sum_le_sum (s := univ) fun y _ => h2 y
      rw [sum_sub_distrib, sum_add_distrib] at h6
      simp only [R]
      linarith
    simp only [List.map_cons, List.sum_cons, Astar]
    linarith

theorem sum_pr_disjoint' (δ : ℝ) (V : Finset ρ) (w : I → ℝ) :
    ∑ Y, (if Disjoint (P.sup Y) V then P.pr δ w Y else 0) = 1 - δ * P.R w V := by
  have h1 : ∑ Y, P.pr δ w Y
      - ∑ Y, (if Disjoint (P.sup Y) V then P.pr δ w Y else 0) = δ * P.R w V := by
    rw [← sum_sub_distrib, Fintype.sum_option, R, mul_sum]
    have : P.sup none = ∅ := rfl
    rw [this, ite_eq_left (disjoint_empty_left _), sub_self, zero_add]
    refine sum_congr rfl fun y _ => ?_
    split <;> simp [pr]
  rw [sum_pr] at h1
  linarith

/-- The error constant in the drift of the joint moment. -/
noncomputable def K2 (P : Setup I ρ) (p : ℕ) : ℝ := 2 * (p + 1) * P.K ^ 2

theorem inv_one_sub_le {z : ℝ} (_hz : 0 ≤ z) (hz2 : z ≤ 1 / 2) :
    (1 - z)⁻¹ ≤ Real.exp (z + 2 * z ^ 2) := by
  have h1 : (1 - z)⁻¹ ≤ 1 + (z + 2 * z ^ 2) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg z) (by linarith : (0 : ℝ) ≤ 1 - 2 * z)]
  refine h1.trans ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

/-- Drift of a product of `p` weights in the modified law. -/
theorem drift_prod (h : P.Base) {δ : ℝ} (hδ : Small (P := P) δ) {w : I → ℝ} (hw : P.Good w)
    (F : I) {p : ℕ} (f : Fin p → I) :
    ∑ Y, P.q δ F w Y * ∏ i, P.upd δ w Y (f i)
      ≤ Real.exp (δ * P.Astar (List.ofFn f ++ [F]) + δ ^ 2 * P.K2 p) * ∏ i, w (f i) := by
  set l := List.ofFn f ++ [F] with hl
  have hpos : ∀ E, 0 < 1 - δ * P.R w (P.s E) := by
    intro E
    have := hδ.δR h hw (P.s E); linarith
  set c : ℝ := ∏ i, (w (f i) * ((1 - δ * P.L) / (1 - δ * P.R w (P.s (f i))))) with hc
  have hmem : ∀ E, E ∈ l ↔ (∃ i, f i = E) ∨ E = F := by
    intro E
    simp [hl, List.mem_ofFn]
  have h1 : ∀ Y, P.q δ F w Y * ∏ i, P.upd δ w Y (f i)
      = c / (1 - δ * P.R w (P.s F)) * (if Disjoint (P.sup Y) (P.supp l) then P.pr δ w Y else 0) := by
    intro Y
    by_cases hd : Disjoint (P.sup Y) (P.supp l)
    · rw [ite_eq_left hd]
      rw [disjoint_supp] at hd
      have hF : Disjoint (P.sup Y) (P.s F) := hd F ((hmem F).2 (Or.inr rfl))
      have : ∏ i, P.upd δ w Y (f i) = c := by
        refine prod_congr rfl fun i _ => ?_
        exact ite_eq_left (hd (f i) ((hmem _).2 (Or.inl ⟨i, rfl⟩)))
      rw [this, q, ite_eq_left hF]
      ring
    · rw [ite_eq_right hd, mul_zero]
      rw [disjoint_supp] at hd
      push Not at hd
      obtain ⟨E, hE, hdE⟩ := hd
      rcases (hmem E).1 hE with ⟨i, rfl⟩ | rfl
      · have : ∏ i, P.upd δ w Y (f i) = 0 :=
          prod_eq_zero (mem_univ i) (ite_eq_right hdE)
        rw [this, mul_zero]
      · rw [q, ite_eq_right hdE, zero_mul]
  rw [sum_congr rfl fun Y _ => h1 Y, ← mul_sum, sum_pr_disjoint']
  have h2 : c = (∏ i, w (f i)) * (1 - δ * P.L) ^ p * ∏ i, (1 - δ * P.R w (P.s (f i)))⁻¹ := by
    have h3 : (1 - δ * P.L) ^ p = ∏ _i : Fin p, (1 - δ * P.L) := by simp
    rw [hc, h3, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]
    ring
  have hRK : ∀ E, δ * P.R w (P.s E) ≤ 1 / 2 := fun E => hδ.δR h hw _
  have hR0 : ∀ E, 0 ≤ δ * P.R w (P.s E) := fun E => mul_nonneg hδ.pos.le (R_nonneg hw _)
  have hinv : ∀ E, (1 - δ * P.R w (P.s E))⁻¹
      ≤ Real.exp (δ * P.R w (P.s E) + 2 * δ ^ 2 * P.K ^ 2) := by
    intro E
    refine (inv_one_sub_le (hR0 E) (hRK E)).trans (Real.exp_le_exp.2 ?_)
    have h4 : (δ * P.R w (P.s E)) ^ 2 ≤ (δ * P.K) ^ 2 :=
      pow_le_pow_left₀ (hR0 E) (mul_le_mul_of_nonneg_left (R_le_K h hw _) hδ.pos.le) 2
    nlinarith
  have hδL := hδ.δL h
  have hL0 : 0 ≤ 1 - δ * P.L := by linarith
  have hpowL : (1 - δ * P.L) ^ p ≤ Real.exp (-(p * (δ * P.L))) := by
    have : 1 - δ * P.L ≤ Real.exp (-(δ * P.L)) := by
      have := Real.add_one_le_exp (-(δ * P.L))
      linarith
    refine (pow_le_pow_left₀ hL0 this p).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    ring_nf
  have hRU : 1 - δ * P.R w (P.supp l) ≤ Real.exp (-(δ * P.R w (P.supp l))) := by
    have := Real.add_one_le_exp (-(δ * P.R w (P.supp l)))
    linarith
  have hRUpos : 0 ≤ 1 - δ * P.R w (P.supp l) := by
    have := hδ.δR h hw (P.supp l); linarith
  have hprod : (∏ i, (1 - δ * P.R w (P.s (f i)))⁻¹) * (1 - δ * P.R w (P.s F))⁻¹
      ≤ Real.exp ((∑ i, (δ * P.R w (P.s (f i)) + 2 * δ ^ 2 * P.K ^ 2))
        + (δ * P.R w (P.s F) + 2 * δ ^ 2 * P.K ^ 2)) := by
    rw [Real.exp_add, Real.exp_sum]
    refine mul_le_mul (prod_le_prod₀ (fun i _ => ?_) fun i _ => hinv _) (hinv F) ?_ ?_
    · exact inv_nonneg.2 (hpos _).le
    · exact inv_nonneg.2 (hpos F).le
    · exact prod_nonneg fun i _ => (Real.exp_pos _).le
  have hB := sum_R_le h hw l
  have hsum : (l.map fun E => P.R w (P.s E)).sum
      = (∑ i, P.R w (P.s (f i))) + P.R w (P.s F) := by
    rw [hl, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn]
    simp
  have htot : (1 - δ * P.L) ^ p *
      ((∏ i, (1 - δ * P.R w (P.s (f i)))⁻¹) * (1 - δ * P.R w (P.s F))⁻¹)
      * (1 - δ * P.R w (P.supp l))
      ≤ Real.exp (δ * P.Astar l + δ ^ 2 * P.K2 p) := by
    have e1 : 0 ≤ (∏ i, (1 - δ * P.R w (P.s (f i)))⁻¹) * (1 - δ * P.R w (P.s F))⁻¹ :=
      mul_nonneg (prod_nonneg fun i _ => inv_nonneg.2 (hpos _).le) (inv_nonneg.2 (hpos F).le)
    refine (mul_le_mul (mul_le_mul hpowL hprod e1 (Real.exp_pos _).le) hRU hRUpos
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, K2]
    have h5 := mul_le_mul_of_nonneg_left hB hδ.pos.le
    rw [hsum] at h5
    have h6 : (0 : ℝ) ≤ p * (δ * P.L) := by
      have := h.one_le_L
      have := hδ.pos
      positivity
    nlinarith
  have hfinal : c / (1 - δ * P.R w (P.s F)) * (1 - δ * P.R w (P.supp l))
      = ((1 - δ * P.L) ^ p *
        ((∏ i, (1 - δ * P.R w (P.s (f i)))⁻¹) * (1 - δ * P.R w (P.s F))⁻¹)
        * (1 - δ * P.R w (P.supp l))) * ∏ i, w (f i) := by
    rw [h2, div_eq_mul_inv]
    ring
  rw [hfinal]
  exact mul_le_mul_of_nonneg_right htot (prod_nonneg fun i _ => hw.nonneg _)

end SzymanskiRouting.Setup
