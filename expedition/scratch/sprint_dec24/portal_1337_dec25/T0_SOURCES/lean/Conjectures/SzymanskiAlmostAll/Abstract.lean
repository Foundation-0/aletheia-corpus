import Conjectures.SzymanskiAlmostAll.Drift

/-!
# The abstract almost-all packing theorem

Three estimates on a fractional assignment of routes imply that a distribution on
disjoint families contains every route `E` with probability at least
`w0 E * (1 - 3 n ^ (-γ))`.
-/

namespace SzymanskiRouting.Setup

open Finset

variable {I ρ : Type*} [Fintype I] [Fintype ρ] [DecidableEq I] [DecidableEq ρ]
variable {P : Setup I ρ}

/-- The three estimates of section 1 of the written proof. -/
structure Hyp (P : Setup I ρ) (Ch Cm : ℝ) : Prop extends P.Base where
  size : ∀ E, ((P.s E).card : ℝ) ≤ 2 * P.x
  h_le : ∀ (F : I) (a : ρ), ∑ b ∈ P.s F, P.d a b ≤ Ch / P.x
  moment : ∀ (a : ρ) (U : Finset ρ), (U.card : ℝ) ≤ 200 * P.x ^ 5 →
    (∑ E, if a ∈ P.s E then P.w0 E * P.x ^ (((P.s E ∩ U).card : ℝ) / 200) else 0)
      ≤ Cm * P.x ^ (17 / 100 : ℝ)

/-- The finitely many lower bounds on `n` used in the proof. -/
structure Large (Ch Cm x : ℝ) : Prop where
  one_le : 1 ≤ x
  log_ge : 200 ≤ Real.log x
  barrier : (Ch + 2) * x ^ (-(4 / 5) : ℝ) ≤ 1
  six : 6 / x ≤ 1
  tail : 8000 * (γ * Real.log x + 1) / x ≤ 1 / 2
  drift : (γ * Real.log x + 1) *
    (2 * ((8 * (34 + Cm) * (Ch + 2) + 64 + 16 + 2 * (Ch + 2) + 2 * (34 + Cm) * (Ch + 2))
      * x ^ (-(1 / 10) : ℝ))) ≤ 1
  small1 : 2 * x * Real.exp (2 - x ^ (1 / 4 - γ)) ≤ x ^ (-γ) / 2
  small2 : 4 * x ^ 2 * (Real.exp 1 * (Cm * Real.exp 1) ^ (4 / 5 : ℝ) * x ^ (-(37 / 10) : ℝ))
    ≤ x ^ (-γ) / 2

section Estimates

variable {Ch Cm : ℝ}

theorem sum_D2_eq (w : I → ℝ) (a : ρ) :
    ∑ b, P.D2 w a b = ∑ E, if a ∈ P.s E then w E * (((P.s E).card : ℝ) - 1) else 0 := by
  have h1 : ∀ b, P.D2 w a b
      = ∑ E, if a ∈ P.s E then (if b ∈ (P.s E).erase a then w E else 0) else 0 := by
    intro b
    unfold D2
    split
    · rename_i hab
      subst hab
      simp
    · rename_i hab
      refine sum_congr rfl fun E _ => ?_
      by_cases ha : a ∈ P.s E
      · simp [ha, Ne.symm hab]
      · simp [ha]
  rw [sum_congr rfl fun b _ => h1 b, sum_comm]
  refine sum_congr rfl fun E _ => ?_
  split
  · rename_i ha
    rw [sum_ite_mem, univ_inter, sum_const, card_erase_of_mem ha, nsmul_eq_mul, mul_comm,
      Nat.cast_sub (card_pos.2 ⟨a, ha⟩)]
    simp
  · simp

theorem sum_D2_le (H : P.Hyp Ch Cm) {w : I → ℝ} (hw : ∀ E, 0 ≤ w E) (a : ρ) :
    ∑ b, P.D2 w a b ≤ 2 * P.x * P.D w a := by
  rw [sum_D2_eq, D, mul_sum]
  refine sum_le_sum fun E _ => ?_
  split
  · have := mul_le_mul_of_nonneg_left (H.size E) (hw E)
    nlinarith [hw E]
  · simp

theorem sum_d_le (H : P.Hyp Ch Cm) (a : ρ) : ∑ b, P.d a b ≤ 2 * P.x := by
  refine (sum_D2_le H H.w0_nonneg a).trans ?_
  have := mul_le_mul_of_nonneg_left (H.load a)
    (by have := H.toBase.x_pos; positivity : 0 ≤ 2 * P.x)
  linarith

theorem d_comm (a b : ρ) : P.d a b = P.d b a := by
  unfold d
  by_cases hab : a = b
  · subst hab; rfl
  · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
    simp only [and_comm]

theorem B_comm (a b : ρ) : P.B a b = P.B b a := by
  unfold B; rw [d_comm]

/-- Jensen's step: a polynomially large set of resources carries bounded joint load. -/
theorem sum_d_U_le (H : P.Hyp Ch Cm) (hL : Large Ch Cm P.x) (hCm : 0 ≤ Cm) (a : ρ)
    (U : Finset ρ) (hU : (U.card : ℝ) ≤ 200 * P.x ^ 5) :
    ∑ b ∈ U, P.d a b ≤ 34 + Cm := by
  have hx := H.toBase.x_pos
  have hlog := hL.log_ge
  have h1 : ∑ b ∈ U, P.d a b
      ≤ ∑ E, if a ∈ P.s E then P.w0 E * ((P.s E ∩ U).card : ℝ) else 0 := by
    have h2 : ∀ b ∈ U, P.d a b
        ≤ ∑ E, if a ∈ P.s E then (if b ∈ P.s E then P.w0 E else 0) else 0 := by
      intro b _
      unfold d
      split
      · exact sum_nonneg fun E _ => by
          split
          · split
            · exact H.w0_nonneg E
            · exact le_rfl
          · exact le_rfl
      · exact le_of_eq (sum_congr rfl fun E _ => by rw [ite_and])
    refine (sum_le_sum h2).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun E _ => ?_
    split
    · rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm, inter_comm]
    · simp
  set c : ℝ := 17 / 100 * Real.log P.x with hc
  have hc0 : 0 ≤ c := by positivity
  set k : ℝ := 200 / Real.log P.x with hk
  have hk0 : 0 ≤ k := by positivity
  have h3 : ∀ E, ((P.s E ∩ U).card : ℝ)
      ≤ k * (c + P.x ^ (-(17 / 100) : ℝ) * P.x ^ (((P.s E ∩ U).card : ℝ) / 200)) := by
    intro E
    set n : ℝ := ((P.s E ∩ U).card : ℝ) with hn
    set y : ℝ := n * Real.log P.x / 200 with hy
    have h4 : y ≤ c + Real.exp (y - c) := by
      have := Real.add_one_le_exp (y - c)
      linarith
    have h5 : P.x ^ (-(17 / 100) : ℝ) * P.x ^ (n / 200) = Real.exp (y - c) := by
      rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, ← Real.exp_add, hy, hc]
      ring_nf
    have h6 : n = k * y := by
      rw [hk, hy]
      field_simp
    rw [h5]
    refine h6.le.trans (mul_le_mul_of_nonneg_left h4 hk0)
  have h7 : (∑ E, if a ∈ P.s E then P.w0 E * ((P.s E ∩ U).card : ℝ) else 0)
      ≤ k * (c * P.D P.w0 a + P.x ^ (-(17 / 100) : ℝ) *
        ∑ E, if a ∈ P.s E then P.w0 E * P.x ^ (((P.s E ∩ U).card : ℝ) / 200) else 0) := by
    rw [D, mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun E _ => ?_
    split
    · refine (mul_le_mul_of_nonneg_left (h3 E) (H.w0_nonneg E)).trans (le_of_eq ?_)
      ring
    · simp
  have h8 : P.x ^ (-(17 / 100) : ℝ) *
      (∑ E, if a ∈ P.s E then P.w0 E * P.x ^ (((P.s E ∩ U).card : ℝ) / 200) else 0) ≤ Cm := by
    refine (mul_le_mul_of_nonneg_left (H.moment a U hU) (Real.rpow_nonneg hx.le _)).trans
      (le_of_eq ?_)
    rw [mul_left_comm, ← Real.rpow_add hx]
    norm_num
  have h9 : k * (c + Cm) ≤ 34 + Cm := by
    have h10 : k * c = 34 := by
      rw [hk, hc]
      field_simp
      ring
    have h11 : k ≤ 1 := by
      rw [hk, div_le_one (by linarith)]
      exact hlog
    nlinarith
  refine h1.trans (h7.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hk0) h9))
  have := mul_le_mul_of_nonneg_left (H.load a) hc0
  linarith

/-- The pair barriers summed over one route. -/
theorem sum_B_le (H : P.Hyp Ch Cm) (G : I) (a : ρ) :
    ∑ b ∈ P.s G, P.B a b ≤ (Ch + 2) * P.x ^ (-(4 / 5) : ℝ) := by
  have hx := H.toBase.x_pos
  have h1 : ∑ b ∈ P.s G, P.B a b
      = P.x ^ (1 / 5 : ℝ) * ∑ b ∈ P.s G, P.d a b + (P.s G).card * P.x ^ (-3 : ℝ) := by
    simp only [B, sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
  have h2 : P.x ^ (1 / 5 : ℝ) * ∑ b ∈ P.s G, P.d a b ≤ Ch * P.x ^ (-(4 / 5) : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (H.h_le G a) (Real.rpow_nonneg hx.le _)).trans
      (le_of_eq ?_)
    have : P.x ^ (-(4 / 5) : ℝ) = P.x ^ (1 / 5 : ℝ) / P.x := by
      rw [show (-(4 / 5) : ℝ) = 1 / 5 - 1 by norm_num, Real.rpow_sub hx, Real.rpow_one]
    rw [this]; ring
  have h3 : ((P.s G).card : ℝ) * P.x ^ (-3 : ℝ) ≤ 2 * P.x ^ (-(4 / 5) : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (H.size G) (Real.rpow_nonneg hx.le _)).trans ?_
    have : P.x * P.x ^ (-3 : ℝ) = P.x ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = 1 + (-3) by norm_num, Real.rpow_add hx, Real.rpow_one]
    rw [mul_assoc, this]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le H.one_le (by norm_num)) zero_le_two
  rw [h1]
  nlinarith

/-- The constant of the drift estimates. -/
noncomputable def c8 (Ch Cm : ℝ) : ℝ :=
  8 * (34 + Cm) * (Ch + 2) + 64 + 16 + 2 * (Ch + 2) + 2 * (34 + Cm) * (Ch + 2)

/-- Estimates (8) of the written proof. -/
theorem S2_SF_le (H : P.Hyp Ch Cm) (hL : Large Ch Cm P.x) (hCh : 0 ≤ Ch) (hCm : 0 ≤ Cm)
    {w : I → ℝ} (hw : P.Good w) (F : I) (a : ρ) :
    P.S2 w a ≤ c8 Ch Cm * P.x ^ (-(3 / 5) : ℝ) ∧
      P.SF w a F ≤ c8 Ch Cm * P.x ^ (-(3 / 5) : ℝ) := by
  classical
  have hx := H.toBase.x_pos
  have hx1 := H.one_le
  have hL2 := H.toBase.L_le_two
  have hL1 := H.toBase.one_le_L
  set β : ℝ := (Ch + 2) * P.x ^ (-(4 / 5) : ℝ) with hβ
  have hβ0 : 0 ≤ β := mul_nonneg (by linarith) (Real.rpow_nonneg hx.le _)
  set J : Finset ρ := univ.filter fun b => b ≠ a ∧ P.x ^ (-3 : ℝ) ≤ P.x ^ (1 / 5 : ℝ) * P.d a b
    with hJ
  have hD2 : ∀ b, 0 ≤ P.D2 w a b := D2_nonneg hw.nonneg a
  have hDa : P.D w a ≤ 2 := (hw.le_L a).trans hL2
  have hsumD2 : ∑ b, P.D2 w a b ≤ 4 * P.x := by
    refine (sum_D2_le H hw.nonneg a).trans ?_
    have := mul_le_mul_of_nonneg_left hDa (by positivity : 0 ≤ 2 * P.x)
    linarith
  have hx3 : P.x ^ (-3 : ℝ) = (P.x ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
  have hJcard : (J.card : ℝ) ≤ 200 * P.x ^ 5 := by
    have h1 : (J.card : ℝ) * P.x ^ (-3 : ℝ) ≤ P.x ^ (1 / 5 : ℝ) * (2 * P.x) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum (g := fun b => P.x ^ (1 / 5 : ℝ) * P.d a b) fun b hb => ?_).trans ?_
      · exact (mem_filter.1 hb).2.2
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx.le _)
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ J)
        fun b _ _ => d_nonneg H.toBase a b).trans (sum_d_le H a)
    have h2 : P.x ^ (1 / 5 : ℝ) ≤ P.x := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 (show (1 / 5 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h3 : (J.card : ℝ) * P.x ^ (-3 : ℝ) ≤ 2 * P.x ^ 2 := by
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq (by ring)))
    rw [hx3, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h3
    have : (0 : ℝ) ≤ P.x ^ 5 := by positivity
    nlinarith
  have hJD2 : ∑ b ∈ J, P.D2 w a b ≤ 2 * P.x ^ (1 / 5 : ℝ) * (34 + Cm) := by
    have h1 : ∀ b ∈ J, P.D2 w a b ≤ 2 * P.x ^ (1 / 5 : ℝ) * P.d a b := by
      intro b hb
      have := (mem_filter.1 hb).2.2
      refine (hw.le_B a b).trans ?_
      unfold B; linarith
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_d_U_le H hL hCm a J hJcard)
      (mul_nonneg zero_le_two (Real.rpow_nonneg hx.le _))
  set u1 : I ⊕ ρ → ℝ := fun y => ∑ b ∈ J, if b ∈ P.sup (some y) then P.D2 w a b else 0 with hu1
  set u2 : I ⊕ ρ → ℝ := fun y => ∑ b ∈ P.sup (some y) \ J, P.D2 w a b with hu2
  have hu10 : ∀ y, 0 ≤ u1 y := fun y => sum_nonneg fun b _ => by split <;> simp [hD2]
  have hu20 : ∀ y, 0 ≤ u2 y := fun y => sum_nonneg fun b _ => hD2 b
  have hu12 : ∀ y, a ∉ P.sup (some y) → P.u w a y ≤ u1 y + u2 y := by
    intro y hy
    have h1 : P.u w a y ≤ ∑ b ∈ P.sup (some y), P.D2 w a b := by
      have h2 : ∀ b ∈ P.sup (some y), P.D2 w a b
          = ∑ E, if a ∈ P.s E ∧ b ∈ P.s E then w E else 0 := by
        intro b hb
        exact ite_eq_right fun h => hy (by rw [h]; exact hb)
      rw [sum_congr rfl h2, sum_comm, u]
      refine sum_le_sum fun E _ => ?_
      have hn : ∀ b, 0 ≤ (if a ∈ P.s E ∧ b ∈ P.s E then w E else 0) := by
        intro b; split <;> simp [hw.nonneg]
      split
      · rename_i hE
        obtain ⟨b, hb, hbE⟩ := not_disjoint_iff.1 hE.2
        refine le_trans (le_of_eq ?_) (single_le_sum (fun c _ => hn c) hb)
        rw [ite_eq_left ⟨hE.1, hbE⟩]
      · exact sum_nonneg fun c _ => hn c
    have h3 : (∑ b ∈ P.sup (some y), P.D2 w a b) = u1 y + u2 y := by
      rw [← sum_inter_add_sum_sdiff (P.sup (some y)) J (fun b => P.D2 w a b)]
      congr 1
      rw [hu1]
      simp only
      rw [sum_ite_mem, inter_comm]
    exact h1.trans h3.le
  have hsupc : ∀ y, ((P.sup (some y)).card : ℝ) ≤ 2 * P.x := by
    intro y
    cases y with
    | inl E => exact H.size E
    | inr b => simp only [sup, card_singleton, Nat.cast_one]; linarith
  have hu1β : ∀ y, u1 y ≤ β := by
    intro y
    have h1 : u1 y ≤ ∑ b ∈ J ∩ P.sup (some y), P.B a b := by
      rw [hu1]; simp only
      rw [sum_ite_mem]
      exact sum_le_sum fun b _ => hw.le_B a b
    cases y with
    | inl E =>
      refine h1.trans ((sum_le_sum_of_subset_of_nonneg inter_subset_right
        fun b _ _ => (B_pos H.toBase a b).le).trans (sum_B_le H E a))
    | inr c =>
      refine h1.trans ?_
      by_cases hc : c ∈ J
      · have h2 : J ∩ P.sup (some (.inr c) : Option (I ⊕ ρ)) = {c} := by
          simp [sup, inter_singleton_of_mem hc]
        rw [h2, sum_singleton]
        have h3 : 0 < P.d a c := by
          have := (mem_filter.1 hc).2.2
          have h4 : 0 < P.x ^ (-3 : ℝ) := Real.rpow_pos_of_pos hx _
          exact pos_of_mul_pos_right (h4.trans_le this) (Real.rpow_nonneg hx.le _)
        have h5 : ∃ G, c ∈ P.s G := by
          unfold d at h3
          split at h3
          · exact absurd h3 (lt_irrefl _)
          obtain ⟨G, _, hG⟩ := exists_ne_zero_of_sum_ne_zero h3.ne'
          split at hG
          · rename_i hm; exact ⟨G, hm.2⟩
          · exact absurd rfl hG
        obtain ⟨G, hG⟩ := h5
        exact (single_le_sum (f := fun b => P.B a b) (fun b _ => (B_pos H.toBase a b).le)
          hG).trans (sum_B_le H G a)
      · have h2 : J ∩ P.sup (some (.inr c) : Option (I ⊕ ρ)) = ∅ := by
          simp [sup, inter_singleton_of_notMem hc]
        rw [h2, sum_empty]
        exact hβ0
  have hu2x : ∀ y, a ∉ P.sup (some y) → u2 y ≤ 4 * (P.x ^ 2)⁻¹ := by
    intro y hy
    have h1 : ∀ b ∈ P.sup (some y) \ J, P.D2 w a b ≤ 2 * (P.x ^ 3)⁻¹ := by
      intro b hb
      obtain ⟨hbs, hbJ⟩ := mem_sdiff.1 hb
      have hba : b ≠ a := fun h => hy (by rw [← h]; exact hbs)
      have h2 : P.x ^ (1 / 5 : ℝ) * P.d a b < P.x ^ (-3 : ℝ) :=
        not_le.1 fun h => hbJ (mem_filter.2 ⟨mem_univ _, hba, h⟩)
      refine (hw.le_B a b).trans ?_
      rw [← hx3]
      unfold B; linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have h3 : ((P.sup (some y) \ J).card : ℝ) ≤ 2 * P.x :=
      le_trans (by exact_mod_cast card_le_card sdiff_subset) (hsupc y)
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  -- sums of `u1` and `u2` against the rates
  have hthrough : ∀ b : ρ, (∑ y, if b ∈ P.sup (some y) then P.rate w y else 0) = P.L := by
    intro b
    rw [← R_singleton (P := P) w b, R]
    refine sum_congr rfl fun y _ => ?_
    simp [disjoint_singleton_right]
  have hswap : ∀ (V : Finset ρ), (∑ y, P.rate w y * ∑ b ∈ V,
      if b ∈ P.sup (some y) then P.D2 w a b else 0) = ∑ b ∈ V, P.L * P.D2 w a b := by
    intro V
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← hthrough b, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    split <;> simp
  have hr1 : ∑ y, P.rate w y * u1 y ≤ 4 * (34 + Cm) * P.x ^ (1 / 5 : ℝ) := by
    rw [hu1, hswap, ← mul_sum]
    refine (mul_le_mul hL2 hJD2 (sum_nonneg fun b _ => hD2 b) zero_le_two).trans
      (le_of_eq (by ring))
  have hr2 : ∑ y, P.rate w y * u2 y ≤ 8 * P.x := by
    have h1 : ∀ y, P.rate w y * u2 y ≤ P.rate w y * ∑ b,
        if b ∈ P.sup (some y) then P.D2 w a b else 0 := by
      intro y
      refine mul_le_mul_of_nonneg_left ?_ (rate_nonneg hw y)
      rw [sum_ite_mem, univ_inter]
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun b _ _ => hD2 b
    refine (sum_le_sum fun y _ => h1 y).trans ?_
    rw [hswap, ← mul_sum]
    refine (mul_le_mul hL2 hsumD2 (sum_nonneg fun b _ => hD2 b) zero_le_two).trans
      (le_of_eq (by ring))
  have hpow1 : β * P.x ^ (1 / 5 : ℝ) = (Ch + 2) * P.x ^ (-(3 / 5) : ℝ) := by
    rw [hβ, mul_assoc, ← Real.rpow_add hx]
    norm_num
  have hinv : P.x⁻¹ ≤ P.x ^ (-(3 / 5) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hβ35 : β ≤ (Ch + 2) * P.x ^ (-(3 / 5) : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
      (by linarith)
  have ht0 : 0 ≤ P.x ^ (-(3 / 5) : ℝ) := Real.rpow_nonneg hx.le _
  constructor
  · have h1 : P.S2 w a ≤ ∑ y, (2 * β * (P.rate w y * u1 y)
        + 2 * (4 * (P.x ^ 2)⁻¹) * (P.rate w y * u2 y)) := by
      refine sum_le_sum fun y _ => ?_
      have hr := rate_nonneg hw y
      split
      · exact add_nonneg (mul_nonneg (by positivity) (mul_nonneg hr (hu10 y)))
          (mul_nonneg (by positivity) (mul_nonneg hr (hu20 y)))
      rename_i hy
      have h2 := hu12 y hy
      have h3 := pow_le_pow_left₀ (u_nonneg hw.nonneg a y) h2 2
      have h4 : (u1 y + u2 y) ^ 2 ≤ 2 * β * u1 y + 2 * (4 * (P.x ^ 2)⁻¹) * u2 y := by
        have h5 := mul_le_mul_of_nonneg_right (hu1β y) (hu10 y)
        have h6 := mul_le_mul_of_nonneg_right (hu2x y hy) (hu20 y)
        nlinarith [sq_nonneg (u1 y - u2 y)]
      refine (mul_le_mul_of_nonneg_left (h3.trans h4) hr).trans (le_of_eq (by ring))
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ 2 * β)
    have h3 := mul_le_mul_of_nonneg_left hr2
      (by positivity : 0 ≤ 2 * (4 * (P.x ^ 2)⁻¹))
    have h4 : 2 * (4 * (P.x ^ 2)⁻¹) * (8 * P.x) = 64 * P.x⁻¹ := by
      field_simp
      ring
    have h5 : 2 * β * (4 * (34 + Cm) * P.x ^ (1 / 5 : ℝ))
        = 8 * (34 + Cm) * ((Ch + 2) * P.x ^ (-(3 / 5) : ℝ)) := by
      rw [← hpow1]; ring
    have h6 : (8 * (34 + Cm) * (Ch + 2) + 64) * P.x ^ (-(3 / 5) : ℝ)
        ≤ c8 Ch Cm * P.x ^ (-(3 / 5) : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ ht0
      unfold c8
      have : 0 ≤ 2 * (34 + Cm) * (Ch + 2) := by
        have : 0 ≤ 34 + Cm := by linarith
        have : 0 ≤ Ch + 2 := by linarith
        positivity
      linarith
    linarith
  · have h1 : P.SF w a F ≤ (∑ y, if Disjoint (P.sup (some y)) (P.s F) then 0
          else P.rate w y * u1 y)
        + ∑ y, (if Disjoint (P.sup (some y)) (P.s F) then 0 else P.rate w y)
          * (4 * (P.x ^ 2)⁻¹) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      have hr := rate_nonneg hw y
      by_cases hd : Disjoint (P.sup (some y)) (P.s F)
      · simp [hd]
      by_cases hy : a ∈ P.sup (some y)
      · rw [ite_eq_left (Or.inl hy), ite_eq_right hd, ite_eq_right hd]
        exact add_nonneg (mul_nonneg hr (hu10 y)) (mul_nonneg hr (by positivity))
      rw [ite_eq_right (by tauto), ite_eq_right hd, ite_eq_right hd, ← mul_add]
      refine mul_le_mul_of_nonneg_left ((hu12 y hy).trans ?_) hr
      linarith [hu2x y hy]
    have h2 : (∑ y, (if Disjoint (P.sup (some y)) (P.s F) then 0 else P.rate w y)
        * (4 * (P.x ^ 2)⁻¹)) ≤ 16 * P.x⁻¹ := by
      rw [← sum_mul]
      have h3 : P.R w (P.s F) ≤ 4 * P.x := by
        refine (R_le_card hw _).trans ?_
        refine (mul_le_mul (H.size F) hL2 (by linarith) (by positivity)).trans
          (le_of_eq (by ring))
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    have h4 : (∑ y, if Disjoint (P.sup (some y)) (P.s F) then 0 else P.rate w y * u1 y)
        = ∑ b ∈ J, P.D2 w a b * ∑ y, (if b ∈ P.sup (some y) ∧
          ¬ Disjoint (P.sup (some y)) (P.s F) then P.rate w y else 0) := by
      have h5 : ∀ y, (if Disjoint (P.sup (some y)) (P.s F) then 0 else P.rate w y * u1 y)
          = ∑ b ∈ J, P.D2 w a b * (if b ∈ P.sup (some y) ∧
            ¬ Disjoint (P.sup (some y)) (P.s F) then P.rate w y else 0) := by
        intro y
        split
        · rename_i hd
          exact (sum_eq_zero fun b _ => by simp [hd]).symm
        · rename_i hd
          rw [hu1]; simp only
          rw [mul_sum]
          refine sum_congr rfl fun b _ => ?_
          by_cases hb : b ∈ P.sup (some y) <;> simp [hb, hd, mul_comm]
      rw [sum_congr rfl fun y _ => h5 y, sum_comm]
      exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
    have hrate : ∀ b, (∑ y, if b ∈ P.sup (some y) ∧ ¬ Disjoint (P.sup (some y)) (P.s F)
        then P.rate w y else 0) ≤ (if b ∈ P.s F then P.L else 0) + β := by
      intro b
      split
      · have h5 : (∑ y, if b ∈ P.sup (some y) ∧ ¬ Disjoint (P.sup (some y)) (P.s F)
            then P.rate w y else 0) ≤ P.L := by
          rw [← hthrough b]
          refine sum_le_sum fun y _ => ?_
          by_cases hb : b ∈ P.sup (some y)
          · rw [ite_eq_left hb]
            split
            · exact le_rfl
            · exact rate_nonneg hw y
          · simp [hb]
        linarith
      rename_i hbF
      rw [zero_add]
      have h5 : (∑ y, if b ∈ P.sup (some y) ∧ ¬ Disjoint (P.sup (some y)) (P.s F)
          then P.rate w y else 0) ≤ ∑ z ∈ P.s F, P.D2 w b z := by
        have h6 : ∀ z ∈ P.s F, P.D2 w b z
            = ∑ E, if b ∈ P.s E ∧ z ∈ P.s E then w E else 0 := by
          intro z hz
          exact ite_eq_right fun h => hbF (by rw [h]; exact hz)
        rw [sum_congr rfl h6, sum_comm, Fintype.sum_sum_type]
        have h7 : (∑ c, if b ∈ P.sup (some (Sum.inr c : I ⊕ ρ)) ∧
            ¬ Disjoint (P.sup (some (Sum.inr c : I ⊕ ρ))) (P.s F) then P.rate w (.inr c) else 0)
            = 0 := by
          refine sum_eq_zero fun c _ => ite_eq_right ?_
          rintro ⟨h8, h9⟩
          simp only [sup, mem_singleton, disjoint_singleton_left, not_not] at h8 h9
          exact hbF (h8 ▸ h9)
        rw [h7, add_zero]
        refine sum_le_sum fun E _ => ?_
        have hn : ∀ z, 0 ≤ (if b ∈ P.s E ∧ z ∈ P.s E then w E else 0) := by
          intro z; split <;> simp [hw.nonneg]
        split
        · rename_i hE
          obtain ⟨z, hzE, hzF⟩ := not_disjoint_iff.1 hE.2
          refine le_trans (le_of_eq ?_) (single_le_sum (fun c _ => hn c) hzF)
          exact (ite_eq_left ⟨hE.1, hzE⟩).symm
        · exact sum_nonneg fun c _ => hn c
      exact h5.trans ((sum_le_sum fun z _ => hw.le_B b z).trans (sum_B_le H F b))
    have h5 : (∑ b ∈ J, P.D2 w a b * ∑ y, (if b ∈ P.sup (some y) ∧
          ¬ Disjoint (P.sup (some y)) (P.s F) then P.rate w y else 0))
        ≤ 2 * β + 2 * P.x ^ (1 / 5 : ℝ) * (34 + Cm) * β := by
      refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hrate b) (hD2 b)).trans ?_
      rw [sum_congr rfl fun b _ => mul_add _ _ _, sum_add_distrib, ← sum_mul]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right hJD2 hβ0)
      have h6 : (∑ b ∈ J, P.D2 w a b * (if b ∈ P.s F then P.L else 0))
          = (∑ b ∈ J ∩ P.s F, P.D2 w a b) * P.L := by
        rw [sum_mul, ← sum_ite_mem]
        refine sum_congr rfl fun b _ => ?_
        split <;> simp
      rw [h6, mul_comm]
      refine mul_le_mul hL2 ?_ (sum_nonneg fun b _ => hD2 b) zero_le_two
      exact (sum_le_sum_of_subset_of_nonneg inter_subset_right
        fun b _ _ => hD2 b).trans ((sum_le_sum fun b _ => hw.le_B a b).trans (sum_B_le H F a))
    have h6 : 2 * P.x ^ (1 / 5 : ℝ) * (34 + Cm) * β
        = 2 * (34 + Cm) * ((Ch + 2) * P.x ^ (-(3 / 5) : ℝ)) := by
      rw [← hpow1]; ring
    have h7 : (16 + 2 * (Ch + 2) + 2 * (34 + Cm) * (Ch + 2)) * P.x ^ (-(3 / 5) : ℝ)
        ≤ c8 Ch Cm * P.x ^ (-(3 / 5) : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ ht0
      unfold c8
      have : 0 ≤ 8 * (34 + Cm) * (Ch + 2) := by
        have : 0 ≤ 34 + Cm := by linarith
        have : 0 ≤ Ch + 2 := by linarith
        positivity
      linarith
    rw [h4] at h1
    linarith

/-! ### The initial joint moment -/

/-- The resources of `G` together with those carrying a visible joint load with it. -/
noncomputable def UG (P : Setup I ρ) (G : I) : Finset ρ :=
  P.s G ∪ univ.filter fun b => P.x ^ (-3 : ℝ) < ∑ c ∈ P.s G, P.d b c

theorem card_UG_le (H : P.Hyp Ch Cm) (G : I) : ((P.UG G).card : ℝ) ≤ 6 * P.x ^ 5 := by
  have hx := H.toBase.x_pos
  have hx1 := H.one_le
  set V := univ.filter fun b => P.x ^ (-3 : ℝ) < ∑ c ∈ P.s G, P.d b c with hV
  have h1 : (V.card : ℝ) * P.x ^ (-3 : ℝ) ≤ 4 * P.x ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (g := fun b => ∑ c ∈ P.s G, P.d b c)
      fun b hb => (mem_filter.1 hb).2.le).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ V) fun b _ _ =>
      sum_nonneg fun c _ => d_nonneg H.toBase b c).trans ?_
    rw [sum_comm]
    have h2 : ∀ c, ∑ b, P.d b c ≤ 2 * P.x := by
      intro c
      simp only [d_comm _ c]
      exact sum_d_le H c
    refine (sum_le_sum fun c _ => h2 c).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (H.size G) (by positivity)).trans (le_of_eq (by ring))
  have h3 : P.x ^ (-3 : ℝ) = (P.x ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
  rw [h3, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1
  have h4 : ((P.UG G).card : ℝ) ≤ (P.s G).card + V.card := by
    exact_mod_cast card_union_le _ _
  have h5 := H.size G
  have h6 : P.x ≤ P.x ^ 5 := by
    have := pow_le_pow_right₀ hx1 (show 1 ≤ 5 by norm_num)
    rwa [pow_one] at this
  nlinarith

/-- Estimate (10) of the written proof. -/
theorem A2_le (H : P.Hyp Ch Cm) (hL : Large Ch Cm P.x) (_hCh : 0 ≤ Ch) (G E : I) :
    P.A2 G E ≤ 3 * ((P.s E ∩ P.UG G).card : ℝ) + 6 / P.x := by
  have hx := H.toBase.x_pos
  have hx1 := H.one_le
  have hL2 := H.toBase.L_le_two
  have hL1 := H.toBase.one_le_L
  have h1 : P.A2 G E ≤ P.L * ((P.s G ∩ P.s E).card : ℝ) + ∑ b ∈ P.s E, ∑ a ∈ P.s G, P.B b a := by
    unfold A2
    rw [sum_comm]
    refine add_le_add le_rfl (sum_le_sum fun b _ => sum_le_sum fun a _ => ?_)
    split
    · exact (B_pos H.toBase b a).le
    · rw [B_comm]
  have h2 : ((P.s G ∩ P.s E).card : ℝ) ≤ (P.s E ∩ P.UG G).card := by
    have : P.s G ∩ P.s E ⊆ P.s E ∩ P.UG G := by
      rw [inter_comm]
      exact inter_subset_inter le_rfl subset_union_left
    exact_mod_cast card_le_card this
  have hterm : ∀ b ∈ P.s E, ∑ a ∈ P.s G, P.B b a
      ≤ (if b ∈ P.UG G then 1 else 0) + 3 * (P.x ^ 2)⁻¹ := by
    intro b _
    split
    · have := (sum_B_le H G b).trans hL.barrier
      have : (0 : ℝ) ≤ 3 * (P.x ^ 2)⁻¹ := by positivity
      linarith
    · rename_i hb
      have h3 : ∑ c ∈ P.s G, P.d b c ≤ P.x ^ (-3 : ℝ) := by
        refine not_lt.1 fun h => hb (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))
      have h4 : ∑ a ∈ P.s G, P.B b a
          = P.x ^ (1 / 5 : ℝ) * ∑ c ∈ P.s G, P.d b c + (P.s G).card * P.x ^ (-3 : ℝ) := by
        simp only [B, sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
      have h5 : P.x ^ (1 / 5 : ℝ) * ∑ c ∈ P.s G, P.d b c ≤ (P.x ^ 2)⁻¹ := by
        refine (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hx.le _)).trans ?_
        rw [← Real.rpow_add hx]
        have : (P.x ^ 2)⁻¹ = P.x ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
            Real.rpow_natCast]
        rw [this]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h6 : ((P.s G).card : ℝ) * P.x ^ (-3 : ℝ) ≤ 2 * (P.x ^ 2)⁻¹ := by
        have : P.x ^ (-3 : ℝ) = (P.x ^ 3)⁻¹ := by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le,
            Real.rpow_natCast]
        rw [this]
        refine (mul_le_mul_of_nonneg_right (H.size G) (by positivity)).trans (le_of_eq ?_)
        field_simp
      rw [h4]
      linarith
  have h7 := sum_le_sum hterm
  rw [sum_add_distrib, sum_ite_mem, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one] at h7
  have h8 : ((P.s E).card : ℝ) * (3 * (P.x ^ 2)⁻¹) ≤ 6 / P.x := by
    refine (mul_le_mul_of_nonneg_right (H.size E) (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have h9 : P.L * ((P.s G ∩ P.s E).card : ℝ) ≤ 2 * ((P.s E ∩ P.UG G).card : ℝ) :=
    mul_le_mul hL2 h2 (Nat.cast_nonneg _) zero_le_two
  linarith

theorem A2_comm (G H : I) : P.A2 G H = P.A2 H G := by
  unfold A2
  rw [inter_comm, sum_comm]
  congr 1
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [B_comm]
  simp only [eq_comm]

/-- The weighted sum over `m` further routes through `a`, after those in `pre`. -/
noncomputable def Zs (P : Setup I ρ) (κ : ℝ) (a : ρ) (pre : List I) (m : ℕ) : ℝ :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin m => univ.filter fun E => a ∈ P.s E,
    (∏ i, P.w0 (f i)) * Real.exp (κ * (P.Astar (List.ofFn f ++ pre) - P.Astar pre))

theorem Zs_zero (κ : ℝ) (a : ρ) (pre : List I) : P.Zs κ a pre 0 = 1 := by
  simp [Zs]

theorem Zs_succ (κ : ℝ) (a : ρ) (pre : List I) (m : ℕ) :
    P.Zs κ a pre (m + 1) = ∑ E ∈ univ.filter (fun E => a ∈ P.s E),
      P.w0 E * Real.exp (κ * (pre.map (P.A2 E)).sum) * P.Zs κ a (E :: pre) m := by
  unfold Zs
  simp only [mul_sum]
  rw [← sum_product' (univ.filter fun E => a ∈ P.s E)
    (Fintype.piFinset fun _ : Fin m => univ.filter fun E => a ∈ P.s E)
    (fun E f => P.w0 E * Real.exp (κ * (pre.map (P.A2 E)).sum) *
      ((∏ i, P.w0 (f i)) * Real.exp (κ * (P.Astar (List.ofFn f ++ E :: pre)
        - P.Astar (E :: pre)))))]
  symm
  refine sum_nbij' (fun q => Fin.snoc q.2 q.1)
    (fun f => (f (Fin.last m), Fin.init f)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨E, f⟩ hq
    obtain ⟨hE, hf⟩ := mem_product.1 hq
    rw [Fintype.mem_piFinset] at hf ⊢
    intro i
    induction i using Fin.lastCases with
    | last => simpa using hE
    | cast i => simpa using hf i
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    refine mem_product.2 ⟨hf _, Fintype.mem_piFinset.2 fun i => hf _⟩
  · rintro ⟨E, f⟩ _
    simp
  · intro f _
    simp
  · rintro ⟨E, f⟩ _
    have h1 : List.ofFn (Fin.snoc (α := fun _ => I) f E) = List.ofFn f ++ [E] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp
    have h2 : (∏ i, P.w0 (Fin.snoc (α := fun _ => I) f E i)) = (∏ i, P.w0 (f i)) * P.w0 E := by
      rw [Fin.prod_univ_castSucc]
      simp
    have h3 : P.Astar (E :: pre) = P.Astar pre + (pre.map (P.A2 E)).sum := rfl
    simp only
    rw [h1, h2, List.append_assoc, List.singleton_append, h3]
    rw [show P.w0 E * Real.exp (κ * (pre.map (P.A2 E)).sum) *
        ((∏ i, P.w0 (f i)) * Real.exp (κ * (P.Astar (List.ofFn f ++ E :: pre)
          - (P.Astar pre + (pre.map (P.A2 E)).sum))))
        = ((∏ i, P.w0 (f i)) * P.w0 E) *
          (Real.exp (κ * (pre.map (P.A2 E)).sum) *
            Real.exp (κ * (P.Astar (List.ofFn f ++ E :: pre)
              - (P.Astar pre + (pre.map (P.A2 E)).sum)))) by ring, ← Real.exp_add]
    congr 2
    ring

theorem Zs_le (H : P.Hyp Ch Cm) (hL : Large Ch Cm P.x) (hCh : 0 ≤ Ch) (hCm : 0 ≤ Cm)
    {T' δ : ℝ} (hT0 : 0 ≤ T') (hT : T' ≤ γ * Real.log P.x + δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδx : 16000 * δ * P.x ≤ 1) (a : ρ) (m : ℕ) (pre : List I)
    (hm : pre.length + m ≤ 33) :
    P.Zs (40 * T') a pre m ≤ (Cm * Real.exp 1 * P.x ^ (17 / 100 : ℝ)) ^ m := by
  have hx := H.toBase.x_pos
  have hx1 := H.one_le
  have hlog := hL.log_ge
  induction m generalizing pre with
  | zero => simp [Zs_zero]
  | succ m ih =>
    rw [Zs_succ]
    set U := pre.toFinset.biUnion P.UG with hU
    have hlen : (pre.length : ℝ) ≤ 33 := by
      have : pre.length ≤ 33 := by omega
      exact_mod_cast this
    have hUcard : (U.card : ℝ) ≤ 200 * P.x ^ 5 := by
      have h1 : (U.card : ℝ) ≤ ∑ G ∈ pre.toFinset, ((P.UG G).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      refine h1.trans ((sum_le_sum fun G _ => card_UG_le H G).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      have h2 : (pre.toFinset.card : ℝ) ≤ 33 := by
        exact le_trans (by exact_mod_cast pre.toFinset_card_le) hlen
      have h3 : (0 : ℝ) ≤ P.x ^ 5 := by positivity
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 6 * P.x ^ 5)
      linarith
    have hstep : ∀ E, Real.exp (40 * T' * (pre.map (P.A2 E)).sum)
        ≤ Real.exp 1 * P.x ^ (((P.s E ∩ U).card : ℝ) / 200) := by
      intro E
      set n : ℝ := ((P.s E ∩ U).card : ℝ) with hn
      have hn0 : 0 ≤ n := Nat.cast_nonneg _
      have hn2 : n ≤ 2 * P.x :=
        le_trans (le_of_eq_of_le hn (Nat.cast_le.2 (card_le_card inter_subset_left))) (H.size E)
      have h1 : (pre.map (P.A2 E)).sum ≤ pre.length * (3 * n + 6 / P.x) := by
        have h2 : ∀ z ∈ pre.map (P.A2 E), z ≤ 3 * n + 6 / P.x := by
          intro z hz
          obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hz
          rw [A2_comm]
          refine (A2_le H hL hCh G E).trans ?_
          have : ((P.s E ∩ P.UG G).card : ℝ) ≤ n := by
            have h3 : P.UG G ⊆ U := subset_biUnion_of_mem P.UG (List.mem_toFinset.2 hG)
            rw [hn]
            exact_mod_cast card_le_card (inter_subset_inter le_rfl h3)
          linarith
        have := List.sum_le_length_nsmul _ _ h2
        rwa [List.length_map, nsmul_eq_mul] at this
      have h4 : (pre.map (P.A2 E)).sum ≤ 33 * (3 * n + 6 / P.x) := by
        refine h1.trans (mul_le_mul_of_nonneg_right hlen ?_)
        have : 0 ≤ 6 / P.x := by positivity
        linarith
      have h5 : 40 * T' * (pre.map (P.A2 E)).sum ≤ 1 + Real.log P.x * (n / 200) := by
        have h6 : 40 * T' * (pre.map (P.A2 E)).sum ≤ 40 * T' * (33 * (3 * n + 6 / P.x)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
        have h7 : 3960 * T' * n ≤ Real.log P.x * (n / 200) + 1 / 2 := by
          have h8 : 3960 * T' * n ≤ 3960 * (γ * Real.log P.x + δ) * n :=
            mul_le_mul_of_nonneg_right (by linarith) hn0
          have h9 : 3960 * γ * Real.log P.x * n ≤ Real.log P.x * (n / 200) := by
            have : 0 ≤ Real.log P.x * n := mul_nonneg (by linarith) hn0
            unfold γ
            nlinarith
          have h10 : 3960 * δ * n ≤ 1 / 2 := by
            have := mul_le_mul_of_nonneg_left hn2 (by positivity : 0 ≤ 3960 * δ)
            have : 0 ≤ δ * P.x := mul_nonneg hδ0 hx.le
            nlinarith
          nlinarith
        have h11 : 7920 * T' / P.x ≤ 1 / 2 := by
          refine le_trans ?_ hL.tail
          refine div_le_div_of_nonneg_right ?_ hx.le
          have h12 : 0 ≤ γ * Real.log P.x := mul_nonneg (by unfold γ; norm_num) (by linarith)
          nlinarith
        have h13 : 40 * T' * (33 * (3 * n + 6 / P.x)) = 3960 * T' * n + 7920 * T' / P.x := by
          ring
        linarith
      refine (Real.exp_le_exp.2 h5).trans (le_of_eq ?_)
      rw [Real.exp_add, Real.rpow_def_of_pos hx]
    set X := Cm * Real.exp 1 * P.x ^ (17 / 100 : ℝ) with hX
    have hX0 : 0 ≤ X := by
      have : 0 ≤ P.x ^ (17 / 100 : ℝ) := Real.rpow_nonneg hx.le _
      positivity
    have h1 : ∀ E ∈ univ.filter (fun E => a ∈ P.s E),
        P.w0 E * Real.exp (40 * T' * (pre.map (P.A2 E)).sum) * P.Zs (40 * T') a (E :: pre) m
        ≤ Real.exp 1 * X ^ m * (P.w0 E * P.x ^ (((P.s E ∩ U).card : ℝ) / 200)) := by
      intro E _
      have h2 := ih (E :: pre) (by simp only [List.length_cons]; omega)
      have h3 : 0 ≤ P.Zs (40 * T') a (E :: pre) m :=
        sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun i _ => H.w0_nonneg _)
          (Real.exp_pos _).le
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (hstep E) (H.w0_nonneg E)) h2 h3
        (mul_nonneg (H.w0_nonneg E) (mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg hx.le _)))).trans (le_of_eq (by ring))
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_filter]
    refine (mul_le_mul_of_nonneg_left (H.moment a U hUcard)
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg hX0 _))).trans (le_of_eq ?_)
    rw [pow_succ, hX]
    ring

/-- Estimate (12) of the written proof. -/
theorem moment_pair_le (H : P.Hyp Ch Cm) (hL : Large Ch Cm P.x) (hCh : 0 ≤ Ch) (hCm : 0 ≤ Cm)
    {T' δ : ℝ} (hT0 : 0 ≤ T') (hT : T' ≤ γ * Real.log P.x + δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδx : 16000 * δ * P.x ≤ 1) (F : I) (a b : ρ) (hab : a ≠ b) :
    (∑ f ∈ Fintype.piFinset fun _ : Fin 32 => univ.filter fun E => a ∈ P.s E ∧ b ∈ P.s E,
        (∏ i, P.w0 (f i)) * Real.exp (T' * P.Astar (List.ofFn f ++ [F]))) / P.B a b ^ 32
      ≤ (Cm * Real.exp 1) ^ (4 / 5 : ℝ) * P.x ^ (-(37 / 10) : ℝ) := by
  have hx := H.toBase.x_pos
  have hx1 := H.one_le
  set S := Fintype.piFinset fun _ : Fin 32 => univ.filter fun E => a ∈ P.s E ∧ b ∈ P.s E with hS
  set Sa := Fintype.piFinset fun _ : Fin 32 => univ.filter fun E => a ∈ P.s E with hSa
  set μ : (Fin 32 → I) → ℝ := fun f => ∏ i, P.w0 (f i) with hμ
  set g : (Fin 32 → I) → ℝ := fun f => Real.exp (T' * P.Astar (List.ofFn f ++ [F])) with hg
  have hμ0 : ∀ f, 0 ≤ μ f := fun f => prod_nonneg fun i _ => H.w0_nonneg _
  have hg0 : ∀ f, 0 ≤ g f := fun f => (Real.exp_pos _).le
  have hsub : S ⊆ Sa := by
    intro f hf
    rw [hS, Fintype.mem_piFinset] at hf
    rw [hSa, Fintype.mem_piFinset]
    exact fun i => mem_filter.2 ⟨mem_univ _, (mem_filter.1 (hf i)).2.1⟩
  have hμS : ∑ f ∈ S, μ f = P.d a b ^ 32 := by
    have h1 : P.d a b = ∑ E ∈ univ.filter (fun E => a ∈ P.s E ∧ b ∈ P.s E), P.w0 E := by
      rw [d, ite_eq_right hab, sum_filter]
    rw [h1, sum_pow']
  have h40 := Real.inner_le_weight_mul_Lp_of_nonneg S (p := 40) (by norm_num) μ g hμ0 hg0
  have h2 : ∑ f ∈ S, μ f * g f ^ (40 : ℝ) ≤ P.Zs (40 * T') a [F] 32 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun f _ _ =>
      mul_nonneg (hμ0 f) (Real.rpow_nonneg (hg0 f) _)).trans (le_of_eq ?_)
    unfold Zs
    refine sum_congr rfl fun f _ => ?_
    have h3 : P.Astar [F] = 0 := by simp [Astar]
    rw [h3, sub_zero, hg]
    simp only
    rw [← Real.exp_mul]
    congr 2
    ring
  have h3 := h2.trans (Zs_le H hL hCh hCm hT0 hT hδ0 hδ1 hδx a 32 [F] (by simp))
  set X := Cm * Real.exp 1 * P.x ^ (17 / 100 : ℝ) with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ P.x ^ (17 / 100 : ℝ) := Real.rpow_nonneg hx.le _
    positivity
  have hd0 := d_nonneg H.toBase a b
  have h4 : ∑ f ∈ S, μ f * g f ≤ (P.d a b ^ 32) ^ (39 / 40 : ℝ) * (X ^ 32) ^ (1 / 40 : ℝ) := by
    refine h40.trans ?_
    rw [hμS]
    have e1 : (1 : ℝ) - 40⁻¹ = 39 / 40 := by norm_num
    have e2 : (40 : ℝ)⁻¹ = 1 / 40 := by norm_num
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ h3 (by norm_num))
      (Real.rpow_nonneg (pow_nonneg hd0 _) _)
    exact sum_nonneg fun f _ => mul_nonneg (hμ0 f) (Real.rpow_nonneg (hg0 f) _)
  have e3 : (P.d a b ^ 32) ^ (39 / 40 : ℝ) = P.d a b ^ (156 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0]
    norm_num
  have e4 : (X ^ 32) ^ (1 / 40 : ℝ)
      = (Cm * Real.exp 1) ^ (4 / 5 : ℝ) * P.x ^ (17 / 125 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0, hX,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
    norm_num
  have hB := B_pos H.toBase a b
  have hdB : P.d a b ≤ P.x ^ (-(1 / 5) : ℝ) * P.B a b := by
    have h5 : P.x ^ (1 / 5 : ℝ) * P.d a b ≤ P.B a b := by
      have : 0 ≤ P.x ^ (-3 : ℝ) := Real.rpow_nonneg hx.le _
      unfold B; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx.le (-(1 / 5) : ℝ))
    rwa [← mul_assoc, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_mul] at h6
  have hBlow : P.B a b ^ (-(4 / 5) : ℝ) ≤ P.x ^ (12 / 5 : ℝ) := by
    have h5 : P.x ^ (-3 : ℝ) ≤ P.B a b := by
      have : 0 ≤ P.x ^ (1 / 5 : ℝ) * P.d a b := mul_nonneg (Real.rpow_nonneg hx.le _) hd0
      unfold B; linarith
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx _) h5 (by norm_num)).trans
      (le_of_eq ?_)
    rw [← Real.rpow_mul hx.le]
    norm_num
  have h7 : P.d a b ^ (156 / 5 : ℝ) / P.B a b ^ 32 ≤ P.x ^ (-(96 / 25) : ℝ) := by
    have h8 : P.d a b ^ (156 / 5 : ℝ)
        ≤ P.x ^ (-(156 / 25) : ℝ) * P.B a b ^ (156 / 5 : ℝ) := by
      refine (Real.rpow_le_rpow hd0 hdB (by norm_num)).trans (le_of_eq ?_)
      rw [Real.mul_rpow (Real.rpow_nonneg hx.le _) hB.le, ← Real.rpow_mul hx.le]
      norm_num
    have h9 : P.B a b ^ (156 / 5 : ℝ) / P.B a b ^ 32 = P.B a b ^ (-(4 / 5) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hB]
      norm_num
    refine (div_le_div_of_nonneg_right h8 (pow_nonneg hB.le _)).trans ?_
    rw [mul_div_assoc, h9]
    refine (mul_le_mul_of_nonneg_left hBlow (Real.rpow_nonneg hx.le _)).trans (le_of_eq ?_)
    rw [← Real.rpow_add hx]
    norm_num
  have h10 : (∑ f ∈ S, μ f * g f) / P.B a b ^ 32
      ≤ (Cm * Real.exp 1) ^ (4 / 5 : ℝ) *
        (P.x ^ (17 / 125 : ℝ) * (P.d a b ^ (156 / 5 : ℝ) / P.B a b ^ 32)) := by
    rw [e3, e4] at h4
    refine (div_le_div_of_nonneg_right h4 (pow_nonneg hB.le _)).trans (le_of_eq ?_)
    ring
  refine h10.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _))
  refine (mul_le_mul_of_nonneg_left h7 (Real.rpow_nonneg hx.le _)).trans ?_
  rw [← Real.rpow_add hx]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)

end Estimates

/-! ### Assembly -/

/-- The process with `⌈γ log n / δ⌉` steps packs every route with probability at
least `w0 F * (1 - 3 n ^ (-γ))`. -/
theorem exists_packing {Ch Cm : ℝ} (hCh : 0 ≤ Ch) (hCm : 0 ≤ Cm) (H : P.Hyp Ch Cm)
    (hL : Large Ch Cm P.x) :
    ∃ p : Finset I → ℝ, (∀ C, 0 ≤ p C) ∧ ∑ C, p C = 1 ∧ (∀ C, p C ≠ 0 → P.Packed C) ∧
      ∀ F, P.w0 F * (1 - 3 * P.x ^ (-γ)) ≤ ∑ C, if F ∈ C then p C else 0 := by
  classical
  have hx := H.toBase.x_pos
  have hx1 := H.one_le
  have hlog := hL.log_ge
  have hKg := P.K_ge_two
  have hL2 := H.toBase.L_le_two
  have hL1 := H.toBase.one_le_L
  set θ : ℝ := P.x ^ (1 / 4 : ℝ) with hθ
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg hx.le _
  set c : ℝ := c8 Ch Cm * P.x ^ (-(3 / 5) : ℝ) with hc
  have hc8 : 0 ≤ c8 Ch Cm := by
    unfold c8
    have : 0 ≤ 34 + Cm := by linarith
    have : 0 ≤ Ch + 2 := by linarith
    positivity
  have hc0 : 0 ≤ c := mul_nonneg hc8 (Real.rpow_nonneg hx.le _)
  set T : ℝ := γ * Real.log P.x with hT
  have hT0 : 0 ≤ T := mul_nonneg (by unfold γ; norm_num) (by linarith)
  have hK1 : 0 ≤ P.K1 θ c := by
    unfold K1
    have : 0 ≤ P.K := by linarith
    positivity
  have hK2 : 0 ≤ P.K2 32 := by
    unfold K2
    positivity
  -- the time step
  set M : ℝ := 2 * P.K + 4 * θ * P.K + 16000 * P.x + (T + 1) * (P.K1 θ c + P.K2 32) + 1 with hM
  have hKK : 0 ≤ (T + 1) * (P.K1 θ c + P.K2 32) := mul_nonneg (by linarith) (by linarith)
  have hθK : 0 ≤ 4 * θ * P.K := by
    have : 0 ≤ P.K := by linarith
    positivity
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  have hM0 : 0 < M := by linarith
  set δ : ℝ := M⁻¹ with hδ
  have hδ0 : 0 < δ := inv_pos.2 hM0
  have hδle : ∀ z, 0 ≤ z → z ≤ M → δ * z ≤ 1 := by
    intro z _ hzM
    rw [hδ, inv_mul_eq_div, div_le_one hM0]
    exact hzM
  have hδ1 : δ ≤ 1 := by
    have := hδle 1 zero_le_one hM1
    linarith
  have hsmall : Small (P := P) δ := by
    refine ⟨hδ0, ?_⟩
    have := hδle (2 * P.K) (by linarith) (by rw [hM]; linarith)
    linarith
  have hδθ : δ * (4 * θ * P.K) ≤ 1 := hδle _ hθK (by rw [hM]; linarith)
  have hδx : 16000 * δ * P.x ≤ 1 := by
    have := hδle (16000 * P.x) (by positivity) (by rw [hM]; linarith)
    linarith
  have hδK : (T + 1) * δ * (P.K1 θ c + P.K2 32) ≤ 1 := by
    have := hδle _ hKK (by rw [hM]; linarith)
    linarith
  set N : ℕ := ⌈T / δ⌉₊ with hN
  have hNδ1 : T ≤ N * δ := by
    have := Nat.le_ceil (T / δ)
    rwa [← hN, div_le_iff₀ hδ0] at this
  have hNδ2 : (N : ℝ) * δ ≤ T + δ := by
    have h1 := Nat.ceil_lt_add_one (div_nonneg hT0 hδ0.le)
    rw [← hN] at h1
    have h2 := mul_le_mul_of_nonneg_right h1.le hδ0.le
    rwa [add_mul, div_mul_cancel₀ _ hδ0.ne', one_mul] at h2
  have hNerr : ∀ K, 0 ≤ K → K ≤ P.K1 θ c + P.K2 32 → (N : ℝ) * (δ ^ 2 * K) ≤ 1 := by
    intro K hK0 hKle
    have h1 : (N : ℝ) * (δ ^ 2 * K) = (N * δ) * (δ * K) := by ring
    rw [h1]
    refine le_trans (mul_le_mul (hNδ2.trans (by linarith)) (mul_le_mul_of_nonneg_left hKle hδ0.le)
      (mul_nonneg hδ0.le hK0) (by linarith : (0 : ℝ) ≤ T + 1)) ?_
    rw [← mul_assoc]
    exact hδK
  -- the law of the selected routes
  set p : Finset I → ℝ := fun C => P.Ex δ N P.w0 fun D => if D = C then 1 else 0 with hp
  have hw0 := good_w0 H.toBase
  have hmem : ∀ F, (∑ C, if F ∈ C then p C else 0)
      = P.Ex δ N P.w0 fun D => if F ∈ D then 1 else 0 := by
    intro F
    have h1 : (fun D : Finset I => if F ∈ D then (1 : ℝ) else 0)
        = fun D => ∑ C ∈ univ.filter (fun C => F ∈ C), if D = C then 1 else 0 := by
      funext D
      rw [sum_ite_eq]
      simp
    rw [h1, Ex_sum, sum_filter]
  refine ⟨p, fun C => ?_, ?_, fun C hC => ?_, fun F => ?_⟩
  · exact Ex_nonneg H.toBase hsmall N hw0 fun D => by split <;> norm_num
  · have h1 : (∑ C, p C) = P.Ex δ N P.w0 (fun D => ∑ C, if D = C then 1 else 0) := by
      rw [Ex_sum]
    rw [h1]
    have h2 : (fun D : Finset I => ∑ C, if D = C then (1 : ℝ) else 0) = fun _ => 1 := by
      funext D
      rw [sum_ite_eq]
      simp
    rw [h2, Ex_const]
  · by_contra hnp
    refine hC ?_
    have : p C = P.Ex δ N P.w0 (fun _ => 0) := by
      refine Ex_congr H.toBase hsmall N hw0 fun D hD _ => ?_
      exact ite_eq_right fun h => hnp (by rw [← h]; exact hD)
    rw [this, Ex_const]
  rw [hmem, Ex_mem_eq H.toBase hsmall F N hw0]
  refine mul_le_mul_of_nonneg_left ?_ (H.w0_nonneg F)
  -- the barriers
  set t : Finset (ρ ⊕ ρ × ρ) := (P.s F).disjSum (P.s F ×ˢ P.s F) with ht
  set tup : ρ → ρ → Finset (Fin 32 → I) := fun a b =>
    Fintype.piFinset fun _ : Fin 32 => univ.filter fun E => a ∈ P.s E ∧ b ∈ P.s E with htup
  set Φ : ρ ⊕ ρ × ρ → ℕ → (I → ℝ) → ℝ := fun z k w => Sum.elim
    (fun a => Real.exp (θ * (P.D w a - P.L)) *
      Real.exp (k * (δ * ((θ + θ ^ 2) * c) + δ ^ 2 * P.K1 θ c)))
    (fun q => (if q.1 = q.2 then 0 else ∑ f ∈ tup q.1 q.2, (∏ i, w (f i)) *
      Real.exp (k * (δ * P.Astar (List.ofFn f ++ [F]) + δ ^ 2 * P.K2 32)))
        / P.B q.1 q.2 ^ 32) z with hΦ
  have hsum_nonneg : ∀ (q : ρ × ρ) (k : ℕ) (w : I → ℝ), (∀ E, 0 ≤ w E) →
      0 ≤ (if q.1 = q.2 then 0 else ∑ f ∈ tup q.1 q.2, (∏ i, w (f i)) *
        Real.exp (k * (δ * P.Astar (List.ofFn f ++ [F]) + δ ^ 2 * P.K2 32))) := by
    intro q k w hw
    split
    · exact le_rfl
    · exact sum_nonneg fun f _ => mul_nonneg (prod_nonneg fun i _ => hw _) (Real.exp_pos _).le
  have hsv := one_sub_Sv_le H.toBase hsmall F t Φ
    (by
      rintro (a | q) _ k w hw
      · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      · exact div_nonneg (hsum_nonneg q k w hw) (pow_nonneg (B_pos H.toBase _ _).le _))
    (by
      rintro (a | q) _ k w w' hw hww
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        have := D_mono (P := P) hww a
        exact mul_le_mul_of_nonneg_left (by linarith) hθ0
      · refine div_le_div_of_nonneg_right ?_ (pow_nonneg (B_pos H.toBase _ _).le _)
        split
        · exact le_rfl
        · exact sum_le_sum fun f _ => mul_le_mul_of_nonneg_right
            (prod_le_prod₀ (fun i _ => hw _) fun i _ => hww _) (Real.exp_pos _).le)
    (by
      rintro (a | q) _ k w hw
      · change ∑ Y, P.q δ F w Y * (Real.exp (θ * (P.D (P.upd δ w Y) a - P.L)) *
            Real.exp (k * (δ * ((θ + θ ^ 2) * c) + δ ^ 2 * P.K1 θ c)))
          ≤ Real.exp (θ * (P.D w a - P.L)) *
            Real.exp ((k + 1 : ℕ) * (δ * ((θ + θ ^ 2) * c) + δ ^ 2 * P.K1 θ c))
        set ε := δ * ((θ + θ ^ 2) * c) + δ ^ 2 * P.K1 θ c with hε
        have hS := S2_SF_le H hL hCh hCm hw F a
        have hd := drift_load H.toBase hsmall hw F a hθ0 hδθ hS.1 hS.2
        have h1 : ∀ Y, P.q δ F w Y * (Real.exp (θ * (P.D (P.upd δ w Y) a - P.L)) *
            Real.exp (k * ε))
            = Real.exp (θ * (P.D w a - P.L)) * Real.exp (k * ε) *
              (P.q δ F w Y * Real.exp (θ * (P.D (P.upd δ w Y) a - P.D w a))) := by
          intro Y
          have : Real.exp (θ * (P.D (P.upd δ w Y) a - P.L))
              = Real.exp (θ * (P.D w a - P.L)) *
                Real.exp (θ * (P.D (P.upd δ w Y) a - P.D w a)) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [this]; ring
        rw [sum_congr rfl fun Y _ => h1 Y, ← mul_sum]
        refine (mul_le_mul_of_nonneg_left hd
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans (le_of_eq ?_)
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring
      · change ∑ Y, P.q δ F w Y * ((if q.1 = q.2 then 0 else ∑ f ∈ tup q.1 q.2,
            (∏ i, P.upd δ w Y (f i)) *
            Real.exp (k * (δ * P.Astar (List.ofFn f ++ [F]) + δ ^ 2 * P.K2 32)))
              / P.B q.1 q.2 ^ 32)
          ≤ (if q.1 = q.2 then 0 else ∑ f ∈ tup q.1 q.2, (∏ i, w (f i)) *
            Real.exp ((k + 1 : ℕ) * (δ * P.Astar (List.ofFn f ++ [F]) + δ ^ 2 * P.K2 32)))
              / P.B q.1 q.2 ^ 32
        simp only [← mul_div_assoc]
        rw [← sum_div]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg (B_pos H.toBase _ _).le _)
        split
        · simp
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_le_sum fun f _ => ?_
        have hd := drift_prod H.toBase hsmall hw F f
        set ε := δ * P.Astar (List.ofFn f ++ [F]) + δ ^ 2 * P.K2 32 with hε
        have h1 : ∀ Y, P.q δ F w Y * ((∏ i, P.upd δ w Y (f i)) * Real.exp (k * ε))
            = Real.exp (k * ε) * (P.q δ F w Y * ∏ i, P.upd δ w Y (f i)) := by
          intro Y; ring
        rw [sum_congr rfl fun Y _ => h1 Y, ← mul_sum]
        refine (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans (le_of_eq ?_)
        rw [← mul_assoc, ← Real.exp_add, mul_comm]
        congr 2
        push_cast
        ring)
    (by
      intro k w hw hb
      rcases hb with ⟨a, ha, hlt⟩ | ⟨a, ha, b, hb, hlt⟩
      · refine ⟨.inl a, inl_mem_disjSum.2 ha, ?_⟩
        change 1 ≤ Real.exp (θ * (P.D w a - P.L)) *
          Real.exp (k * (δ * ((θ + θ ^ 2) * c) + δ ^ 2 * P.K1 θ c))
        refine one_le_mul_of_one_le_of_one_le
          (Real.one_le_exp (mul_nonneg hθ0 (by linarith))) (Real.one_le_exp ?_)
        refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hδ0.le ?_)
          (mul_nonneg (sq_nonneg _) hK1))
        exact mul_nonneg (add_nonneg hθ0 (sq_nonneg _)) hc0
      · refine ⟨.inr (a, b), inr_mem_disjSum.2 (mem_product.2 ⟨ha, hb⟩), ?_⟩
        have hab : a ≠ b := by
          intro h
          rw [D2, ite_eq_left h] at hlt
          exact absurd (B_pos H.toBase a b) (not_lt.2 hlt.le)
        change 1 ≤ (if a = b then 0 else ∑ f ∈ tup a b, (∏ i, w (f i)) *
          Real.exp (k * (δ * P.Astar (List.ofFn f ++ [F]) + δ ^ 2 * P.K2 32)))
            / P.B a b ^ 32
        rw [one_le_div (pow_pos (B_pos H.toBase a b) _), ite_eq_right hab]
        refine (pow_le_pow_left₀ (B_pos H.toBase a b).le hlt.le 32).trans ?_
        have h1 : P.D2 w a b = ∑ E ∈ univ.filter (fun E => a ∈ P.s E ∧ b ∈ P.s E), w E := by
          rw [D2, ite_eq_right hab, sum_filter]
        rw [h1, sum_pow']
        refine sum_le_sum fun f _ => le_mul_of_one_le_right (prod_nonneg fun i _ => hw _)
          (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (add_nonneg
            (mul_nonneg hδ0.le (Astar_nonneg H.toBase _)) (mul_nonneg (sq_nonneg _) hK2)))))
    N hw0
  -- the initial potentials
  have hΦa : ∀ a, Φ (.inl a) N P.w0 ≤ Real.exp (2 - P.x ^ (1 / 4 - γ)) := by
    intro a
    change Real.exp (θ * (P.D P.w0 a - P.L)) *
      Real.exp (N * (δ * ((θ + θ ^ 2) * c) + δ ^ 2 * P.K1 θ c)) ≤ _
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : θ * (P.D P.w0 a - P.L) ≤ -P.x ^ (1 / 4 - γ) := by
      have h2 : P.D P.w0 a - P.L ≤ -P.x ^ (-γ) := by
        have := H.load a
        unfold L; linarith
      refine (mul_le_mul_of_nonneg_left h2 hθ0).trans (le_of_eq ?_)
      rw [hθ, mul_neg, ← Real.rpow_add hx, ← sub_eq_add_neg]
    have h3 : (N : ℝ) * (δ ^ 2 * P.K1 θ c) ≤ 1 := hNerr _ hK1 (by linarith)
    have h4 : (N : ℝ) * (δ * ((θ + θ ^ 2) * c)) ≤ 1 := by
      have h5 : (θ + θ ^ 2) * c ≤ 2 * (c8 Ch Cm * P.x ^ (-(1 / 10) : ℝ)) := by
        have h6 : θ ≤ P.x ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have h7 : θ ^ 2 = P.x ^ (1 / 2 : ℝ) := by
          rw [hθ, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
          norm_num
        have h8 : (θ + θ ^ 2) * c ≤ (2 * P.x ^ (1 / 2 : ℝ)) * c :=
          mul_le_mul_of_nonneg_right (by linarith) hc0
        have h9 : P.x ^ (1 / 2 : ℝ) * P.x ^ (-(3 / 5) : ℝ) = P.x ^ (-(1 / 10) : ℝ) := by
          rw [← Real.rpow_add hx]
          norm_num
        refine h8.trans (le_of_eq ?_)
        rw [hc, ← h9]; ring
      have h10 : (N : ℝ) * (δ * ((θ + θ ^ 2) * c)) = (N * δ) * ((θ + θ ^ 2) * c) := by ring
      rw [h10]
      refine le_trans (mul_le_mul (hNδ2.trans (by linarith : T + δ ≤ T + 1)) h5
        (mul_nonneg (add_nonneg hθ0 (sq_nonneg _)) hc0) (by linarith)) ?_
      exact hL.drift
    linarith
  set Cp : ℝ := Real.exp 1 * (Cm * Real.exp 1) ^ (4 / 5 : ℝ) * P.x ^ (-(37 / 10) : ℝ) with hCp
  have hCp0 : 0 ≤ Cp := by
    have : 0 ≤ P.x ^ (-(37 / 10) : ℝ) := Real.rpow_nonneg hx.le _
    have : 0 ≤ (Cm * Real.exp 1) ^ (4 / 5 : ℝ) := Real.rpow_nonneg (by positivity) _
    positivity
  have hΦb : ∀ q : ρ × ρ, Φ (.inr q) N P.w0 ≤ Cp := by
    rintro ⟨a, b⟩
    change (if a = b then 0 else ∑ f ∈ tup a b, (∏ i, P.w0 (f i)) *
      Real.exp (N * (δ * P.Astar (List.ofFn f ++ [F]) + δ ^ 2 * P.K2 32)))
        / P.B a b ^ 32 ≤ Cp
    split
    · rw [zero_div]; exact hCp0
    rename_i hab
    have h1 : (∑ f ∈ tup a b, (∏ i, P.w0 (f i)) *
        Real.exp (N * (δ * P.Astar (List.ofFn f ++ [F]) + δ ^ 2 * P.K2 32)))
        ≤ Real.exp 1 * ∑ f ∈ tup a b, (∏ i, P.w0 (f i)) *
          Real.exp ((N * δ) * P.Astar (List.ofFn f ++ [F])) := by
      rw [mul_sum]
      refine sum_le_sum fun f _ => ?_
      rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (prod_nonneg fun i _ => H.w0_nonneg _)
      have := hNerr _ hK2 (by linarith)
      linear_combination this
    have h2 := moment_pair_le H hL hCh hCm (T' := N * δ) (δ := δ)
      (mul_nonneg (Nat.cast_nonneg _) hδ0.le) hNδ2 hδ0.le hδ1 hδx F a b hab
    refine (div_le_div_of_nonneg_right h1 (pow_nonneg (B_pos H.toBase a b).le _)).trans ?_
    rw [mul_div_assoc, hCp, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have htot : ∑ z ∈ t, Φ z N P.w0 ≤ P.x ^ (-γ) := by
    rw [ht, sum_disjSum]
    have h1 : ∑ a ∈ P.s F, Φ (.inl a) N P.w0 ≤ P.x ^ (-γ) / 2 := by
      refine (sum_le_sum fun a _ => hΦa a).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (H.size F) (Real.exp_pos _).le).trans hL.small1
    have h2 : ∑ q ∈ P.s F ×ˢ P.s F, Φ (.inr q) N P.w0 ≤ P.x ^ (-γ) / 2 := by
      refine (sum_le_sum fun q _ => hΦb q).trans ?_
      rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
      have h3 : ((P.s F).card : ℝ) * (P.s F).card ≤ 4 * P.x ^ 2 := by
        refine (mul_le_mul (H.size F) (H.size F) (Nat.cast_nonneg _) (by positivity)).trans
          (le_of_eq (by ring))
      exact (mul_le_mul_of_nonneg_right h3 hCp0).trans hL.small2
    linarith
  -- conclusion
  have hS : 1 - P.x ^ (-γ) ≤ P.Sv δ F N P.w0 := by linarith
  set e : ℝ := P.x ^ (-γ) with he
  have he0 : 0 ≤ e := Real.rpow_nonneg hx.le _
  have he1 : e ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by unfold γ; norm_num)
  have hdisc : (1 - e) * (1 - e) ≤ P.disc δ N := by
    have h1 := L_mul_disc (P := P) δ N
    have h2 : (1 - δ * P.L) ^ N ≤ e := by
      have h3 : 1 - δ * P.L ≤ Real.exp (-(δ * P.L)) := by
        have := Real.add_one_le_exp (-(δ * P.L))
        linarith
      have h4 : 0 ≤ 1 - δ * P.L := by
        have := hsmall.δL H.toBase; linarith
      refine (pow_le_pow_left₀ h4 h3 N).trans ?_
      rw [← Real.exp_nat_mul, he, Real.rpow_def_of_pos hx, Real.exp_le_exp]
      have h5 : T ≤ (N : ℝ) * δ * P.L :=
        hNδ1.trans (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hδ0.le) hL1)
      linear_combination h5
    have h3 := disc_nonneg H.toBase hsmall N
    have h4 : P.L = 1 + e := rfl
    rw [h4] at h1
    have h5 : 1 - e ≤ (1 + e) * P.disc δ N := by rw [h1, ← h4]; linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 1 - e)
    have h7 : (1 - e) * ((1 + e) * P.disc δ N) ≤ P.disc δ N := by
      have : (1 - e) * (1 + e) ≤ 1 := by nlinarith
      rw [← mul_assoc]
      exact mul_le_of_le_one_left h3 this
    linarith
  have h1 := disc_mul_Sv_le_Ht H.toBase hsmall F N hw0
  refine le_trans ?_ h1
  have h2 : (1 - e) * (1 - e) * (1 - e) ≤ P.disc δ N * P.Sv δ F N P.w0 :=
    mul_le_mul hdisc hS (by linarith) (disc_nonneg H.toBase hsmall N)
  have h3 : 1 - 3 * e ≤ (1 - e) * (1 - e) * (1 - e) := by
    have := mul_nonneg (mul_nonneg he0 he0) (by linarith : (0 : ℝ) ≤ 3 - e)
    nlinarith
  linarith

end SzymanskiRouting.Setup
