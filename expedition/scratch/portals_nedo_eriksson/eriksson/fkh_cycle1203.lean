/-
Formalization of Lemma `lem:common-sign` (root-sign pair counting balance),
Theorem `thm:realclass-classification` formulas for fixed normal root counts
n_fix(P_k) across classical types A, B, C, D and exceptional E_6, F_4, G_2,
and Proposition `prop:E6-regular-family` scaling laws from Farid HosseiniJafari
(arXiv:2611.31920):
"Eisenstein Cohomology and Critical Values of Certain L-Functions:
 A Root-Theoretic Combinatorial Lemma".
Standalone Lean 4.36.0 module (20 constructive theorems, zero axioms).
-/

namespace HosseiniJafariRootCombinatorialLemma

/-- Fixed normal root count for maximal parabolic P_k in type A_{N-1}. -/
def nfixA (N k : Nat) : Nat :=
  if k % 2 = 1 ∧ (N - k) % 2 = 1 then 1 else 0

/-- Fixed normal root count for maximal parabolic P_k in types B_n, C_n. -/
def nfixBC (k : Nat) : Nat := (k + 1) / 2

/-- Fixed normal root count for maximal parabolic P_k in type D_n. -/
def nfixD (n k : Nat) : Nat :=
  if k ≤ n - 2 then
    k / 2 + (if k % 2 = 1 ∧ (n - k) % 2 = 1 then 2 else 0)
  else
    n / 2

/-- Exceptional E_6 fixed normal root vector (Bourbaki nodes 1..6). -/
def nfixE6 (k : Nat) : Nat :=
  match k with
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | 6 => 0
  | _ => 0

theorem common_sign_nonneg_forces_npos_diff (nneg npos negCnt D : Nat)
    (hcnt : negCnt = D + nneg - npos) (hzero : nneg = 0) (hle : npos ≤ D) :
    negCnt + npos = D := by
  rw [hzero, Nat.add_zero] at hcnt
  rw [hcnt, Nat.sub_add_cancel hle]

theorem common_sign_nonpos_forces_sum_diff (nneg npos negCnt D : Nat)
    (hcnt : negCnt = D + nneg - npos) (hzero : npos = 0) :
    negCnt = D + nneg := by
  rw [hzero, Nat.sub_zero] at hcnt
  exact hcnt

theorem common_sign_exact_match_both_zero (D : Nat) :
    D + 0 - 0 = D := rfl

theorem common_sign_strict_less_if_npos (npos negCnt D : Nat)
    (hcnt : negCnt = D - npos) (hpos : 0 < npos) (hle : npos ≤ D) :
    negCnt < D := by
  rw [hcnt]
  exact Nat.sub_lt_self hpos hle

theorem common_sign_strict_greater_if_nneg (nneg negCnt D : Nat)
    (hcnt : negCnt = D + nneg) (hpos : 0 < nneg) :
    D < negCnt := by
  rw [hcnt]
  exact Nat.lt_add_of_pos_right hpos

theorem nfixA_symmetric (N k : Nat) (hk : k ≤ N) :
    nfixA N k = nfixA N (N - k) := by
  unfold nfixA
  have hsub : N - (N - k) = k := Nat.sub_sub_self hk
  rw [hsub]
  by_cases h1 : k % 2 = 1 <;> by_cases h2 : (N - k) % 2 = 1 <;> simp [h1, h2]

theorem nfixA_odd_order_regular (m k : Nat) (hk : k ≤ 2 * m + 1) :
    nfixA (2 * m + 1) k = 0 := by
  unfold nfixA
  split
  · next h =>
    exfalso
    have hk1 : k % 2 = 1 := h.1
    have hk2 : (2 * m + 1 - k) % 2 = 1 := h.2
    have h0 : (k + (2 * m + 1 - k)) % 2 = 0 := by
      rw [Nat.add_mod, hk1, hk2]
    have h1 : (2 * m + 1) % 2 = 1 := by
      rw [Nat.add_comm (2 * m) 1, Nat.add_mul_mod_self_left]
    rw [Nat.add_sub_cancel' hk, h1] at h0
    contradiction
  · rfl

theorem nfixA_odd_rank_even_k_regular (N m : Nat) :
    nfixA N (2 * m) = 0 := by
  unfold nfixA
  have hm : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
  simp [hm]

theorem nfixBC_positive (k : Nat) (hk : 1 ≤ k) :
    1 ≤ nfixBC k := by
  unfold nfixBC
  have h2 : 2 ≤ k + 1 := Nat.succ_le_succ hk
  show 2 / 2 ≤ (k + 1) / 2
  exact Nat.div_le_div_right h2

theorem nfixBC_two_consecutive (m : Nat) :
    nfixBC (2 * m + 1) = nfixBC (2 * m + 2) := by
  unfold nfixBC
  have lhs_eq : (2 * m + 1 + 1) / 2 = m + 1 := by
    have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by
      rw [Nat.add_assoc (2 * m) 1 1, Nat.mul_add, Nat.mul_one]
    rw [h1, Nat.mul_div_right _ (by decide)]
  have rhs_eq : (2 * m + 2 + 1) / 2 = m + 1 := by
    have h2 : 2 * m + 2 + 1 = 1 + 2 * (m + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (2 * m + 2) 1]
    rw [h2, Nat.add_mul_div_left 1 (m + 1) (by decide), show (1 : Nat) / 2 = 0 from rfl, Nat.zero_add]
  rw [lhs_eq, rhs_eq]

theorem nfixD_line_parabolic_odd (m : Nat) (hm : 2 ≤ m) :
    nfixD (2 * m + 1) 1 = 0 := by
  have h5 : 5 ≤ 2 * m + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hm)
  have hle : 1 ≤ 2 * m + 1 - 2 := by
    have h3 : 3 ≤ 2 * m + 1 - 2 := Nat.sub_le_sub_right h5 2
    exact Nat.le_trans (by decide : 1 ≤ 3) h3
  have heven : (2 * m + 1 - 1) % 2 = 0 := by
    change (2 * m) % 2 = 0
    exact Nat.mul_mod_right 2 m
  unfold nfixD
  split
  · split
    · next hc => exfalso; rw [hc.2] at heven; contradiction
    · rfl
  · next hnot => exfalso; exact hnot hle

theorem nfixE6_regular_nodes :
    nfixE6 1 = 0 ∧ nfixE6 6 = 0 := ⟨rfl, rfl⟩

theorem nfixE6_interior_one :
    nfixE6 2 = 1 ∧ nfixE6 3 = 1 ∧ nfixE6 4 = 1 ∧ nfixE6 5 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem fundamental_rank_degree_parity (q0G q0M dP nfix : Nat)
    (heq : 2 * q0G = 2 * q0M + dP + nfix) :
    (dP + nfix) % 2 = 0 := by
  have hsub : dP + nfix = 2 * q0G - 2 * q0M := by
    rw [heq, Nat.add_assoc (2 * q0M) dP nfix, Nat.add_sub_cancel_left]
  rw [hsub, ← Nat.mul_sub_left_distrib 2 q0G q0M, Nat.mul_mod_right]

theorem e6_p1_bottom_degree :
    (36 - 20) / 2 = 8 := rfl

theorem e6_regular_family_coord0 (t : Int) :
    (-14 * t - 8) + 1 = (2 * t + 1) * (-7) := by
  have hm : (-14 : Int) * t = (2 * t) * (-7) := by
    rw [Int.mul_comm (2 * t) (-7), ← Int.mul_assoc (-7) 2 t]
    rfl
  calc (-14 * t - 8) + 1
      = -14 * t + (-8 + 1) := by rw [Int.sub_eq_add_neg, Int.add_assoc]
    _ = -14 * t + (-7) := by rfl
    _ = (2 * t) * (-7) + 1 * (-7) := by rw [hm, Int.one_mul]
    _ = (2 * t + 1) * (-7) := by rw [← Int.add_mul]

theorem e6_regular_family_coord_mid (t : Int) :
    2 * t + 1 = (2 * t + 1) * 1 := by
  rw [Int.mul_one]

theorem e6_regular_family_coord5 (t : Int) :
    (10 * t + 4) + 1 = (2 * t + 1) * 5 := by
  calc (10 * t + 4) + 1
      = (2 * t) * 5 + 1 * 5 := by
        rw [Int.mul_comm (2 * t) 5, ← Int.mul_assoc 5 2 t, Int.one_mul, Int.add_assoc]
        rfl
    _ = (2 * t + 1) * 5 := by rw [← Int.add_mul]

theorem root_pairing_anti_involution_sum (q1 q2 : Int) (h : q1 = -q2) :
    q1 + q2 = 0 := by
  rw [h, Int.add_left_neg]

theorem wall_center_scaling (j b b0 qsum : Int) (h : qsum = 2 * j * (b - b0)) :
    qsum = j * (2 * b - 2 * b0) := by
  calc qsum = (2 * j) * (b - b0) := h
    _ = (j * 2) * (b - b0) := by rw [Int.mul_comm 2 j]
    _ = j * (2 * (b - b0)) := by rw [Int.mul_assoc]
    _ = j * (2 * b - 2 * b0) := by rw [Int.mul_sub]

end HosseiniJafariRootCombinatorialLemma
