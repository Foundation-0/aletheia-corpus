import AbcConjecture.NumberFields.Effective.Certificate.Statement

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Cert.CertificateElimination
open AbcNumberFields.E.Cert
open WittJetsTheory WittJetsTheory.Count

theorem countOf : CountOf := by
  intro n q b c' hb hc' l p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  unfold mB at hT ⊢
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h4' : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have hT0 : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with hzdef
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [hzdef, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have hz0 : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have hz1 : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 hz0.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) hz1 two_ne_zero
  have hxT : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, hFt⟩ := F_ne (n := n) (m := m) hp hx1
  set F := mass (n := n) (m := m) (z ^ 2) (jetSigmaWeight p) (fun _ => True) with hFdef
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * mass (m := m) (z ^ 2) (jetSigmaWeight p)
      (fun a => a.wt (jetTowerWeight p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := mass_low (l := l) hp hxT hT i
    apply cancel l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h4']
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * mass (m := m) (z ^ 2) (jetSigmaWeight p) (fun a => a.wt (jetTowerWeight p i) < l * T))
        = 2 ^ (l + b) * mass (m := m) (z ^ 2) (jetSigmaWeight p) (fun a => a.wt (jetTowerWeight p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * mass (m := m) (z ^ 2) (jetSigmaWeight p)
          (fun a => a.wt (jetTowerWeight p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * mass (m := m) (z ^ 2) (jetSigmaWeight p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (jetTowerWeight p i)) ≤ 2 * F := by
    intro i
    have hu := mass_up (u := h + c') hp hz h4.le i
    apply cancel h
    have hmono := mass_mono (m := m) (z ^ 2) (jetSigmaWeight p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (jetTowerWeight p i))
      (B := fun a => 2 * (h + c') * T < a.wt (jetTowerWeight p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * mass (m := m) (z ^ 2) (jetSigmaWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (jetTowerWeight p i)))
        = 2 ^ (h + c') * mass (m := m) (z ^ 2) (jetSigmaWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (jetTowerWeight p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * mass (m := m) (z ^ 2) (jetSigmaWeight p)
          (fun a => 2 * (h + c') * T < a.wt (jetTowerWeight p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h4', ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have t3 : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * mass (m := m) (z ^ 2) (jetVariableWeight p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wy p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := mass_pole (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := mass_mono (m := m) (z ^ 2) (jetVariableWeight p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wy p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wy p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := mass (m := m) (z ^ 2) (jetVariableWeight p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (wy p i0)) with hS
    have hE2 : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply cancel (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * mass (m := m) (z ^ 2) (jetVariableWeight p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (wy p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass (m := m) (z ^ 2) (jetSigmaWeight p)
      (fun a => a.wt (jetTowerWeight p i) < l * T)) ≤ F := by
    apply cancel b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass (m := m) (z ^ 2) (jetSigmaWeight p)
          (fun a => a.wt (jetTowerWeight p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * mass (m := m) (z ^ 2) (jetSigmaWeight p)
          (fun a => a.wt (jetTowerWeight p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass (m := m) (z ^ 2) (jetSigmaWeight p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (jetTowerWeight p i))) ≤ F := by
    apply cancel c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, mass (m := m) (z ^ 2) (jetSigmaWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (jetTowerWeight p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * mass (m := m) (z ^ 2) (jetSigmaWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (jetTowerWeight p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have s3 : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass (m := m) (z ^ 2) (jetVariableWeight p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wy p i0))) ≤ F := by
    apply cancel c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass (m := m) (z ^ 2)
          (jetVariableWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wy p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * mass (m := m) (z ^ 2)
          (jetVariableWeight p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wy p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => t3 e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [tsum_half]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) s3
  have h34 : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 hFt (by norm_num)
  by_contra hne
  push Not at hne
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, mass (m := m) (z ^ 2) (jetSigmaWeight p)
          (fun a => a.wt (jetTowerWeight p i) < l * T)
        + ∑ i : Fin n, mass (m := m) (z ^ 2) (jetSigmaWeight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (jetTowerWeight p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass (m := m) (z ^ 2) (jetVariableWeight p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (wy p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd h34 (not_lt.2 this)


end AbcNumberFields.E.Cert.CertificateElimination
