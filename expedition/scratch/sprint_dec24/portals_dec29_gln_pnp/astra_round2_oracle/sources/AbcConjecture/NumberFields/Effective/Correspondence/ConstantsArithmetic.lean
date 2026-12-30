import AbcConjecture.NumberFields.Effective.Correspondence.MainStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.EffectiveCorrespondence
namespace PNum1

theorem one_le_real_pow (a : ℝ) (ha : 1 ≤ a) : ∀ n : ℕ, 1 ≤ a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ]
    have := one_le_real_pow a ha n
    nlinarith

theorem two_le_X (b : ℕ) (hb : 1 ≤ b) : (2 : ℝ) ≤ (2 * (b : ℝ)) ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [pow_succ]
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : (2 : ℝ) ≤ 2 * ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ (2 * ((c + 1 : ℕ) : ℝ)) ^ c := one_le_real_pow _ (by linarith) c
  nlinarith

theorem dictionaryConst_nonneg (b : ℕ) : 0 ≤ dictionaryConst b := by
  have h : 0 ≤ cTot b (c0 b) := by unfold cTot cA cV; positivity
  unfold dictionaryConst
  have := le_max_right (max (max (letterTConst b (c0 b)) (letterCConst b (c0 b))) (cCirc b (c0 b))) (cTot b (c0 b))
  linarith

theorem dictionaryConst_le (b : ℕ) (hb : 1 ≤ b) : dictionaryConst b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
  have hB : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hX := two_le_X b hb
  have hc0 : |c0 b| = 65 * (b : ℝ) + 5 := by
    unfold c0
    rw [abs_of_nonneg (by positivity)]
    ring
  have hB2 : (b : ℝ) ≤ (b : ℝ) ^ 2 := by nlinarith
  have f1 : (b : ℝ) * (2 * (b : ℝ)) ^ b ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_right hB2 (by linarith)
  have f0 : (b : ℝ) ^ 2 * 2 ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have f2 : 2 * (b : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have f3 : (2 : ℝ) ≤ (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by linarith
  have hT : cTot b (c0 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [cTot, cA, cV, hc0]; nlinarith
  have hCi : cCirc b (c0 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [cCirc, cTot, cokernelConst, cA, cLo, cV, hc0]; nlinarith
  have hLT : letterTConst b (c0 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [letterTConst, cCirc, cTot, cokernelConst, cCnt, layerCountConst, cA, cLo, cV, hc0]; nlinarith
  have hLC : letterCConst b (c0 b) ≤ 1600 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b := by
    simp only [letterCConst, cCirc, cTot, cokernelConst, cCnt, layerCountConst, cA, cLo, cV, hc0]; nlinarith
  have hmax := max_le (max_le (max_le hLT hLC) hCi) hT
  unfold dictionaryConst
  nlinarith

theorem eps_bounds (b k : ℕ) (hk : 1 ≤ k) : 0 < epsOf b k ∧ epsOf b k ≤ 1 ∧
    100 * ((b : ℝ) + 1) * epsOf b k ≤ 1 ∧ dictionaryConst b * k * epsOf b k ≤ 1 / k := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc := dictionaryConst_nonneg b
  have hck : 0 ≤ dictionaryConst b * k := mul_nonneg hc (by linarith)
  have hc1 : 0 < dictionaryConst b * k + 1 := by linarith
  have hp : (0 : ℝ) < 100 * ((b : ℝ) + 1) := by positivity
  have h1 : 0 < 1 / (100 * ((b : ℝ) + 1)) := by positivity
  have h2 : 0 < (1 / (k : ℝ)) / (dictionaryConst b * k + 1) := div_pos (by positivity) hc1
  have e0 : 0 < epsOf b k := by unfold epsOf; exact lt_min one_pos (lt_min h1 h2)
  have e1 : epsOf b k ≤ 1 := by unfold epsOf; exact min_le_left _ _
  have e2 : epsOf b k ≤ 1 / (100 * ((b : ℝ) + 1)) := by
    unfold epsOf; exact (min_le_right _ _).trans (min_le_left _ _)
  have e3 : epsOf b k ≤ (1 / (k : ℝ)) / (dictionaryConst b * k + 1) := by
    unfold epsOf; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e0, e1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left e2 hp.le
    rwa [mul_one_div_cancel hp.ne'] at this
  · have h3 := mul_le_mul_of_nonneg_left e3 hck
    have h4 : dictionaryConst b * k * ((1 / (k : ℝ)) / (dictionaryConst b * k + 1)) ≤ 1 / k := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      have : (0 : ℝ) ≤ 1 / k := by positivity
      nlinarith
    linarith

def eN (b k : ℕ) : ℕ := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
def aN (b n k : ℕ) : ℕ := 4 * n * (5 + (b + 2) * eN b k + 2 * b)
def hN (b n k : ℕ) : ℕ := (3 ^ (25 + b) * eN b k ^ (b + 2)) ^ (8 * n ^ 2)
def yN (b n k : ℕ) : ℕ := 7 * n * hN b n k * b * eN b k ^ 3 * aN b n k ^ 2

theorem dictionaryNatBound_eq (b n k : ℕ) :
    dictionaryNatBound b n k = 100 * b * n * eN b k ^ 3 * aN b n k * yN b n k ^ (2 * b) + 100 := rfl

theorem pm {a a' m m' : ℕ} (ha : 1 ≤ a) (h : a ≤ a') (hm : m ≤ m') : a ^ m ≤ a' ^ m' :=
  le_trans (Nat.pow_le_pow_left h m) (Nat.pow_le_pow_right (by omega) hm)

section mono
variable {b b' n n' k k' : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : 1 ≤ k) (hbb : b ≤ b') (hnn : n ≤ n') (hkk : k ≤ k')
include hb hk in
theorem constE_pos : 0 < eN b k := by
  unfold eN
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos b)) (by omega)) (Nat.succ_pos _)
include hb hbb hkk in
theorem constE_mono : eN b k ≤ eN b' k' := by
  unfold eN
  have hx : (2 * b) ^ b ≤ (2 * b') ^ b' := pm (by omega) (by omega) hbb
  gcongr
include hb hk hbb hnn hkk in
theorem constA_mono : aN b n k ≤ aN b' n' k' := by
  unfold aN
  have := constE_mono hb hbb hkk
  gcongr
include hb hn hk in
theorem constA_pos : 0 < aN b n k := by
  unfold aN
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by positivity)
include hb hk in
theorem constH_pos : 0 < hN b n k := by
  unfold hN
  exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (constE_pos hb hk) _)) _
include hb hk hbb hnn hkk in
theorem hN_le_hN : hN b n k ≤ hN b' n' k' := by
  unfold hN
  have h1 : 3 ^ (25 + b) ≤ 3 ^ (25 + b') := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : eN b k ^ (b + 2) ≤ eN b' k' ^ (b' + 2) := pm (constE_pos hb hk) (constE_mono hb hbb hkk) (by omega)
  have h3 : 3 ^ (25 + b) * eN b k ^ (b + 2) ≤ 3 ^ (25 + b') * eN b' k' ^ (b' + 2) := Nat.mul_le_mul h1 h2
  have h4 : 8 * n ^ 2 ≤ 8 * n' ^ 2 := by gcongr
  exact pm (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (constE_pos hb hk) _)) h3 h4
include hb hn hk in
theorem yN_pos : 0 < yN b n k := by
  unfold yN
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega))
    (constH_pos hb hk)) (by omega)) (pow_pos (constE_pos hb hk) _)) (pow_pos (constA_pos hb hn hk) _)
include hb hn hk hbb hnn hkk in
theorem yN_le : yN b n k ≤ yN b' n' k' := by
  unfold yN
  have h1 := hN_le_hN (n := n) (n' := n') hb hk hbb hnn hkk
  have h2 := constE_mono hb hbb hkk
  have h3 := constA_mono hb hk hbb hnn hkk
  gcongr
include hb hn hk hbb hnn hkk in
theorem dictionaryNatBound_le_main : dictionaryNatBound b n k ≤ dictionaryNatBound b' n' k' := by
  rw [dictionaryNatBound_eq, dictionaryNatBound_eq]
  have h2 := constE_mono hb hbb hkk
  have h3 := constA_mono hb hk hbb hnn hkk
  have h4 : yN b n k ^ (2 * b) ≤ yN b' n' k' ^ (2 * b') :=
    pm (yN_pos hb hn hk) (yN_le hb hn hk hbb hnn hkk) (by omega)
  gcongr
end mono

theorem dictionaryNatBound_zero (b n k : ℕ) (h : b * n * k = 0) : dictionaryNatBound b n k = 100 := by
  rw [dictionaryNatBound_eq]
  rcases Nat.mul_eq_zero.1 h with h | h
  · rcases Nat.mul_eq_zero.1 h with h | h <;> simp [h]
  · simp [h, eN]

theorem computable_nat_add {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x + g x :=
  Primrec.nat_add.to_comp.comp hf hg
theorem computable_mul₂ {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x * g x :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem cpow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun x => f x ^ g x :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_nat_const (c : ℕ) : Computable fun _ : ℕ => c := Computable.const c

end PNum1

open PNum1 in
theorem dictionaryConstantBound_holds : DictionaryConstantBound :=
  ⟨fun b hb => ⟨dictionaryConst_nonneg b, dictionaryConst_le b hb⟩, fun b k hk => eps_bounds b k hk⟩

open PNum1 in
theorem dictionaryBoundMonotone_holds : DictionaryBoundMonotone := by
  intro b b' n n' k k' hbb hnn hkk
  by_cases h : b * n * k = 0
  · rw [dictionaryNatBound_zero b n k h, dictionaryNatBound_eq]
    exact Nat.le_add_left _ _
  · have hb : 1 ≤ b := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h0 => h (by simp [h0]))
    exact dictionaryNatBound_le_main hb hn hk hbb hnn hkk

open PNum1 in
theorem compF : DictionaryBoundComputable := by
  have hid : Computable fun k : ℕ => k := Computable.id
  have hb : Computable fun k : ℕ => k ^ 2 := cpow hid (computable_const₂ 2)
  have hE : Computable fun k : ℕ => eN (k ^ 2) k := by
    have h := computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_const₂ 100) (computable_add₂ hb (computable_const₂ 1))) hid)
      (computable_add₂ (computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_const₂ (10 ^ 4)) (cpow hb (computable_const₂ 2))) (cpow (computable_mul₃ (computable_const₂ 2) hb) hb)) hid) (computable_const₂ 1))
    exact h
  have hA : Computable fun k : ℕ => aN (k ^ 2) k k := by
    have h := computable_mul₃ (computable_mul₃ (computable_const₂ 4) hid) (computable_add₂ (computable_add₂ (computable_const₂ 5) (computable_mul₃ (computable_add₂ hb (computable_const₂ 2)) hE)) (computable_mul₃ (computable_const₂ 2) hb))
    exact h
  have hH : Computable fun k : ℕ => hN (k ^ 2) k k := by
    have h := cpow (computable_mul₃ (cpow (computable_const₂ 3) (computable_add₂ (computable_const₂ 25) hb)) (cpow hE (computable_add₂ hb (computable_const₂ 2))))
      (computable_mul₃ (computable_const₂ 8) (cpow hid (computable_const₂ 2)))
    exact h
  have hY : Computable fun k : ℕ => yN (k ^ 2) k k := by
    have h := computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_const₂ 7) hid) hH) hb) (cpow hE (computable_const₂ 3))) (cpow hA (computable_const₂ 2))
    exact h
  have h := computable_add₂ (computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_const₂ 100) hb) hid) (cpow hE (computable_const₂ 3))) hA)
    (computable_const₂ 100)
  have h' : Computable fun k : ℕ =>
      100 * k ^ 2 * k * eN (k ^ 2) k ^ 3 * aN (k ^ 2) k k * yN (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    have h2 := computable_add₂ (computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_mul₃ (computable_const₂ 100) hb) hid) (cpow hE (computable_const₂ 3))) hA)
      (cpow hY (computable_mul₃ (computable_const₂ 2) hb))) (computable_const₂ 100)
    exact h2
  have heq : dictionaryUniformBound = fun k : ℕ =>
      100 * k ^ 2 * k * eN (k ^ 2) k ^ 3 * aN (k ^ 2) k k * yN (k ^ 2) k k ^ (2 * k ^ 2) + 100 := by
    funext k; exact dictionaryNatBound_eq (k ^ 2) k k
  unfold DictionaryBoundComputable
  rw [heq]
  exact h'

end AbcNumberFields.E.EffectiveCorrespondence
