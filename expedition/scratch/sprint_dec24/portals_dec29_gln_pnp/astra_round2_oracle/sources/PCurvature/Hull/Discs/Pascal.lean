import PCurvature.Hull.Discs.Defs

noncomputable section
namespace PCurvatureTheory.Hull.Discs
open Polynomial Finset
open scoped Matrix

variable {R F κ : Type} [CommRing R] [Field F] {M l m n k : ℕ}

def cols (m n : ℕ) (f : ℕ → R[X]) : Matrix (Fin m) (Fin n) R := .of fun q p => (f p).coeff q

def aff (n : ℕ) (a ρ : R) := cols n n fun p => (C a + C ρ * X) ^ p

def shift (m n k : ℕ) : Matrix (Fin m) (Fin n) F := cols m n fun p => X ^ (k + p)

def power (n : ℕ) (k : ℤ) : F[X] := ∑ e ∈ range n, C ((Ring.choose k e : ℤ) : F) * (X - 1) ^ e

def turn (n : ℕ) (k : ℤ) : Matrix (Fin n) (Fin n) F := cols n n fun p => power n (k + p)

theorem cols_congr {f g : ℕ → R[X]} (h : ∀ p < n, f p = g p) : cols m n f = cols m n g := by ext q p; simp [cols, h p p.2]

theorem cols_X_pow : cols n n (X ^ ·) = (1 : Matrix _ _ R) := by ext q p; simp [cols, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem sum_coeff_smul {f : R[X]} (h : f.degree < m) : ∑ i : Fin m, f.coeff i • X ^ i.1 = f := by
  rw [sum_fin (fun i (a : R) => a • (X : R[X]) ^ i) (by simp) h]
  simp only [smul_X_eq_monomial, sum_monomial_eq]

theorem cols_mul {f g : ℕ → R[X]} (L : R[X] →ₗ[R] R[X]) (hf : ∀ p, f p = L (X ^ p)) (hg : ∀ p < n, (g p).degree < m) :
    cols l m f * cols m n g = cols l n fun p => L (g p) := by
  ext q p
  simp only [cols, Matrix.mul_apply, Matrix.of_apply]
  conv_rhs => rw [← sum_coeff_smul (hg p p.2)]
  simp [hf, mul_comm]

theorem degree_comp_lt {f : R[X]} (h : f.degree < n) (a ρ : R) : (f.comp (C a + C ρ * X)).degree < n := by
  obtain rfl | h0 := eq_or_ne f 0
  · simp
  have : (C a + C ρ * X).natDegree ≤ 1 := add_comm (C a) _ ▸ natDegree_linear_le
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_comp_le.trans_lt ?_))
  grw [this, mul_one]
  exact (natDegree_lt_iff_degree_lt h0).2 h

theorem degree_X_pow_lt (h : k < n) : (X ^ k : R[X]).degree < n := (degree_X_pow_le k).trans_lt (Nat.cast_lt.2 h)

theorem degree_aff_lt (h : k < n) (a ρ : R) : ((C a + C ρ * X) ^ k : R[X]).degree < n := by
  simpa only [X_pow_comp] using degree_comp_lt (degree_X_pow_lt h) a ρ

theorem degree_mod_lt (f : F[X]) (b : F) : (f %ₘ (X - C b) ^ n).degree < n := by
  simpa using degree_modByMonic_lt f ((monic_X_sub_C b).pow n)

theorem mod_eq {f g : F[X]} {b : F} (hg : g.degree < n) (h : (X - C b) ^ n ∣ f - g) : f %ₘ (X - C b) ^ n = g := by
  have hm := (monic_X_sub_C b).pow n
  rw [modByMonic_eq_of_dvd_sub hm h, modByMonic_eq_self_iff hm]
  simpa using hg

variable {f : ℕ → F[X]} {a b ρ : F}

theorem aff_mul_cols (h : ∀ p < n, (f p).degree < m) : aff m a ρ * cols m n f = cols m n fun p => (f p).comp (C a + C ρ * X) :=
  cols_mul (aeval (C a + C ρ * X)).toLinearMap (by simp) h

theorem rem_eq_cols : rem M b n = cols M M fun p => X ^ p %ₘ (X - C b) ^ n := rfl

theorem rem_mul_cols (h : ∀ p < n, (f p).degree < m) : rem m b k * cols m n f = cols m n fun p => f p %ₘ (X - C b) ^ k :=
  cols_mul (modByMonicHom ((X - C b) ^ k)) (fun _ => rfl) h

theorem shift_mul_cols (h : ∀ p < n, (f p).degree < m) : shift (F := F) l m k * cols m n f = cols l n fun p => X ^ k * f p :=
  cols_mul (LinearMap.mulLeft F (X ^ k)) (pow_add _ _) h

theorem cols_mul_shift (h : k + n ≤ m) : cols l m f * shift (F := F) m n k = cols l n fun p => f (k + p) := by
  ext q p
  rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨k + p, by omega⟩] <;> simp +contextual [cols, shift, coeff_X_pow, Fin.ext_iff]

theorem aff_zero_one : aff n (0 : R) 1 = 1 := by simpa [aff] using cols_X_pow

theorem aff_inv_mul (hρ : ρ ≠ 0) : aff n (-a / ρ) ρ⁻¹ * aff n a ρ = 1 := by
  rw [← cols_X_pow]
  refine (aff_mul_cols fun p hp => degree_aff_lt hp a ρ).trans (cols_congr fun p _ => ?_)
  simp only [pow_comp, add_comp, mul_comp, C_comp, X_comp, mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hρ]
  simp [hρ]

theorem aff_mul_rem : aff M a ρ * rem M (a + ρ * b) n = rem M b n * aff M a ρ := by
  rw [rem_eq_cols, aff_mul_cols fun _ hp => degree_modByMonic_le_left.trans_lt (degree_X_pow_lt hp), aff, rem_mul_cols fun p hp => degree_aff_lt hp a ρ]
  refine cols_congr fun p _ => (mod_eq (degree_comp_lt (degree_mod_lt _ _) a ρ) ?_).symm
  rw [modByMonic_eq_sub_mul_div, sub_comp, X_pow_comp, sub_sub_cancel, mul_comp, pow_comp]
  exact (pow_dvd_pow_of_dvd ⟨C ρ, by simp only [sub_comp, X_comp, C_comp]; rw [C_add, C_mul]; ring⟩ n).mul_right _

theorem rem_eq (hρ : ρ ≠ 0) : rem M (a + ρ * b) n = aff M (-a / ρ) ρ⁻¹ * (rem M b n * aff M a ρ) := by
  rw [← aff_mul_rem, ← mul_assoc, aff_inv_mul hρ, one_mul]

theorem aff_mul_shift_zero (h : n ≤ M) : aff M a ρ * shift (F := F) M n 0 = shift (F := F) M n 0 * aff n a ρ := by
  rw [aff, aff, cols_mul_shift (by omega), shift_mul_cols fun p hp => degree_aff_lt hp a ρ]
  simp

theorem aff_zero_mul_shift (h : k + n ≤ M) : aff M 0 ρ * shift (F := F) M n k = shift (F := F) M n k * ρ ^ k • aff n 0 ρ := by
  rw [Matrix.mul_smul, aff, aff, cols_mul_shift h, shift_mul_cols fun p hp => degree_aff_lt hp 0 ρ]
  ext q p
  simp only [cols, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, ← coeff_C_mul, C_0, C_pow]
  ring_nf

theorem rem_zero : rem M (0 : F) n = .diagonal fun p => if p.1 < n then 1 else 0 := by
  ext q p
  have : X ^ p.1 %ₘ (X - C (0 : F)) ^ n = if p.1 < n then X ^ p.1 else 0 := by
    split_ifs with h
    exacts [mod_eq (degree_X_pow_lt h) (by simp), mod_eq (by simp) (by simpa using pow_dvd_pow (X : F[X]) (not_lt.1 h))]
  rw [rem, Matrix.of_apply, this, Matrix.diagonal_apply]
  split_ifs <;> simp [coeff_X_pow] <;> omega

theorem shift_mul_transpose : shift (F := F) M n k * (shift (F := F) M n k)ᵀ = rem M 0 (k + n) - rem M 0 k := by
  ext q p
  simp only [rem_zero, Matrix.mul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.transpose_apply, shift, cols, Matrix.of_apply, coeff_X_pow]
  by_cases h : k ≤ q.1 ∧ q.1 < k + n
  · rw [Fintype.sum_eq_single ⟨q - k, by omega⟩] <;> grind
  · rw [sum_eq_zero] <;> grind

theorem transpose_mul_shift (h : l + m ≤ M) (q p) :
    ((shift (F := F) M n k)ᵀ * shift (F := F) M m l) q p = if l + p.1 = k + q.1 then 1 else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single ⟨l + p, by omega⟩] <;> simp +contextual [cols, shift, coeff_X_pow, Fin.ext_iff]

theorem degree_power_lt (j : ℤ) : (power n j : F[X]).degree < n := by
  refine mem_degreeLT.1 (sum_mem fun e he => ?_)
  rw [C_mul', ← C_1]
  exact Submodule.smul_mem _ _ (mem_degreeLT.2 (by simpa [-map_one] using he))

theorem X_mul_power (j : ℤ) : X * power (n + 1) j - power (n + 1) (j + 1) = (X - 1) ^ (n + 1) * C ((Ring.choose j n : ℤ) : F) := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power, power] at ih ⊢
    rw [sum_range_succ _ (n + 1), sum_range_succ _ (n + 1), Ring.choose_succ_succ, Int.cast_add, C_add]
    linear_combination ih

theorem X_pow_mul_power (j : ℤ) : (X ^ k * power n j) %ₘ (X - C (1 : F)) ^ n = power n (k + j) := by
  refine mod_eq (degree_power_lt _) ?_
  obtain _ | n := n
  · simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [C_1] at ih ⊢
    convert (ih.mul_left X).add (Dvd.intro _ (X_mul_power (k + j)).symm) using 1
    push_cast; rw [add_right_comm]; ring

theorem X_pow_mod : X ^ k %ₘ (X - C (1 : F)) ^ n = power n k := by
  obtain _ | n := n
  · simp [power]
  have : (power (n + 1) 0 : F[X]) = 1 := by simp [power, sum_range_succ']
  simpa [this] using X_pow_mul_power (F := F) (n := n + 1) (k := k) 0

theorem turn_mul_neg (k : ℕ) : turn (F := F) n k * turn (F := F) n (-k) = 1 := by
  rw [turn, turn, cols_mul (modByMonicHom ((X - C 1) ^ n) ∘ₗ LinearMap.mulLeft F (X ^ k)) (fun p => ?_) fun _ _ => degree_power_lt _, ← cols_X_pow]
  · refine cols_congr fun p hp => (X_pow_mul_power _).trans ?_
    rw [add_neg_cancel_left, ← X_pow_mod]
    exact mod_eq (degree_X_pow_lt hp) (by simp)
  · rw [← Nat.cast_add, ← X_pow_mod, pow_add]; rfl

theorem band_eq : (band M k l).map (↑) = cols M M fun p => (X ^ k * power (min l M - k) (p - k) : F[X]) := by
  ext q p
  refine (coeff_map (Int.castRingHom F) _).symm.trans ?_
  simp only [cols, power, Matrix.of_apply]
  congr 1
  simp [Polynomial.map_sum]

theorem discs_lemma1 (h : k + n ≤ M) (Z : Matrix (Fin n) κ F) :
    (band M k (k + n)).map ((↑) : ℤ → F) * (shift (F := F) M n 0 * Z) = shift (F := F) M n k * (turn (F := F) n (-k) * Z) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, band_eq, cols_mul_shift (by omega), turn, shift_mul_cols fun _ _ => degree_power_lt _]
  simp [h, neg_add_eq_sub]

theorem rem_mul_strip (hρ : ρ ≠ 0) (h : k + n ≤ M) {Y : Matrix (Fin M) κ F} {Z : Matrix (Fin n) κ F} (e : aff M a ρ * Y = shift (F := F) M n k * Z) :
    rem M (a + ρ) n * Y = shift (F := F) M n 0 * (aff n (-a / ρ) ρ⁻¹ * (turn (F := F) n k * Z)) := by
  have : rem M (1 : F) n * shift (F := F) M n k = shift (F := F) M n 0 * turn (F := F) n k := by
    rw [rem_eq_cols, cols_mul_shift h, turn, shift_mul_cols fun _ _ => degree_power_lt _]
    simp only [X_pow_mod]; simp
  conv_lhs => rw [← mul_one ρ]
  rw [rem_eq hρ, Matrix.mul_assoc, Matrix.mul_assoc, e, ← Matrix.mul_assoc (rem M (1 : F) n), this]
  simp only [← Matrix.mul_assoc, aff_mul_shift_zero (le_of_add_le_right h)]

end PCurvatureTheory.Hull.Discs
