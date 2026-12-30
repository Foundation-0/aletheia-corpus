import PCurvature.Hull.Discs.Sizes

noncomputable section
namespace PCurvatureTheory.Hull.Discs
open Finset NumberField Real
open scoped Matrix

variable {F : Type} [Field F] {D a ρ β : F} {M K j k n : ℕ} {ε r : ℝ}

def strip (M : ℕ) (a ρ β : F) (j k n : ℕ) : Matrix (Fin M) (Fin M) F :=
  (band M k (k + n)).map ((↑) : ℤ → F) * (rem M β n * ((band M j (j + n)).map ((↑) : ℤ → F) * (rem M (a + ρ) n * (rem M a (k + n) - rem M a k))))

def block (a ρ β : F) (j k n : ℕ) : Matrix (Fin n) (Fin n) F :=
  turn n (-k) * aff n (-0 / β) β⁻¹ * turn n j * aff n 0 β * turn n (-j) * aff n (-a / ρ) ρ⁻¹ * turn n k

def place (M k : ℕ) (d : Matrix (Fin n) (Fin n) F) : Matrix (Fin M) (Fin M) F := shift (F := F) M n k * d * (shift (F := F) M n k)ᵀ

theorem strip_eq (hρ : ρ ≠ 0) (hβ : β ≠ 0) (hj : j + n ≤ M) (hk : k + n ≤ M) :
    strip M a ρ β j k n = place M k (block a ρ β j k n) * β ^ j • aff M a ρ := by
  have h : aff M a ρ * (rem M a (k + n) - rem M a k) = shift (F := F) M n k * ((shift (F := F) M n k)ᵀ * aff M a ρ) := by
    rw [← Matrix.mul_assoc, shift_mul_transpose, sub_mul, mul_sub, ← aff_mul_rem, ← aff_mul_rem, mul_zero, add_zero]
  have h' (Z : Matrix (Fin n) (Fin M) F) := rem_mul_strip (a := 0) hβ hj (Y := shift (F := F) M n j * Z) (Z := β ^ j • aff n 0 β * Z)
    (by rw [← Matrix.mul_assoc, aff_zero_mul_shift hj, Matrix.mul_assoc])
  rw [zero_add] at h'
  rw [strip, rem_mul_strip hρ hk h, discs_lemma1 hj, h', discs_lemma1 hk]
  simp only [place, block, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]

structure Clears (D a ρ : F) : Prop where
  ne_zero : ρ ≠ 0
  integral : IsIntegral ℤ D
  mul : ∀ x ∈ ({a, ρ, -a / ρ, ρ⁻¹} : Set F), IsIntegral ℤ (D * x)

variable [NumberField F]

theorem Clears.alike (h : Clears D a ρ) : ∃ c ≥ (0 : ℝ), ∀ n : ℕ,
    Alike (D ^ n) (exp (c * n)) (aff n a ρ) 1 ∧ Alike (D ^ n) (exp (c * n)) (aff n (-a / ρ) ρ⁻¹) 1 := by
  obtain ⟨c, hc, h1, h2⟩ : ∃ c ≥ (0 : ℝ), 1 + (house a + house ρ) ≤ c ∧ 1 + (house (-a / ρ) + house ρ⁻¹) ≤ c := directed_of₃ (· ≤ ·) _ _ _
  refine ⟨c, hc, fun n => ?_⟩
  have k : Digits (D ^ n) (exp (c * n)) (aff n a ρ) := (digits_aff h.integral (h.mul _ (by simp)) (h.mul _ (by simp))).mono (by gcongr)
  have k' : Digits (D ^ n) (exp (c * n)) (aff n (-a / ρ) ρ⁻¹) := (digits_aff h.integral (h.mul _ (by simp)) (h.mul _ (by simp))).mono (by gcongr)
  exact ⟨.of_inv (aff_inv_mul h.ne_zero) k k', .of_inv (mul_eq_one_comm.1 (aff_inv_mul h.ne_zero)) k' k⟩

theorem alike_block (h : Clears D a ρ) (hβ : Clears D 0 β) (hε : 0 < ε) :
    ∃ c ≥ (0 : ℝ), ∀ M n j k : ℕ, j ≤ M → k ≤ M → Alike (D ^ (3 * n)) (exp (ε * M + c * n)) (block a ρ β j k n) 1 := by
  obtain ⟨c, _, h⟩ := h.alike
  obtain ⟨c', _, h'⟩ := hβ.alike
  obtain ⟨u, _, hu⟩ := digits_turn (F := F) (ε := ε / 4) (by positivity)
  refine ⟨c + 2 * c' + 4 * u, by positivity, fun M n j k hj hk => ?_⟩
  replace hu (j : ℤ) (hj : j.natAbs ≤ M) : Digits (1 : F) (exp (ε / 4 * M + u * n)) (turn n j) := (hu n j).mono (by gcongr)
  have up (k : ℕ) (hk : k ≤ M) := Alike.of_inv (mul_eq_one_comm.1 (turn_mul_neg k)) (hu k (by simpa)) (hu (-k) (by simpa))
  have down (k : ℕ) (hk : k ≤ M) := Alike.of_inv (turn_mul_neg k) (hu (-k) (by simpa)) (hu k (by simpa))
  have mul {D D' r r'} {A B : Matrix (Fin n) (Fin n) F} (h : Alike D (exp r) A 1) (h' : Alike D' (exp r') B 1) :
      Alike (D * D') (exp (r + r')) (A * B) 1 := exp_add r r' ▸ (h.mul_right B).trans (by rwa [one_mul])
  convert mul (mul (mul (mul (mul (mul (down k hk) (h' n).2) (up j hj)) (h' n).1) (down j hj)) (h n).2) (up k hk) using 1
  · ring
  · congr 1; ring
  · rfl

theorem alike_place {n : ℕ → ℕ} {d : ∀ l, Matrix (Fin (n l)) (Fin (n l)) F} (hM : ∑ l ∈ range K, n l = M) (h : ∀ l ∈ range K, Alike D r (d l) 1) :
    Alike D (K * r) (∑ l ∈ range K, place M (∑ i ∈ range l, n i) (d l)) 1 := by
  choose! u e h h' using h
  have le {l l'} (h : l < l') : ∑ i ∈ range l, n i + n l ≤ ∑ i ∈ range l', n i := sum_range_succ n l ▸ sum_le_sum_of_subset (range_mono h)
  have digits {d : ∀ l, Matrix (Fin (n l)) (Fin (n l)) F} (h : ∀ l ∈ range K, Digits D r (d l)) :
      Digits D (K * r) (∑ l ∈ range K, place M (∑ i ∈ range l, n i) (d l)) := by
    simpa [place] using Digits.sum fun l hl =>
      ((digits_shift (M := M) (k := ∑ i ∈ range l, n i)).mul (h l hl)).mul (digits_transpose (M := M) (k := ∑ i ∈ range l, n i))
  refine .of_inv ?_ (digits fun l hl => by simpa [e l hl] using h l hl) (digits h')
  have : ∑ l ∈ range K, (rem M (0 : F) (∑ i ∈ range (l + 1), n i) - rem M 0 (∑ i ∈ range l, n i)) = 1 := by
    rw [sum_range_sub fun l => rem M (0 : F) (∑ i ∈ range l, n i), hM]
    simp [rem_zero]
  rw [sum_mul_sum, ← this]
  refine sum_congr rfl fun l hl => (sum_eq_single_of_mem l hl fun l' hl' ne => ?_).trans ?_
  · have : (shift (F := F) M (n l) (∑ i ∈ range l, n i))ᵀ * shift (F := F) M (n l') (∑ i ∈ range l', n i) = 0 := by
      ext q p
      refine (transpose_mul_shift (hM ▸ le (mem_range.1 hl')) q p).trans (ite_eq_right ?_)
      rcases ne.lt_or_gt with h | h <;> have := le h <;> omega
    simp only [place, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ᵀ, this]; simp
  · have : (shift (F := F) M (n l) (∑ i ∈ range l, n i))ᵀ * shift (F := F) M (n l) (∑ i ∈ range l, n i) = 1 := by
      ext q p
      rw [transpose_mul_shift (hM ▸ le (mem_range.1 hl))]
      simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
    simp only [place, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ᵀ, this, Matrix.one_mul, e l hl, mul_one, ← Matrix.mul_assoc _ (u l).val, Units.inv_mul, Matrix.one_mul,
      shift_mul_transpose, sum_range_succ]

end PCurvatureTheory.Hull.Discs
