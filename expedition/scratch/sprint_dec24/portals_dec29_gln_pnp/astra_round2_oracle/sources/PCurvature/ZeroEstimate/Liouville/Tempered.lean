import PCurvature.Basic.Denominators.IntegralityByValuations
import Mathlib.NumberTheory.NumberField.House

namespace PCurvatureTheory.Zero
open NumberField Finset
variable {F κ κ' μ : Type*} [Field F] [NumberField F] {N : κ → ℕ} {x y : κ → F}

def Tempered (N : κ → ℕ) (x : κ → F) : Prop :=
  ∃ C : ℕ, ∀ n, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ n ∧ ∀ i, N i < n → IsIntegral ℤ (D * x i) ∧ house (x i) ≤ (C : ℝ) ^ n

namespace Tempered

theorem mk (h : ∃ C : ℕ, ∀ n, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ n ∧ ∀ i, N i < n → IsIntegral ℤ (D * x i))
    {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i, house (x i) ≤ r ^ (N i + 1)) : Tempered N x := by
  obtain ⟨C, h⟩ := h
  obtain ⟨E, hE⟩ := exists_nat_ge r
  refine ⟨C + E + 1, fun n => ?_⟩
  obtain ⟨D, pos, le, h⟩ := h n
  refine ⟨D, pos, le.trans (by gcongr; omega), fun i hi => ⟨h i hi, (hx i).trans ((pow_le_pow_left₀ hr hE _).trans ?_)⟩⟩
  exact_mod_cast pow_le_pow (by omega) (by omega) hi

theorem const (c : F) : Tempered N fun _ => c := by
  obtain ⟨M, pos, h⟩ := Den.exists_int ((IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (Algebra.IsAlgebraic.isAlgebraic c))
  have := house_nonneg c
  exact mk ⟨M, fun n => ⟨M ^ n, by positivity, le_rfl, fun i hi => Den.int_dvd h (dvd_pow_self _ (by omega))⟩⟩
    (r := house c + 1) (by linarith) fun i => le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))

theorem add : Tempered N x → Tempered N y → Tempered N fun i => x i + y i := by
  rintro ⟨C, h⟩ ⟨C', h'⟩
  choose D pos le h using h
  choose D' pos' le' h' using h'
  refine mk ⟨C * C', fun n => ⟨D n * D' n, mul_pos (pos n) (pos' n), mul_pow C C' n ▸ Nat.mul_le_mul (le n) (le' n), fun i hi => ?_⟩⟩
    (r := C + C') (by positivity) fun i => ?_
  · rw [mul_add]
    exact (Den.int_dvd (h n i hi).1 (dvd_mul_right _ _)).add (Den.int_dvd (h' n i hi).1 (dvd_mul_left _ _))
  · exact ((house_add_le _ _).trans (add_le_add (h _ i (lt_add_one _)).2 (h' _ i (lt_add_one _)).2)).trans
      (pow_add_pow_le (by positivity) (by positivity) (by omega))

theorem mul : Tempered N x → Tempered N y → Tempered N fun i => x i * y i := by
  rintro ⟨C, h⟩ ⟨C', h'⟩
  choose D pos le h using h
  choose D' pos' le' h' using h'
  refine ⟨C * C', fun n => ⟨D n * D' n, mul_pos (pos n) (pos' n), mul_pow C C' n ▸ Nat.mul_le_mul (le n) (le' n),
    fun i hi => ⟨Den.int_mul (h n i hi).1 (h' n i hi).1 dvd_rfl, (house_mul_le _ _).trans ?_⟩⟩⟩
  rw [Nat.cast_mul, mul_pow]
  exact mul_le_mul (h n i hi).2 (h' n i hi).2 (house_nonneg _) (by positivity)

theorem sum (s : Finset μ) {x : μ → κ → F} (h : ∀ m, Tempered N (x m)) : Tempered N fun i => ∑ m ∈ s, x m i := by
  induction s using Finset.cons_induction with
  | empty => exact const 0
  | cons m s _ ih => simpa using (h m).add ih

theorem prod (s : Finset μ) {x : μ → κ → F} (h : ∀ m, Tempered N (x m)) : Tempered N fun i => ∏ m ∈ s, x m i := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons m s _ ih => simpa using (h m).mul ih

theorem comp (h : Tempered N x) {N' : κ' → ℕ} (f : κ' → κ) (w : ℕ) (hf : ∀ i, N (f i) < w * (N' i + 1)) :
    Tempered N' fun i => x (f i) := by
  obtain ⟨C, h⟩ := h
  refine ⟨C ^ w, fun n => ?_⟩
  obtain ⟨D, pos, le, h⟩ := h (w * n)
  exact ⟨D, pos, by rwa [← pow_mul], fun i hi => by simpa [pow_mul] using h (f i) ((hf i).trans_le (Nat.mul_le_mul_left _ hi))⟩

theorem ite (h : Tempered N x) (P : κ → Prop) [DecidablePred P] : Tempered N fun i => if P i then x i else 0 := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun n => (h n).imp fun D ⟨pos, le, h⟩ => ⟨pos, le, fun i hi => ?_⟩⟩
  by_cases e : P i
  · simpa [e] using h i hi
  · simp [e, isIntegral_zero, house]

theorem pick [Finite μ] {x : μ → κ → F} (h : ∀ m, Tempered N (x m)) (f : κ → μ) : Tempered N fun i => x (f i) i := by
  classical
  have := Fintype.ofFinite μ
  simpa using sum univ fun m => (h m).ite (f · = m)

theorem sigma {μ : κ → Type*} [∀ i, Fintype (μ i)] {x : ∀ i, μ i → F} (E : ℕ) (hE : ∀ i, Fintype.card (μ i) ≤ E ^ (N i + 1))
    (h : Tempered (fun p : Σ i, μ i => N p.1) fun p => x p.1 p.2) : Tempered N fun i => ∑ j, x i j := by
  obtain ⟨C, h⟩ := h
  choose D pos le h using h
  refine mk ⟨C, fun n => ⟨D n, pos n, le n, fun i hi => Den.int_sum fun j _ => (h n ⟨i, j⟩ hi).1⟩⟩ (r := E * C) (by positivity) fun i => ?_
  refine ((house_sum_le_sum_house _ _).trans (sum_le_card_nsmul _ _ _ fun j _ => (h (N i + 1) ⟨i, j⟩ (lt_add_one _)).2)).trans ?_
  rw [nsmul_eq_mul, mul_pow]
  gcongr
  exact_mod_cast hE i

theorem norm_le (h : Tempered N x) (φ : F →+* ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖φ (x i)‖ ≤ C ^ (N i + 1) := by
  obtain ⟨C, h⟩ := h
  choose D _ _ h using h
  exact ⟨C, by positivity, fun i => (norm_embedding_le_house _ _).trans (h _ i (lt_add_one _)).2⟩

theorem one_le (h : Tempered N x) (φ : F →+* ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, x i ≠ 0 → 1 ≤ C ^ (N i + 1) * ‖φ (x i)‖ := by
  obtain ⟨C, h⟩ := h
  refine ⟨C * (C * C) ^ (Module.finrank ℚ F - 1), by positivity, fun i hx => ?_⟩
  obtain ⟨D, pos, le, h⟩ := h (N i + 1)
  obtain ⟨int, h⟩ := h i (lt_add_one _)
  have le : (D : ℝ) ≤ C ^ (N i + 1) := mod_cast le
  have := house_nonneg (x i)
  let z : 𝓞 F := ⟨_, int⟩
  have hz : Algebra.norm ℤ z ≠ 0 := Algebra.norm_ne_zero_iff.2 (RingOfIntegers.coe_ne_zero_iff.1 (mul_ne_zero (mod_cast pos.ne') hx))
  calc (1 : ℝ) ≤ ‖Algebra.norm ℚ (z : F)‖ := by
        rw [← Algebra.coe_norm_int, Int.norm_cast_rat, Int.norm_eq_abs]; exact_mod_cast Int.one_le_abs hz
    _ ≤ ‖φ (D * x i)‖ * house (D * x i) ^ (Module.finrank ℚ F - 1) := norm_norm_le_norm_mul_house_pow _ φ
    _ ≤ C ^ (N i + 1) * ‖φ (x i)‖ * (C ^ (N i + 1) * C ^ (N i + 1)) ^ (Module.finrank ℚ F - 1) := by
        rw [house_nat_mul, map_mul, norm_mul, map_natCast, Complex.norm_natCast]; gcongr
    _ = _ := by generalize N i + 1 = m; ring

end Tempered
end PCurvatureTheory.Zero
