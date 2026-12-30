import PCurvature.TraceFormula.Defs

namespace PCurvatureTheory.Trace
open PowerSeries
open scoped Polynomial

variable {K ι : Type*} [NormedField K] {q : K[X]} {a b : ℝ} {f g : K⟦X⟧}

def Bd (b : ℝ) (f : K⟦X⟧) : Prop := ∀ k, ‖coeff k f‖ ≤ b

theorem Bd.nonneg (h : Bd b f) : 0 ≤ b := (norm_nonneg _).trans (h 0)

theorem Bd.mono (h : Bd a f) (hab : a ≤ b) : Bd b f := fun k => (h k).trans hab

theorem Bd.congr (h : Bd b f) (e : f = g) : Bd b g := e ▸ h

theorem bd_zero (hb : 0 ≤ b) : Bd b (0 : K⟦X⟧) := fun k => by simpa

theorem bd_C (c : K) : Bd ‖c‖ (C c) := fun k => by rw [coeff_C]; split_ifs <;> simp

theorem bd_one : Bd 1 (1 : K⟦X⟧) := by simpa using bd_C (1 : K)

theorem bd_X_pow (n : ℕ) : Bd 1 (X ^ n : K⟦X⟧) := fun k => by rw [coeff_X_pow]; split_ifs <;> simp

theorem bd_coe {P : K[X]} : Bd b (P : K⟦X⟧) ↔ ∀ k, ‖P.coeff k‖ ≤ b := by simp [Bd]

theorem exists_bd_coeff (P : K[X]) : ∃ k, Bd ‖P.coeff k‖ (P : K⟦X⟧) := by
  obtain ⟨k, -, h⟩ := (Finset.range (P.natDegree + 1)).exists_max_image (‖P.coeff ·‖) ⟨0, by simp⟩
  refine ⟨k, bd_coe.2 fun j => ?_⟩
  by_cases hj : P.natDegree < j
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt hj]
  · exact h j (Finset.mem_range.2 (by omega))

theorem Bd.neg (h : Bd b f) : Bd b (-f) := fun k => by simpa using h k

theorem Bd.smul (h : Bd b f) (c : K) : Bd (‖c‖ * b) (c • f) := fun k => by
  simpa using mul_le_mul_of_nonneg_left (h k) (norm_nonneg c)

protected theorem Bd.trunc (h : Bd b f) (n : ℕ) : Bd b (trunc n f : K⟦X⟧) := fun k => by
  rw [Polynomial.coeff_coe, coeff_trunc]
  split_ifs
  exacts [h k, by simpa using h.nonneg]

protected theorem Bd.cartier (h : Bd b f) (Q a : ℕ) : Bd b (cartier Q a f) := fun k => by simpa using h _

protected theorem Bd.stretch (h : Bd b f) (Q : ℕ) : Bd b (stretch Q f) := fun k => by
  rw [stretch, coeff_mk]
  split_ifs
  exacts [h _, by simpa using h.nonneg]

theorem Unital.bd (hq : Unital q) : Bd 1 (q : K⟦X⟧) := bd_coe.2 hq.le_one

theorem Unital.coeff_ne (hq : Unital q) : q.coeff 0 ≠ 0 := fun h => by simpa [h] using hq.zero

theorem Unital.mul_inv (hq : Unital q) : (q : K⟦X⟧) * (q : K⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simpa using hq.coeff_ne)

theorem Unital.pow_mul_inv (hq : Unital q) (n : ℕ) : (q : K⟦X⟧) ^ n * (q : K⟦X⟧)⁻¹ ^ n = 1 := by
  rw [← mul_pow, hq.mul_inv, one_pow]

theorem Unital.cancel (hq : Unital q) (n : ℕ) (f : K⟦X⟧) : (q : K⟦X⟧) ^ n * ((q : K⟦X⟧)⁻¹ ^ n * f) = f := by
  rw [← mul_assoc, hq.pow_mul_inv, one_mul]

theorem Unital.inv_cancel (hq : Unital q) (n : ℕ) (f : K⟦X⟧) : (q : K⟦X⟧)⁻¹ ^ n * ((q : K⟦X⟧) ^ n * f) = f := by
  rw [mul_left_comm, hq.cancel]

variable [IsUltrametricDist K]

theorem Bd.add (hf : Bd b f) (hg : Bd b g) : Bd b (f + g) := fun k =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf k) (hg k))

theorem Bd.sub (hf : Bd b f) (hg : Bd b g) : Bd b (f - g) := (hf.add hg.neg).congr (sub_eq_add_neg ..).symm

theorem Bd.sum {s : Finset ι} {f : ι → K⟦X⟧} (hb : 0 ≤ b) (h : ∀ i ∈ s, Bd b (f i)) : Bd b (∑ i ∈ s, f i) := fun k => by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb fun i hi => h i hi k

theorem Bd.mul (hf : Bd a f) (hg : Bd b g) : Bd (a * b) (f * g) := fun k => by
  rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hf.nonneg hg.nonneg) fun i _ =>
    norm_mul_le_of_le (hf _) (hg _)

theorem Bd.unit_mul (hf : Bd 1 f) (hg : Bd b g) : Bd b (f * g) := by simpa using hf.mul hg

theorem Bd.mul_unit (hf : Bd b f) (hg : Bd 1 g) : Bd b (f * g) := by simpa using hf.mul hg

theorem Bd.pow (hf : Bd b f) (n : ℕ) : Bd (b ^ n) (f ^ n) := by
  induction n with
  | zero => simpa using bd_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Bd.unit_pow (hf : Bd 1 f) (n : ℕ) : Bd 1 (f ^ n) := by simpa using hf.pow n

theorem bd_natCast (n : ℕ) : Bd 1 (n : K⟦X⟧) := by
  simpa using (bd_C (n : K)).mono (IsUltrametricDist.norm_natCast_le_one K n)

protected theorem Bd.derivative (h : Bd b f) : Bd b (derivative f) := fun k => by
  rw [coeff_derivative]
  simpa using norm_mul_le_of_le (h (k + 1)) (IsUltrametricDist.norm_natCast_le_one K (k + 1))

theorem Bd.pow_sub_pow (h : Bd b (f - g)) (hf : Bd 1 f) (hg : Bd 1 g) (n : ℕ) : Bd b (f ^ n - g ^ n) := by
  induction n with
  | zero => simpa using bd_zero h.nonneg
  | succ n ih => exact ((hf.unit_mul ih).add ((hg.unit_pow n).unit_mul h)).congr (by ring)

theorem Bd.norm_eval {P : K[X]} {α : K} (h : Bd b (P : K⟦X⟧)) (hα : ‖α‖ ≤ 1) : ‖P.eval α‖ ≤ b := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h.nonneg fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hα)).trans (bd_coe.1 h i)

theorem Bd.inv (h : Bd 1 f) (h0 : ‖constantCoeff f‖ = 1) : Bd 1 f⁻¹ := fun k => by
  induction k using Nat.strong_induction_on with | _ k ih
  rw [coeff_inv]
  split_ifs
  · simp [h0]
  rw [norm_mul, norm_neg, norm_inv, h0, inv_one, one_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  split_ifs with hi
  · simpa using norm_mul_le_of_le (h i.1) (ih _ hi)
  · simp

theorem Unital.bd_inv (hq : Unital q) : Bd 1 (q : K⟦X⟧)⁻¹ := hq.bd.inv (by simpa using hq.zero)

theorem Unital.bd_pow (hq : Unital q) (n : ℕ) : Bd 1 ((q : K⟦X⟧) ^ n) := hq.bd.unit_pow n

theorem Unital.bd_inv_pow (hq : Unital q) (n : ℕ) : Bd 1 ((q : K⟦X⟧)⁻¹ ^ n) := hq.bd_inv.unit_pow n

theorem Unital.bd_pow_mul (hq : Unital q) (n : ℕ) : Bd b ((q : K⟦X⟧) ^ n * f) ↔ Bd b f :=
  ⟨fun h => ((hq.bd_inv_pow n).unit_mul h).congr (hq.inv_cancel n f), (hq.bd_pow n).unit_mul⟩

end PCurvatureTheory.Trace
