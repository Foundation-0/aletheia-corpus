import PCurvature.TraceFormula.Defs

namespace PCurvatureTheory.Trace.Poles
open Polynomial Finset
open scoped PowerSeries Nat
variable {K ι : Type*} [NormedField K] {a b : ℝ} {f g : K⟦X⟧}

def GaussNormLe₃ (b : ℝ) (f : K⟦X⟧) : Prop := ∀ k, ‖PowerSeries.coeff k f‖ ≤ b

theorem GaussNormLe₃.nonneg (h : GaussNormLe₃ b f) : 0 ≤ b := (norm_nonneg _).trans (h 0)
theorem GaussNormLe₃.mono (h : GaussNormLe₃ a f) (hab : a ≤ b) : GaussNormLe₃ b f := fun k => (h k).trans hab
theorem GaussNormLe₃.neg (h : GaussNormLe₃ b f) : GaussNormLe₃ b (-f) := fun k => by simpa using h k

theorem GaussNormLe₃.smul (h : GaussNormLe₃ b f) (c : K) : GaussNormLe₃ (‖c‖ * b) (c • f) := fun k => by
  simpa using mul_le_mul_of_nonneg_left (h k) (norm_nonneg c)

theorem GaussNormLe₃.one : GaussNormLe₃ 1 (1 : K⟦X⟧) := fun k => by
  rw [PowerSeries.coeff_one]; split_ifs <;> simp

theorem GaussNormLe₃.X : GaussNormLe₃ 1 (PowerSeries.X : K⟦X⟧) := fun k => by
  rw [PowerSeries.coeff_X]; split_ifs <;> simp

theorem le_unital {q : K[X]} (h : Unital q) : GaussNormLe₃ 1 (q : K⟦X⟧) := fun k => by simpa using h.le_one k

theorem unital_ne {q : K[X]} (h : Unital q) : q.coeff 0 ≠ 0 := fun e => by simpa [e] using h.zero

def OpLe (B : ℝ) (U : Module.End K (ι → K⟦X⟧)) : Prop := ∀ f b, (∀ i, GaussNormLe₃ b (f i)) → ∀ i, GaussNormLe₃ (B * b) (U f i)

variable {U V : Module.End K (ι → K⟦X⟧)}

theorem OpLe.mono (h : OpLe a U) (hab : a ≤ b) : OpLe b U := fun f c hf i =>
  (h f c hf i).mono (mul_le_mul_of_nonneg_right hab (hf i).nonneg)

theorem OpLe.neg (h : OpLe a U) : OpLe a (-U) := fun f c hf i => (h f c hf i).neg

theorem OpLe.smul (h : OpLe a U) (x : K) : OpLe (‖x‖ * a) (x • U) := fun f c hf i => by
  rw [mul_assoc]; exact (h f c hf i).smul x

theorem OpLe.mul (h : OpLe a U) (h' : OpLe b V) : OpLe (a * b) (U * V) := fun f c hf i => by
  rw [mul_assoc]; exact h _ _ (h' f c hf) i

theorem coeff_iterate (n k : ℕ) (f : K⟦X⟧) :
    PowerSeries.coeff k ((PowerSeries.derivative (R := K))^[n] f) = (k + 1).ascFactorial n * PowerSeries.coeff (k + n) f := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, PowerSeries.coeff_derivative, Nat.ascFactorial_succ, add_assoc k n 1]
    push_cast; ring

variable [IsUltrametricDist K]

theorem GaussNormLe₃.add (hf : GaussNormLe₃ b f) (hg : GaussNormLe₃ b g) : GaussNormLe₃ b (f + g) := fun k => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf k) (hg k))

theorem GaussNormLe₃.sum {J : Type*} {s : Finset J} {F : J → K⟦X⟧} (hb : 0 ≤ b) (h : ∀ j ∈ s, GaussNormLe₃ b (F j)) : GaussNormLe₃ b (∑ j ∈ s, F j) := fun k => by
  rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb fun j hj => h j hj k

theorem GaussNormLe₃.nsmul (h : GaussNormLe₃ b f) (n : ℕ) : GaussNormLe₃ b (n • f) := fun k => by
  rw [map_nsmul]; exact (IsUltrametricDist.norm_nsmul_le _ _).trans (h k)

theorem coeff_mul_le {k : ℕ} (hf : ∀ l ≤ k, ‖PowerSeries.coeff l f‖ ≤ a) (hg : ∀ l ≤ k, ‖PowerSeries.coeff l g‖ ≤ b) :
    ‖PowerSeries.coeff k (f * g)‖ ≤ a * b := by
  have ha := (norm_nonneg _).trans (hf k le_rfl)
  have hb := (norm_nonneg _).trans (hg k le_rfl)
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
  rw [mem_antidiagonal] at hj
  rw [norm_mul]
  exact mul_le_mul (hf _ (by omega)) (hg _ (by omega)) (norm_nonneg _) ha

theorem GaussNormLe₃.mul (hf : GaussNormLe₃ a f) (hg : GaussNormLe₃ b g) : GaussNormLe₃ (a * b) (f * g) := fun _ => coeff_mul_le (fun l _ => hf l) fun l _ => hg l
theorem GaussNormLe₃.one_mul (hf : GaussNormLe₃ 1 f) (hg : GaussNormLe₃ b g) : GaussNormLe₃ b (f * g) := by simpa using hf.mul hg

theorem GaussNormLe₃.pow (hf : GaussNormLe₃ 1 f) (n : ℕ) : GaussNormLe₃ 1 (f ^ n) := by
  induction n with
  | zero => simpa using GaussNormLe₃.one
  | succ n ih => rw [pow_succ]; exact ih.one_mul hf

theorem GaussNormLe₃.inv (hf : GaussNormLe₃ 1 f) (h0 : ‖PowerSeries.constantCoeff f‖ = 1) : GaussNormLe₃ 1 f⁻¹ := fun k => by
  induction k using Nat.strong_induction_on with | _ k ih =>
  rw [PowerSeries.coeff_inv]
  split_ifs
  · simp [h0]
  rw [norm_mul, norm_neg, norm_inv, h0, inv_one, _root_.one_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  split_ifs with h
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (ih _ h)
  · simp

theorem GaussNormLe₃.iterate (hf : GaussNormLe₃ b f) (n : ℕ) : GaussNormLe₃ (‖(n ! : K)‖ * b) ((PowerSeries.derivative (R := K))^[n] f) := fun k => by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_ascFactorial (k + 1) n
  rw [coeff_iterate, hc, Nat.cast_mul, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)) (hf _) (norm_nonneg _) (norm_nonneg _)

theorem OpLe.add (h : OpLe a U) (h' : OpLe a V) : OpLe a (U + V) := fun f c hf i => (h f c hf i).add (h' f c hf i)
theorem OpLe.sub (h : OpLe a U) (h' : OpLe a V) : OpLe a (U - V) := sub_eq_add_neg U V ▸ h.add h'.neg

theorem OpLe.sum {J : Type*} {s : Finset J} {F : J → Module.End K (ι → K⟦X⟧)} (hb : 0 ≤ b) (h : ∀ j ∈ s, OpLe b (F j)) :
    OpLe b (∑ j ∈ s, F j) := fun f c hf i => by
  rw [LinearMap.sum_apply, Finset.sum_apply]
  exact GaussNormLe₃.sum (mul_nonneg hb (hf i).nonneg) fun j hj => h j hj f c hf i

def fall {R : Type*} [CommRing R] (x : R) (n : ℕ) : R := ∏ j ∈ range n, (x - j)

section
variable {K : Type*} [Field K] [Fintype ι] (S : Sys K ι)

theorem nabla_smul (a : K⟦X⟧) (v : ι → K⟦X⟧) : nabla S (a • v) = a • nabla S v + PowerSeries.derivative a • v := by
  funext j
  simp only [nabla_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Derivation.leibniz, mul_assoc, ← mul_sum]
  ring

theorem nabla_pow_smul (a : K⟦X⟧) (v : ι → K⟦X⟧) (n : ℕ) : (nabla S ^ n) (a • v) =
    ∑ l ∈ antidiagonal n, n.choose l.1 • ((PowerSeries.derivative (R := K))^[l.1] a • (nabla S ^ l.2) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => (PowerSeries.derivative (R := K))^[i] a • (nabla S ^ j) v), pow_succ',
      Module.End.mul_apply, ih, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    rw [map_nsmul, nabla_smul, smul_add, pow_succ', Function.iterate_succ_apply', Module.End.mul_apply,
      Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hl).symm]

theorem q_mul_inv : (S.q : K⟦X⟧) * (S.q : K⟦X⟧)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simpa using S.unit)

theorem nabla_pow_single [DecidableEq ι] (i : ι) (n : ℕ) :
    (S.q : K⟦X⟧) ^ n • (nabla S ^ n) (Pi.single i 1) = fun j => (higher S.q S.A n i j : K⟦X⟧) := by
  induction n with
  | zero => funext j; obtain rfl | h := eq_or_ne i j <;> simp [higher, *]
  | succ n ih =>
    funext j
    have h := congrFun (congrArg (nabla S) ih) j
    have h1 := congrFun ih j
    have h2 : (S.q : K⟦X⟧) * PowerSeries.derivative ((S.q : K⟦X⟧) ^ n) = n * (derivative S.q : K[X]) * (S.q : K⟦X⟧) ^ n := by
      rw [Derivation.leibniz_pow, PowerSeries.derivative_coe]
      cases n <;> simp; ring
    rw [nabla_smul, nabla_apply S fun j => (higher S.q S.A n i j : K⟦X⟧)] at h
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_left_comm _ (S.q : K⟦X⟧)⁻¹, ← mul_sum, PowerSeries.derivative_coe] at h h1
    rw [pow_succ' (nabla S), ← @coeToPowerSeries.ringHom_apply _ _ (higher S.q S.A (n + 1) i j)]
    simp only [higher, Pi.smul_apply, smul_eq_mul, Module.End.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, Matrix.mul_apply, map_add, map_sub, map_mul, map_sum, map_natCast]
    simp only [coeToPowerSeries.ringHom_apply]
    linear_combination (S.q : K⟦X⟧) * h - (nabla S ^ n) (Pi.single i 1) j * h2 - n * ((derivative S.q : K[X]) : K⟦X⟧) * h1 +
      (∑ l, (higher S.q S.A n i l : K⟦X⟧) * (S.A l j : K⟦X⟧)) * q_mul_inv S

noncomputable def euler (s : K) : Module.End K (ι → K⟦X⟧) := ((X - C s : K[X]) : K⟦X⟧) • nabla S

theorem euler_apply (s : K) (v : ι → K⟦X⟧) : euler S s v = ((X - C s : K[X]) : K⟦X⟧) • nabla S v := rfl

theorem fall_euler (s : K) (n : ℕ) (v : ι → K⟦X⟧) :
    aeval (euler S s) (fall (X : K[X]) n) v = ((X - C s : K[X]) : K⟦X⟧) ^ n • (nabla S ^ n) v := by
  induction n with
  | zero => simp [fall]
  | succ n ih =>
    rw [fall, prod_range_succ, mul_comm, map_mul, Module.End.mul_apply, ← fall, ih, map_sub (aeval _), aeval_X, map_natCast,
      LinearMap.sub_apply, euler_apply, nabla_smul, Module.End.natCast_apply, pow_succ' (nabla S), Module.End.mul_apply,
      Derivation.leibniz_pow, PowerSeries.derivative_coe, derivative_X_sub_C]
    generalize ((X - C s : K[X]) : K⟦X⟧) = y, (nabla S ^ n) v = w
    funext j
    cases n <;> simp; ring

end

variable [Fintype ι] [DecidableEq ι] {S : Sys K ι}

theorem nabla_pow_le (hq : Unital S.q) (h : Solvable S) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ n : ℕ, OpLe (C * Real.exp (ε * n) * ‖(n ! : K)‖) (nabla S ^ n) := by
  obtain ⟨C, hC⟩ := h ε hε
  have key (n i j) : GaussNormLe₃ (|C| * Real.exp (ε * (n : ℕ)) * ‖(n ! : K)‖) ((nabla S ^ n) (Pi.single i 1) j) := by
    have e : (nabla S ^ n) (Pi.single i 1) j = (S.q : K⟦X⟧)⁻¹ ^ n * (higher S.q S.A n i j : K⟦X⟧) := by
      rw [← congrFun (nabla_pow_single S i n) j, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_pow, mul_comm _ (S.q : K⟦X⟧), q_mul_inv]
      simp
    rw [e]
    refine (((le_unital hq).inv (by simpa using hq.zero)).pow n).one_mul fun k => ?_
    rw [coeff_coe]
    exact (hC n i j k).trans (by gcongr; exact le_abs_self C)
  refine ⟨|C|, abs_nonneg C, fun n f b hf j => ?_⟩
  have hb := (hf j).nonneg
  have e : f = ∑ i, f i • (Pi.single i 1 : ι → K⟦X⟧) := by funext l; simp [Pi.single_apply]
  rw [e]
  simp only [map_sum, nabla_pow_smul, Finset.sum_apply]
  refine GaussNormLe₃.sum (by positivity) fun i _ => GaussNormLe₃.sum (by positivity) fun l hl => ?_
  rw [← Nat.cast_smul_eq_nsmul K]
  refine ((((hf i).iterate l.1).mul (key l.2 i j)).smul _).mono ?_
  obtain rfl := mem_antidiagonal.1 hl
  rw [← Nat.add_choose_mul_factorial_mul_factorial, Nat.choose_symm_add]
  simp only [Nat.cast_mul, norm_mul]
  calc _ = |C| * Real.exp (ε * l.2) * (‖((l.1 + l.2).choose l.2 : K)‖ * ‖(l.1 ! : K)‖ * ‖(l.2 ! : K)‖) * b := by ring
    _ ≤ _ := by gcongr; omega

theorem le_linear {s : K} (hs : ‖s‖ ≤ 1) : GaussNormLe₃ 1 ((X - C s : K[X]) : K⟦X⟧) := fun k => by
  rw [coeff_coe]
  rcases k with _ | _ | k <;> simp [coeff_X, hs]

theorem fall_euler_le (hq : Unital S.q) (h : Solvable S) {s : K} (hs : ‖s‖ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ n : ℕ, OpLe (C * Real.exp (ε * n) * ‖(n ! : K)‖) (aeval (euler S s) (fall (X : K[X]) n)) := by
  obtain ⟨C, h0, hC⟩ := nabla_pow_le hq h hε
  refine ⟨C, h0, fun n f b hf i => ?_⟩
  rw [fall_euler]
  exact ((le_linear hs).pow n).one_mul (hC n f b hf i)

end PCurvatureTheory.Trace.Poles
