import PCurvature.TraceFormula.Nuclear.Formal
import PCurvature.TraceFormula.FrobeniusPowers.TensorProduct
import PCurvature.TraceFormula.OverconvergentSeries.Main

namespace PCurvatureTheory.Trace

open Polynomial Matrix
open scoped PowerSeries

section Formal

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {Q : ℕ}

noncomputable def frobPow (Q : ℕ) (g : Matrix ι ι R⟦X⟧) : ℕ → Matrix ι ι R⟦X⟧
  | 0 => 1
  | n + 1 => g * (frobPow Q g n).map (stretch Q)

theorem dwork_frobPow_zero (hQ : 0 < Q) (g : Matrix ι ι R⟦X⟧) (n : ℕ) : dwork (Q ^ n) 0 (frobPow Q g n) = dwork Q 0 g ^ n := by
  induction n with
  | zero => exact LinearMap.ext fun f => by ext; simp [frobPow, dwork_apply]
  | succ n ih => rw [pow_succ', pow_succ, ← ih, dwork_mul_dwork hQ]; rfl

theorem dwork_frobPow_last (hQ : 0 < Q) (g : Matrix ι ι R⟦X⟧) (n : ℕ) : dwork (Q ^ n) (Q ^ n - 1) (frobPow Q g n) = dwork Q (Q - 1) g ^ n := by
  induction n with
  | zero => exact dwork_frobPow_zero hQ g 0
  | succ n ih =>
    have : Q ≤ Q * Q ^ n := Nat.le_mul_of_pos_right _ (pow_pos hQ n)
    rw [pow_succ', pow_succ, ← ih, dwork_mul_dwork (by omega), frobPow, Nat.mul_sub_one]
    congr 1; omega

theorem constantCoeff_frobPow (hQ : Q ≠ 0) (g : Matrix ι ι R⟦X⟧) (n : ℕ) :
    (frobPow Q g n).map (PowerSeries.constantCoeff (R := R)) = g.map (PowerSeries.constantCoeff (R := R)) ^ n := by
  induction n with
  | zero => exact Matrix.map_one _ (map_zero _) (map_one _)
  | succ n ih => rw [frobPow, Matrix.map_mul, pow_succ', ← ih]; congr 1; ext; simp [stretch_eq_expand hQ]

end Formal

variable {K ι J : Type*} [NormedField K] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] {q : K[X]} {Q n : ℕ} {α : K}
  {g g' : Matrix ι ι K⟦X⟧}

@[simp] theorem frobAt_zero : frobAt q Q g α 0 = 1 := rfl

theorem frobAt_succ : frobAt q Q g α (n + 1) = g.map (value q α) * frobAt q Q g (α ^ Q) n := by
  simp [frobAt, List.range_succ_eq_map, Function.comp_def, pow_succ', pow_mul]

variable [IsUltrametricDist K]

theorem Powers.of_mem_points (hQ : 1 < Q) (h : α ∈ points q Q) : ‖α‖ ≤ 1 ∧ ‖q.eval α‖ = 1 :=
  ((mem_points hQ).1 h).imp_left fun e => not_lt.1 fun lt => (lt_self_pow₀ lt hQ).ne' (by rw [← norm_pow, e])

theorem over_frobPow (h : Stable q Q) (hg : ∀ i j, Over q (g i j)) (n : ℕ) (i j : ι) : Over q (frobPow Q g n i j) := by
  induction n generalizing i with
  | zero => rw [frobPow, Matrix.one_apply]; split_ifs; exacts [h.dagger.one_mem, h.dagger.zero_mem]
  | succ n ih => exact h.dagger.sum_mem fun k _ => (hg i k).mul h.toUnital ((ih k).stretch h)

section Value

variable [CompleteSpace K]

omit [DecidableEq ι] in
theorem map_value_mul (hq : Unital q) (hα : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1) (hg : ∀ i j, Over q (g i j)) (hg' : ∀ i j, Over q (g' i j)) :
    (g * g').map (value q α) = g.map (value q α) * g'.map (value q α) := by
  ext i j
  let a (k) : hq.dagger := ⟨_, hg i k⟩
  let b (k) : hq.dagger := ⟨_, hg' k j⟩
  have : hq.valueHom hα hu (∑ k, a k * b k) = ∑ k, hq.valueHom hα hu (a k) * hq.valueHom hα hu (b k) := by simp only [map_sum, map_mul]
  exact (congrArg (value q α) (by push_cast; rfl)).trans this

theorem value_frobPow (h : Stable q Q) (hα : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1) (hg : ∀ i j, Over q (g i j)) (n : ℕ) :
    (frobPow Q g n).map (value q α) = frobAt q Q g α n := by
  induction n generalizing α with
  | zero => exact Matrix.map_one _ (map_zero (h.valueHom hα hu)) (map_one (h.valueHom hα hu))
  | succ n ih =>
    rw [frobPow, map_value_mul (g' := (frobPow Q g n).map (stretch Q)) h.toUnital hα hu hg fun i j => (over_frobPow h hg n i j).stretch h, frobAt_succ,
      ← ih (by simpa using pow_le_one₀ (norm_nonneg α) hα) ((h.norm_eval_pow hα).2 hu)]
    exact congrArg _ (Matrix.ext fun i j => value_stretch h hα hu (over_frobPow h hg n i j))

theorem frobAt_tensor (h : Stable q Q) (hα : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1) {g : J → Matrix ι ι K⟦X⟧} (hg : ∀ j a b, Over q (g j a b)) (n : ℕ) :
    frobAt q Q (tensor g) α n = tensor fun j => frobAt q Q (g j) α n := by
  induction n generalizing α with
  | zero => simpa using (tensor_diagonal (J := J) fun _ (_ : ι) => (1 : K)).symm
  | succ n ih =>
    simp only [frobAt_succ, ← tensor_mul, ih (by simpa using pow_le_one₀ (norm_nonneg α) hα) ((h.norm_eval_pow hα).2 hu)]
    congr 1; ext a b
    let f (j) : h.dagger := ⟨_, hg j (a j) (b j)⟩
    exact (congrArg (value q α) (by push_cast; rfl)).trans (map_prod (h.valueHom hα hu) f .univ)

end Value

variable [CharZero K] {S : Sys K ι}

theorem IsFrobenius.pow (h : IsFrobenius S Q g) (hn : 0 < n) : IsFrobenius S (Q ^ n) (frobPow Q g n) := by
  refine ⟨h.stable.pow hn, over_frobPow h.stable h.isOver n, ?_⟩
  have hQ : Q ≠ 0 := h.stable.one_lt.ne_bot
  have c (g : Matrix ι ι K⟦X⟧) : g.map (fun f => PowerSeries.C (PowerSeries.constantCoeff f)) =
      (g.map (PowerSeries.constantCoeff (R := K))).map (PowerSeries.C (R := K)) := rfl
  rw [c, constantCoeff_frobPow hQ]
  clear hn
  induction n with
  | zero => simp [frobPow, stretch_eq_expand one_ne_zero]
  | succ n ih =>
    rw [pow_succ', Matrix.map_mul, ← mul_assoc, ← c, h.eq, frobPow, mul_assoc, mul_assoc]
    have := congrArg (Matrix.map · (PowerSeries.expand (R := K) Q hQ).toRingHom) ih
    simp only [Matrix.map_mul] at this
    convert congrArg (g * ·) this using 3 <;> ext i j : 1
    · simp [stretch_eq_expand hQ]
    · simp [PowerSeries.expand_C]
    · simp [stretch_eq_expand hQ]
    · simp [pow_succ', ← stretch_stretch hQ (pow_ne_zero n hQ), stretch_eq_expand hQ]

theorem IsCrystal.pow (h : IsCrystal S Q g) (hn : 0 < n) : IsCrystal S (Q ^ n) (frobPow Q g n) :=
  ⟨h.toIsFrobenius.pow hn, h.apart, h.tame, h.solvable⟩

variable [Nonempty J] {S : J → Sys K ι} {g : J → Matrix ι ι K⟦X⟧}

theorem isFrobenius_tensor (hq : ∀ j, (S j).q = q) (h : ∀ j, IsFrobenius (S j) Q (g j)) : IsFrobenius (tensorSys S) Q (tensor g) := by
  have st : Stable (tensorSys S).q Q := (h _).stable
  have e (j) : (S j).q = (tensorSys S).q := (hq _).trans (hq _).symm
  refine ⟨st, fun a b => st.dagger.prod_mem fun j _ => show Over _ _ from e j ▸ (h j).isOver _ _, ?_⟩
  have := fun j => (h j).eq
  rw [stretch_eq_expand st.one_lt.ne_bot] at this ⊢
  change _ * (tensor g).map ((PowerSeries.C (R := K)).comp PowerSeries.constantCoeff) = _
  rw [fund_tensorSys hq, tensor_map, tensor_map, tensor_mul, tensor_mul]
  exact congrArg _ (funext this)

theorem isCrystal_tensor (hq : ∀ j, (S j).q = q) (h : ∀ j, IsCrystal (S j) Q (g j)) : IsCrystal (tensorSys S) Q (tensor g) :=
  ⟨isFrobenius_tensor hq fun j => (h j).toIsFrobenius, (h _).apart, tame_tensorSys hq fun j => (h j).tame, solvable_tensorSys hq fun j => (h j).solvable⟩

end PCurvatureTheory.Trace
