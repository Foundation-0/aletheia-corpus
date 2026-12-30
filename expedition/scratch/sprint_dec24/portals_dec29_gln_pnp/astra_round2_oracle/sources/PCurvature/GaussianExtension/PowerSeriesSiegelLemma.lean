import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
namespace PCurvatureTheory.Gain.Minors
open Matrix PowerSeries Finset

section
variable {n J : Type*} [Fintype n] [DecidableEq n]

theorem norm_det_le (M : Matrix n n ℂ) {Λ : ℝ} (h : ∀ i, ∑ j, ‖M i j‖ ≤ Λ) : ‖M.det‖ ≤ Λ ^ Fintype.card n := calc
  _ ≤ ∑ σ : Equiv.Perm n, ∏ i, ‖M i (σ i)‖ := by
    rw [← det_transpose, det_apply]
    refine norm_sum_le_of_le _ fun σ _ => ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  _ = ∑ f ∈ univ.image fun σ : Equiv.Perm n => ⇑σ, ∏ i, ‖M i (f i)‖ := by rw [sum_image DFunLike.coe_injective.injOn]
  _ ≤ ∑ f : n → n, ∏ i, ‖M i (f i)‖ := sum_le_univ_sum_of_nonneg fun _ => by positivity
  _ = ∏ i, ∑ j, ‖M i j‖ := (Fintype.prod_sum fun i j => ‖M i j‖).symm
  _ ≤ ∏ _i : n, Λ := by gcongr; exacts [fun _ _ => sum_nonneg fun _ _ => norm_nonneg _, h _]
  _ = _ := by simp

theorem exchange (c : J → n → ℂ) (d : J → ℕ) {Θ : ℝ} (hΘ : 0 < Θ) (f₀ : n → J) (h₀ : (of (c ∘ f₀)).det = 1) (T : Finset J)
    (H : ∀ t ∈ T, ∀ (f : n → J) (x : n → ℂ), f.Injective → (∀ k, f k ∈ Set.range f₀ ∨ f k ≠ t ∧ d t ≤ d (f k)) →
      c t = ∑ k, x k • c (f k) → ∃ k, Θ < ‖x k‖) :
    ∃ f : n → J, (∀ k, f k ∈ Set.range f₀ ∨ f k ∈ T) ∧ Θ ^ #T ≤ ‖(of (c ∘ f)).det‖ := by
  classical
  induction T using induction_on_min_value d with
  | empty => exact ⟨f₀, by simp, by simp [h₀]⟩
  | insert t T ht le ih =>
    obtain ⟨f, hf, big⟩ := ih fun t h => H t (mem_insert_of_mem h)
    have pos := (pow_pos hΘ _).trans_le big
    have ne := norm_pos_iff.1 pos
    obtain ⟨k, hk⟩ := H t (mem_insert_self ..) f (fun k => (of (c ∘ f))ᵀ.cramer (c t) k / (of (c ∘ f)).det)
      (fun k l h => by_contra fun kl => ne (det_zero_of_row_eq kl (congrArg c h)))
      (fun k => (hf k).imp_right fun h => ⟨fun e => ht (e ▸ h), le _ h⟩) (by
        ext j
        have := congrFun (mulVec_cramer (of (c ∘ f))ᵀ (c t)) j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← sum_div, eq_div_iff ne]
        simpa [mulVec, dotProduct, mul_comm] using this.symm)
    refine ⟨Function.update f k t, fun l => by grind, ?_⟩
    rw [norm_div, lt_div_iff₀ pos, cramer_transpose_apply] at hk
    rw [card_insert_of_notMem ht, pow_succ', Function.comp_update]
    exact le_trans (by gcongr) hk.le
end

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {A : Matrix ι (ι ⊕ κ) ℂ⟦X⟧} {Θ Λ : ℝ}

def solutions (A : Matrix ι (ι ⊕ κ) ℂ⟦X⟧) (Θ : ℝ) (m : ℕ) : Set (ι ⊕ κ → ℕ → ℂ) :=
  {x | (∀ j n, ‖x j n‖ ≤ Θ) ∧ ∀ a, X ^ m ∣ ∑ j, A a j * .mk (x j)}

theorem shift (h₁ : ∀ a b, constantCoeff (A a (.inl b)) = if a = b then 1 else 0) {m i : ℕ} {x} (hx : x ∈ solutions A Θ (m + i))
    (low : ∀ b, ∀ n < i, x (.inr b) n = 0) : (fun j n => x j (n + i)) ∈ solutions A Θ m := by
  induction i generalizing x with
  | zero => exact hx
  | succ i ih =>
    have zero : ∀ j, x j 0 = 0
      | .inr b => low b 0 i.succ_pos
      | .inl a => by simpa [h₁, low] using X_dvd_iff.1 ((dvd_pow_self X (m + i).succ_ne_zero).trans (hx.2 a))
    have e (j) : PowerSeries.mk (x j) = .mk (fun n => x j (n + 1)) * X := by ext (_ | n) <;> simp [zero]
    refine ih (x := fun j n => x j (n + 1)) ⟨fun j n => hx.1 .., fun a => ?_⟩ fun b n h => low _ _ (by omega)
    simpa only [e, ← mul_assoc, ← sum_mul, ← add_assoc, pow_succ, mul_dvd_mul_iff_right (X_ne_zero (R := ℂ))] using hx.2 a

theorem sum_shift_le {p : ℂ⟦X⟧} (h : ∀ m, ∑ n ∈ range m, ‖coeff n p‖ ≤ Λ) (q m : ℕ) : ∑ n ∈ range m, ‖coeff n (p * X ^ q)‖ ≤ Λ := by
  induction q generalizing m with
  | zero => simpa using h m
  | succ q ih => cases m with
    | zero => exact h 0
    | succ m => simpa [sum_range_succ', pow_succ, ← mul_assoc] using ih m

variable (h₁ : ∀ a b, constantCoeff (A a (.inl b)) = if a = b then 1 else 0) (hA : ∀ a j m, ∑ n ∈ range m, ‖coeff n (A a j)‖ ≤ Λ)
  (hΘ : 1 ≤ Θ) (lt : (Fintype.card ι * Λ) ^ (2 * Fintype.card ι) < Θ ^ Fintype.card κ)
include h₁ hA hΘ lt

theorem exists_approx {m : ℕ} (hm : m ≠ 0) : ∃ x ∈ solutions A Θ m, ∃ b, x (.inr b) 0 = 1 := by
  classical
  by_contra no
  let c (p : ℕ × (ι ⊕ κ)) (r : Fin (2 * m) × ι) : ℂ := coeff r.1 (A r.2 p.2 * X ^ p.1)
  let f₀ (r : Fin (2 * m) × ι) : ℕ × (ι ⊕ κ) := (r.1, .inl r.2)
  have h₀ : (of (c ∘ f₀)).det = 1 := by
    have : (of (c ∘ f₀)).BlockTriangular Prod.fst := fun r s h => by simp [c, f₀, coeff_mul_X_pow', h.not_ge]
    rw [this.det]
    refine prod_eq_one fun i _ => (congrArg det ?_).trans det_one
    ext ⟨⟨r, a⟩, hr⟩ ⟨⟨s, b⟩, hs⟩
    obtain rfl : r = i := hr
    obtain rfl : s = r := hs
    simp [toSquareBlock_def, c, f₀, coeff_mul_X_pow', h₁, one_apply, eq_comm]
  obtain ⟨f, -, big⟩ := exchange c Prod.fst (one_pos.trans_le hΘ) f₀ h₀ (range m ×ˢ univ.map .inr) (by
    simp only [mem_product, mem_range, mem_map, Function.Embedding.inr_apply]
    rintro ⟨i, j⟩ ⟨hi : i < m, b, -, rfl : _ = j⟩ f x inj hf rel
    by_contra! small
    have old (k b' n) (h : f k = (n, .inr b')) : (n, Sum.inr (α := ι) b') ≠ (i, .inr b) ∧ i ≤ n := by simpa [h, f₀] using hf k
    let y (j n) : ℂ := (if (i, .inr b) = (n, j) then 1 else 0) - ∑ k, if f k = (n, j) then x k else 0
    refine no ⟨_, shift h₁ (i := i) (x := y) ⟨fun j n => ?_, fun a => X_pow_dvd_iff.2 fun n hn => ?_⟩ fun b' n hn => ?_, b, ?_⟩
    · by_cases! h : ∃ k, f k = (n, j)
      · obtain ⟨k, h⟩ := h
        simp only [y, ← h]
        simpa [inj.eq_iff, show (i, .inr b) ≠ f k from fun e => (old _ _ _ e.symm).1 rfl] using small k
      · simp only [y, h, ite_false]
        split_ifs <;> simp [hΘ, zero_le_one.trans hΘ]
    · have e (j) : PowerSeries.mk (y j) = (if .inr b = j then X ^ i else 0) - ∑ k, x k • if (f k).2 = j then X ^ (f k).1 else 0 := by
        ext n
        simp only [y, coeff_mk, map_sub, map_sum, map_smul, apply_ite (coeff n), coeff_X_pow, map_zero, smul_eq_mul]
        exact congrArg₂ _ (by grind) (sum_congr rfl (by grind))
      simp only [e, mul_sub, sum_sub_distrib, mul_sum]
      rw [sum_comm]
      simpa [c, sub_eq_zero, -Fintype.sum_sum_type] using congrFun rel (⟨n, by omega⟩, a)
    · simp [y, hn.ne', fun k => mt (old k b' n) (by omega)]
    · simp [y, fun k => mt (old k b i) (by simp)])
  have := big.trans (norm_det_le _ (Λ := Fintype.card ι * Λ) fun k => by
    rw [Fintype.sum_prod_type_right, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun a _ => (sum_range _).ge.trans (sum_shift_le (hA a (f k).2) (f k).1 (2 * m)))
  refine (pow_lt_pow_left₀ lt (by rw [pow_mul]; positivity) hm).not_ge ?_
  simp only [card_product, card_range, card_map, card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_mul] at this ⊢
  rwa [mul_comm _ m, mul_right_comm]

theorem exists_solution : ∃ x : ι ⊕ κ → ℕ → ℂ, (∀ j n, ‖x j n‖ ≤ Θ) ∧ (∃ b, x (.inr b) 0 = 1) ∧ ∀ a, ∑ j, A a j * .mk (x j) = 0 := by
  let K (m : ℕ) := solutions A Θ (m + 1) ∩ {x | ∃ b, x (.inr b) 0 = 1}
  have closed (m) : IsClosed (K m) := by
    simp only [K, solutions, X_pow_dvd_iff, map_sum, coeff_mul, coeff_mk, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_exists]
    refine ((isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ?_ ?_).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq ?_ ?_)).inter
      (isClosed_iUnion_of_finite fun _ => isClosed_eq ?_ ?_) <;> fun_prop
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun m x h => ⟨⟨h.1.1, fun a => (pow_dvd_pow _ (by omega)).trans (h.1.2 a)⟩, h.2⟩) (fun m => exists_approx h₁ hA hΘ lt m.succ_ne_zero)
    ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) Θ).of_isClosed_subset (closed 0)
      fun x h j _ n _ => mem_closedBall_zero_iff.2 (h.1.1 j n)) closed
  rw [Set.mem_iInter] at hx
  exact ⟨x, (hx 0).1.1, (hx 0).2, fun a => PowerSeries.ext fun n => X_pow_dvd_iff.1 ((hx n).1.2 a) n n.lt_succ_self⟩

end PCurvatureTheory.Gain.Minors
