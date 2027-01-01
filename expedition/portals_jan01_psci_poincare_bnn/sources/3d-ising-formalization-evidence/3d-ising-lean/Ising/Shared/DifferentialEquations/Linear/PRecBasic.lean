import Ising.Shared.DifferentialEquations.ConstantTerms.Definitions

/-!
# P-recursive sequences: elementary closure properties

Basic manipulations of the predicate `IsPRecursive` (a non-trivial linear recurrence with
polynomial coefficients valid for all indices):

* `isPRecursive_of_backward`: a recurrence written with backward shifts `f (n - a)` (the shape
  that comes out of coefficient extraction) gives a forward one;
* `isPRecursive_of_eventually`: a recurrence valid only for `n ≥ J` can be repaired to one valid
  for all `n` (multiply by `∏_{m < J} (X - m)`);
* `isPRecursive_of_eventually_eq`: a sequence agreeing with a P-recursive one from some index on
  is P-recursive;
* `isPRecursive_even_part`: if `f (2 j) = a j` and `f` vanishes at odd indices then `a` is
  P-recursive as soon as `f` is;
* `isPRecursive_shape_from`: the exact shape of statement C30 (recurrence for `j ≥ j₀` for a
  sequence that is only pinned down there);
* `isPRecursive_shift`, `isPRecursive_of_shift`: shifts of the index.
-/

noncomputable section

open scoped Polynomial

namespace Ising3D

variable {K : Type*} [Field K]

/-- Composition with a non-constant polynomial kills no non-zero polynomial: if `p.comp q = 0`
and `q` has positive degree then `p = 0`. -/
theorem prec_comp_eq_zero {p q : K[X]} (hq : q.natDegree ≠ 0) (h : p.comp q = 0) : p = 0 := by
  rcases Polynomial.comp_eq_zero_iff.mp h with h1 | ⟨_, h2⟩
  · exact h1
  · exact absurd (by rw [h2, Polynomial.natDegree_C]) hq

/-- A non-trivial recurrence with backward shifts, `∑_{a ≤ min N n} q_a(n - a) f(n - a) = 0` for
all `n`, makes `f` P-recursive. -/
theorem isPRecursive_of_backward (f : ℕ → K) (N : ℕ) (q : Fin (N + 1) → K[X]) (hq : q ≠ 0)
    (h : ∀ n : ℕ, ∑ a : Fin (N + 1),
      (if (a : ℕ) ≤ n then (q a).eval ((n - a : ℕ) : K) * f (n - a) else 0) = 0) :
    IsPRecursive f := by
  refine ⟨N, fun s ↦ (q (Fin.rev s)).comp (Polynomial.X + Polynomial.C ((s : ℕ) : K)), ?_,
    fun n ↦ ?_⟩
  · intro h0
    apply hq
    funext a
    have h1 := congrFun h0 (Fin.rev a)
    simp only [Fin.rev_rev, Pi.zero_apply] at h1
    refine prec_comp_eq_zero ?_ h1
    rw [Polynomial.natDegree_X_add_C]
    exact one_ne_zero
  · have hn := h (n + N)
    rw [← Equiv.sum_comp Fin.revPerm] at hn
    rw [← hn]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : (s : ℕ) ≤ N := Nat.lt_succ_iff.mp s.isLt
    have h1 : ((Fin.rev s : Fin (N + 1)) : ℕ) = N - s := by
      rw [Fin.val_rev]
      omega
    have h2 : n + N - (N - (s : ℕ)) = n + s := by omega
    have h3 : N - (s : ℕ) ≤ n + N := by omega
    simp only [Fin.revPerm_apply, h1, h2, h3, ↓reduceIte, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add]

/-- A non-trivial recurrence valid for all `n ≥ J` can be repaired to one valid for all `n`. -/
theorem isPRecursive_of_eventually (a : ℕ → K) (J d : ℕ) (c : Fin (d + 1) → K[X]) (hc : c ≠ 0)
    (h : ∀ n : ℕ, J ≤ n → ∑ i : Fin (d + 1), (c i).eval (n : K) * a (n + i) = 0) :
    IsPRecursive a := by
  classical
  set P : K[X] := ∏ m ∈ Finset.range J, (Polynomial.X - Polynomial.C (m : K)) with hP
  have hP0 : P ≠ 0 := by
    rw [hP, Finset.prod_ne_zero_iff]
    intro m _
    exact Polynomial.X_sub_C_ne_zero _
  refine ⟨d, fun i ↦ c i * P, ?_, fun n ↦ ?_⟩
  · intro h0
    apply hc
    funext i
    have h1 : c i * P = 0 := congrFun h0 i
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 hP0
  · by_cases hn : J ≤ n
    · calc ∑ i : Fin (d + 1), (c i * P).eval (n : K) * a (n + i)
          = P.eval (n : K) * ∑ i : Fin (d + 1), (c i).eval (n : K) * a (n + i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Polynomial.eval_mul]
            ring
        _ = 0 := by rw [h n hn, mul_zero]
    · have hPn : P.eval (n : K) = 0 := by
        rw [hP, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (not_le.mp hn)) ?_
        simp
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Polynomial.eval_mul, hPn, mul_zero, zero_mul]

/-- A sequence which agrees with a P-recursive sequence from some index on is P-recursive. -/
theorem isPRecursive_of_eventually_eq {a b : ℕ → K} (hb : IsPRecursive b) (J : ℕ)
    (hab : ∀ n : ℕ, J ≤ n → a n = b n) : IsPRecursive a := by
  obtain ⟨d, c, hc, h⟩ := hb
  refine isPRecursive_of_eventually a J d c hc fun n hn ↦ ?_
  rw [← h n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hab (n + i) (by omega)]

/-- The index shift of a P-recursive sequence is P-recursive. -/
theorem isPRecursive_shift {a : ℕ → K} (ha : IsPRecursive a) (k : ℕ) :
    IsPRecursive fun n ↦ a (n + k) := by
  obtain ⟨d, c, hc, h⟩ := ha
  refine ⟨d, fun i ↦ (c i).comp (Polynomial.X + Polynomial.C (k : K)), ?_, fun n ↦ ?_⟩
  · intro h0
    apply hc
    funext i
    refine prec_comp_eq_zero ?_ (congrFun h0 i)
    rw [Polynomial.natDegree_X_add_C]
    exact one_ne_zero
  · rw [← h (n + k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Nat.cast_add]
    rw [show n + (i : ℕ) + k = n + k + i by omega]

/-- A sequence one of whose index shifts is P-recursive is P-recursive. -/
theorem isPRecursive_of_shift {a : ℕ → K} (k : ℕ) (ha : IsPRecursive fun n ↦ a (n + k)) :
    IsPRecursive a := by
  obtain ⟨d, c, hc, h⟩ := ha
  refine isPRecursive_of_eventually a k d
    (fun i ↦ (c i).comp (Polynomial.X - Polynomial.C (k : K))) ?_ fun n hn ↦ ?_
  · intro h0
    apply hc
    funext i
    refine prec_comp_eq_zero ?_ (congrFun h0 i)
    rw [Polynomial.natDegree_X_sub_C]
    exact one_ne_zero
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [← h m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Nat.cast_add, add_sub_cancel_right]
    rw [show m + k + (i : ℕ) = m + i + k by omega]

/-- **Even part.** If `f` is P-recursive, vanishes at the odd indices and `f (2 j) = a j`, then
`a` is P-recursive. -/
theorem isPRecursive_even_part [CharZero K] {f a : ℕ → K} (hf : IsPRecursive f)
    (heven : ∀ j : ℕ, f (2 * j) = a j) (hodd : ∀ j : ℕ, f (2 * j + 1) = 0) :
    IsPRecursive a := by
  classical
  obtain ⟨d, c, hc, h⟩ := hf
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hc
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ, ε = (s₀ : ℕ) % 2 := ⟨_, rfl⟩
  have hs₀d : (s₀ : ℕ) < d + 1 := s₀.isLt
  have hε2 : ε < 2 := by omega
  have hεd : ε ≤ d := by omega
  obtain ⟨L, hL⟩ : ∃ L : K[X], L = Polynomial.C (2 : K) * Polynomial.X + Polynomial.C (ε : K) :=
    ⟨_, rfl⟩
  have hLdeg : L.natDegree ≠ 0 := by
    rw [hL, Polynomial.natDegree_linear two_ne_zero]
    exact one_ne_zero
  obtain ⟨cN, hcN⟩ : ∃ cN : ℕ → K[X], cN = fun s ↦ if hs : s < d + 1 then c ⟨s, hs⟩ else 0 :=
    ⟨_, rfl⟩
  have hcN_val : ∀ s : Fin (d + 1), cN s = c s := fun s ↦ by
    rw [hcN]
    simp only [s.isLt, ↓reduceDIte, Fin.eta]
  refine ⟨d, fun i ↦ if ε ≤ (i : ℕ) ∧ 2 * (i : ℕ) - ε ≤ d then
    (cN (2 * (i : ℕ) - ε)).comp L else 0, ?_, fun j ↦ ?_⟩
  · intro h0
    have hi : ((s₀ : ℕ) + ε) / 2 < d + 1 := by omega
    have h1 := congrFun h0 ⟨((s₀ : ℕ) + ε) / 2, hi⟩
    have e1 : 2 * (((s₀ : ℕ) + ε) / 2) - ε = s₀ := by omega
    have e2 : ε ≤ ((s₀ : ℕ) + ε) / 2 := by omega
    have e3 : (s₀ : ℕ) ≤ d := by omega
    simp only [e1, e2, e3, and_self, ↓reduceIte, hcN_val, Pi.zero_apply] at h1
    exact hs₀ (prec_comp_eq_zero hLdeg h1)
  · obtain ⟨G, hG⟩ : ∃ G : ℕ → K,
        G = fun s ↦ (cN s).eval ((2 * j + ε : ℕ) : K) * f (2 * j + ε + s) := ⟨_, rfl⟩
    have hsum : ∑ s ∈ Finset.range (d + 1), G s = 0 := by
      rw [Finset.sum_range, ← h (2 * j + ε)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hG]
      simp only [hcN_val]
    have hGodd : ∀ s ∈ Finset.range (d + 1), G s ≠ 0 → s % 2 = ε := by
      intro s _ hne
      by_contra hpar
      apply hne
      rw [hG]
      have e : 2 * j + ε + s = 2 * ((2 * j + ε + s) / 2) + 1 := by omega
      simp only
      rw [e, hodd, mul_zero]
    have hgoal : ∑ i : Fin (d + 1), (if ε ≤ (i : ℕ) ∧ 2 * (i : ℕ) - ε ≤ d then
        (cN (2 * (i : ℕ) - ε)).comp L else 0).eval (j : K) * a (j + i) =
        ∑ i ∈ Finset.range (d + 1), if ε ≤ i ∧ 2 * i - ε ≤ d then G (2 * i - ε) else 0 := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hcond : ε ≤ (i : ℕ) ∧ 2 * (i : ℕ) - ε ≤ d
      · have e : 2 * j + ε + (2 * (i : ℕ) - ε) = 2 * (j + i) := by omega
        simp only [hcond, and_self, ↓reduceIte, hG, e, heven, Polynomial.eval_comp, hL,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      · simp only [hcond, ↓reduceIte, Polynomial.eval_zero, zero_mul]
    rw [hgoal, ← Finset.sum_filter, ← hsum, ← Finset.sum_filter_of_ne hGodd]
    refine Finset.sum_nbij' (fun i ↦ 2 * i - ε) (fun s ↦ (s + ε) / 2) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      omega
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      omega
    · intro i _
      rfl

/-- **The shape of statement C30.** If `a` agrees for `j ≥ j₀` with a P-recursive sequence `b`,
then `a` satisfies a non-trivial polynomial recurrence for all `j ≥ j₀`. -/
theorem isPRecursive_shape_from {a b : ℕ → K} (hb : IsPRecursive b) (j₀ : ℕ)
    (hab : ∀ j : ℕ, j₀ ≤ j → a j = b j) :
    ∃ (d : ℕ) (c : Fin (d + 1) → K[X]), c ≠ 0 ∧
      ∀ j : ℕ, j₀ ≤ j → ∑ i : Fin (d + 1), (c i).eval (j : K) * a (j + i) = 0 := by
  obtain ⟨d, c, hc, h⟩ := hb
  refine ⟨d, c, hc, fun j hj ↦ ?_⟩
  rw [← h j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hab (j + i) (by omega)]

end Ising3D
