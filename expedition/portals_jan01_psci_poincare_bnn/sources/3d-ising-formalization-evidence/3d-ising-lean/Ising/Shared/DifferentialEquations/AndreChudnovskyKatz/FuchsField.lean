import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Cofactor
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Symbol

/-!
# André–Chudnovsky–Katz over `ℚ`, stage C: right factors of `∂ ^ N` are Fuchsian

`ack_regular_of_remU_eq_zero` (L-C1): over any field, if all remainders `ackRemU c n N i`,
`i < n`, vanish (so that `(c n) ^ N ∂ ^ N` is a left multiple of `L = Σ_{i ≤ n} c i ∂ ^ i`), then
`L` satisfies Fuchs' criterion at every point `α` and every root of its indicial polynomial at
`α` is the image of an integer of `[0, N)`.
-/

open Polynomial

namespace Ising3D

/-- **L-C1.** Any field, any characteristic, any `N`: if `(c n) ^ N ∂ ^ N` is a left multiple of
`L = Σ_{i ≤ n} c i ∂ ^ i` (all `ackRemU c n N i = 0`, `i < n`; `c n ≠ 0`), then `L` is Fuchsian
at every `α` and every indicial root at `α` is the image of an integer `j < N`.

Proof (referee report, section 3, in the operator-ring-free form of the hand-off). The case
`n = 0` is immediate. For `n ≥ 1` apply `ack_cofactor_identity` in the model
`A = Module.End k[x] (ℤ → k[x])`, `x := ackSymX k α`, `d := ackSymD k`
(`ackSymD_mul_ackSymX`), and evaluate both sides at `δ₀ = Pi.single 0 1`:
`T ^ N ∂ ^ N δ₀ = W (L δ₀)`. By `ackOpEval_ackSym_low` (three times: for `L` on `δ₀`, for `W`
on `L δ₀`, for `T ^ N ∂ ^ N` on `δ₀`), comparing the lowest nonzero components gives
`σ_W(x + w_L) · σ_L(x) = h · x (x - 1) ⋯ (x - N + 1)` with `h ≠ 0`, where `w_L`, `w_W` are the
lowest Euler weights of `L`, `W` and `σ` their symbols. Since `deg σ_W ≤ N - n`
(`ackCofW_eq_zero_of_lt`) and `deg σ_L ≤ n`, `deg σ_L = n`: the term `c n` lies in the lowest
weight, which is Fuchs' criterion, and `σ_L = ackIndicialPolyK c n α` divides
`h · x (x - 1) ⋯ (x - N + 1)` (`ack_eval_descPochhammer_eq_zero`). -/
theorem ack_regular_of_remU_eq_zero {k : Type*} [Field k] (c : ℕ → k[X]) (n N : ℕ)
    (hn : c n ≠ 0) (hN : ∀ i < n, ackRemU c n N i = 0) (α : k) :
    AckRegularSingularAtK c n α ∧
      ∀ ρ ∈ (ackIndicialPolyK c n α).roots, ∃ j < N, ρ = (j : k) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · refine ⟨ackRegularSingularAtK_zero c α, fun ρ hρ ↦ ?_⟩
    exfalso
    have hdeg := ackIndicialPolyK_natDegree c 0 hn α
    rw [eq_C_of_natDegree_eq_zero hdeg, roots_C] at hρ
    exact Multiset.notMem_zero ρ hρ
  -- the operator identity in the model
  have hid := ack_cofactor_identity (ackSymX k α) (ackSymD k) (ackSymD_mul_ackSymX k α) c n
    hnpos N
  have hU : ackOpEval (ackSymX k α) (ackSymD k) (ackRemU c n N) n = 0 := by
    rw [ackOpEval]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [hN i (Finset.mem_range.mp hi), map_zero, zero_mul]
  rw [hU, add_zero] at hid
  -- `T ^ N ∂ ^ N` as an operator with a coefficient family
  have hT : ackOpEval (ackSymX k α) (ackSymD k) (fun i ↦ if i = N then c n ^ N else 0) (N + 1) =
      aeval (ackSymX k α) (c n ^ N) * ackSymD k ^ N := by
    rw [ackOpEval, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp
    · intro i hi
      have hne : i ≠ N := (Finset.mem_range.mp hi).ne
      simp [hne]
  -- the vector `δ₀`
  have hδ0 : ∀ j < (0 : ℤ), (fun j : ℤ ↦ if j = 0 then (1 : k[X]) else 0) j = 0 :=
    fun j hj ↦ by simp [hj.ne]
  -- lowest weights of `T ^ N ∂ ^ N` and of `L`
  obtain ⟨wT, hyTw, hσT⟩ := ack_exists_lowest_weight (fun i ↦ if i = N then c n ^ N else 0)
    (N + 1) α ⟨N, Nat.lt_succ_self N, by simp [pow_ne_zero N hn]⟩
  obtain ⟨wL, hyLw, hσL⟩ := ack_exists_lowest_weight c (n + 1) α ⟨n, Nat.lt_succ_self n, hn⟩
  have hTlow := ackOpEval_ackSym_low α (fun i ↦ if i = N then c n ^ N else 0) (N + 1) wT hyTw
    (fun j : ℤ ↦ if j = 0 then (1 : k[X]) else 0) 0 hδ0
  have hLlow := ackOpEval_ackSym_low α c (n + 1) wL hyLw
    (fun j : ℤ ↦ if j = 0 then (1 : k[X]) else 0) 0 hδ0
  simp only [zero_add, ↓reduceIte, mul_one, Int.cast_zero, C_0, add_zero, comp_X] at hTlow hLlow
  -- the cofactor is nonzero
  have hWne : ∃ i < N + 1, ackCofW c n N i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hW0 : ackOpEval (ackSymX k α) (ackSymD k) (ackCofW c n N) (N + 1) = 0 := by
      rw [ackOpEval]
      exact Finset.sum_eq_zero fun i hi ↦ by
        rw [hcon i (Finset.mem_range.mp hi), map_zero, zero_mul]
    rw [hW0, zero_mul, ← hT] at hid
    have h1 := hTlow.2
    rw [hid] at h1
    exact hσT h1.symm
  obtain ⟨wW, hyWw, hσW⟩ := ack_exists_lowest_weight (ackCofW c n N) (N + 1) α hWne
  have hWlow := ackOpEval_ackSym_low α (ackCofW c n N) (N + 1) wW hyWw
    (ackOpEval (ackSymX k α) (ackSymD k) c (n + 1)
      (fun j : ℤ ↦ if j = 0 then (1 : k[X]) else 0)) wL hLlow.1
  rw [hLlow.2] at hWlow
  have hfun : ackOpEval (ackSymX k α) (ackSymD k) (fun i ↦ if i = N then c n ^ N else 0) (N + 1)
      (fun j : ℤ ↦ if j = 0 then (1 : k[X]) else 0) =
      ackOpEval (ackSymX k α) (ackSymD k) (ackCofW c n N) (N + 1)
        (ackOpEval (ackSymX k α) (ackSymD k) c (n + 1)
          (fun j : ℤ ↦ if j = 0 then (1 : k[X]) else 0)) := by
    rw [hT, hid]
    rfl
  -- comparison of the lowest components
  have hcomp0 : (ackSymbol (ackCofW c n N) (N + 1) α wW).comp (X + C ((wL : ℤ) : k)) ≠ 0 := by
    intro h0
    apply hσW
    have h1 := congrArg (fun p : k[X] ↦ p.comp (X - C ((wL : ℤ) : k))) h0
    simpa [comp_assoc] using h1
  have hw : wT = wL + wW := by
    rcases lt_trichotomy wT (wL + wW) with h | h | h
    · exfalso
      have h1 := hWlow.1 wT h
      rw [← hfun, hTlow.2] at h1
      exact hσT h1
    · exact h
    · exfalso
      have h1 := hTlow.1 (wL + wW) h
      rw [hfun, hWlow.2] at h1
      exact mul_ne_zero hcomp0 hσL h1
  have hprod : ackSymbol (fun i ↦ if i = N then c n ^ N else 0) (N + 1) α wT =
      (ackSymbol (ackCofW c n N) (N + 1) α wW).comp (X + C ((wL : ℤ) : k)) *
        ackSymbol c (n + 1) α wL := by
    rw [← hTlow.2, hfun, hw, hWlow.2]
  -- the symbol of `T ^ N ∂ ^ N`
  have hσTform : ackSymbol (fun i ↦ if i = N then c n ^ N else 0) (N + 1) α wT =
      C (if 0 ≤ wT + N then (taylor α (c n ^ N)).coeff (wT + N).toNat else 0) *
        descPochhammer k N := by
    rw [ackSymbol, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp only [↓reduceIte, zero_add]
      split_ifs <;> simp
    · intro i hi
      have hne : i ≠ N := (Finset.mem_range.mp hi).ne
      simp [hne]
  have hh0 : (if 0 ≤ wT + N then (taylor α (c n ^ N)).coeff (wT + N).toNat else 0) ≠ 0 := by
    intro h0
    rw [hσTform, h0, C_0, zero_mul] at hσT
    exact hσT rfl
  -- degrees
  have hdT : (ackSymbol (fun i ↦ if i = N then c n ^ N else 0) (N + 1) α wT).natDegree = N := by
    rw [hσTform, natDegree_C_mul hh0, descPochhammer_natDegree]
  have hdW : (ackSymbol (ackCofW c n N) (N + 1) α wW).natDegree ≤ N - n :=
    ackSymbol_natDegree_le _ _ _ _ (N - n) fun i hi ↦ ackCofW_eq_zero_of_lt c n N i (by omega)
  have hdL : (ackSymbol c (n + 1) α wL).natDegree ≤ n :=
    Nat.lt_succ_iff.mp (ackSymbol_natDegree_lt c (n + 1) (Nat.succ_pos n) α wL)
  have hmul : N = (ackSymbol (ackCofW c n N) (N + 1) α wW).natDegree +
      (ackSymbol c (n + 1) α wL).natDegree := by
    have h1 := congrArg natDegree hprod
    rw [hdT, natDegree_mul hcomp0 hσL, natDegree_comp, natDegree_X_add_C, mul_one] at h1
    exact h1
  obtain ⟨iW, -, hiWne⟩ := hWne
  have hNn : n ≤ N := by
    by_contra hlt
    exact hiWne (ackCofW_eq_zero_of_lt c n N iW (by omega))
  have hdLn : (ackSymbol c (n + 1) α wL).natDegree = n := by omega
  -- the lowest weight of `L` is `e - n`
  have htop : (ackSymbol c (n + 1) α wL).coeff n ≠ 0 := by
    have h1 := leadingCoeff_ne_zero.mpr hσL
    rwa [leadingCoeff, hdLn] at h1
  rw [ackSymbol_coeff_top] at htop
  have hwLn : 0 ≤ wL + n := by
    by_contra hneg
    simp [hneg] at htop
  simp only [hwLn, ↓reduceIte] at htop
  have hge : ((c n).rootMultiplicity α : ℤ) ≤ wL + n := by
    by_contra hlt
    apply htop
    rw [taylor_coeff]
    exact ack_eval_hasseDeriv_eq_zero_of_lt (c n) α _ (by omega)
  have hle : wL ≤ ((c n).rootMultiplicity α : ℤ) - n := by
    by_contra hlt
    have h1 := hyLw n (Nat.lt_succ_self n) ((c n).rootMultiplicity α) (by omega)
    rw [taylor_coeff] at h1
    exact ack_eval_hasseDeriv_rootMultiplicity_ne_zero (c n) hn α h1
  have hwL : wL = ((c n).rootMultiplicity α : ℤ) - n := by omega
  refine ⟨fun i hi hci ↦ ?_, fun ρ hρ ↦ ?_⟩
  · by_contra hlt
    have h1 := hyLw i (Nat.lt_succ_of_le hi) ((c i).rootMultiplicity α) (by omega)
    rw [taylor_coeff] at h1
    exact ack_eval_hasseDeriv_rootMultiplicity_ne_zero (c i) hci α h1
  · have hΦ : ackSymbol c (n + 1) α wL = ackIndicialPolyK c n α := by
      rw [hwL]
      exact ackSymbol_eq_ackIndicialPolyK c n α
    have hroot : eval ρ (ackIndicialPolyK c n α) = 0 := (mem_roots'.mp hρ).2
    have h1 : eval ρ (ackSymbol (fun i ↦ if i = N then c n ^ N else 0) (N + 1) α wT) = 0 := by
      rw [hprod, eval_mul, hΦ, hroot, mul_zero]
    rw [hσTform, eval_mul, eval_C, mul_eq_zero] at h1
    exact ack_eval_descPochhammer_eq_zero N ρ (h1.resolve_left hh0)

end Ising3D
