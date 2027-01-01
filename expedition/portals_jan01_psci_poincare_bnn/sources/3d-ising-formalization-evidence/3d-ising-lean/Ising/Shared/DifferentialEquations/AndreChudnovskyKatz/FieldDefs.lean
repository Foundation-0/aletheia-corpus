import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.Definitions

/-!
# André–Chudnovsky–Katz over `ℚ`: field-level definitions

Definitions used by the stages downstream of Chudnovsky's theorem, with their basic API:

* `ackRemU_map` (L-B0) — the remainder recursion commutes with ring homomorphisms;
* `ackNonNilpPrimes` — the primes `p` at which no `∂ ^ (k p)` is a left multiple of `L mod p`;
* `AckRegularSingularAtK`, `ackIndicialPolyK` — Fuchs' criterion and the indicial polynomial of
  an operator `Σ_{i ≤ n} c i ∂ ^ i` over an arbitrary field, at a point of that field;
* `ackIndicialPolyK_natDegree`, `ackIndicialPolyK_ne_zero` (L-F0 over a field).
-/

open Polynomial

namespace Ising3D

/-- **L-B0.** The remainder recursion `ackRemU` commutes with ring homomorphisms (in particular
with reduction modulo a prime and with base change to a field extension). -/
theorem ackRemU_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : ℕ → R[X])
    (n m i : ℕ) : (ackRemU c n m i).map φ = ackRemU (fun j ↦ (c j).map φ) n m i := by
  induction m generalizing i with
  | zero =>
    by_cases hi : i = 0 <;> simp [ackRemU, hi]
  | succ m ih =>
    by_cases hi : i = 0
    · simp [ackRemU, hi, ← ih, Polynomial.derivative_map]
    · simp [ackRemU, hi, ← ih, Polynomial.derivative_map]

/-- Evaluating the image of an integer polynomial in a commutative ring is `aeval`. -/
theorem ack_eval_map_intCast {K : Type*} [CommRing K] (g : ℤ[X]) (x : K) :
    eval x (g.map (Int.castRingHom K)) = aeval x g := by
  rw [eval_map, aeval_def, algebraMap_int_eq]

/-- The set of primes `p` at which no power `∂ ^ (k p)`, `k ≥ 1`, is a left multiple of the
reduction of `L = Σ_{i ≤ n} c i ∂ ^ i` modulo `p`; stated through the remainders `ackRemU`, so
that no operator ring is needed. -/
def ackNonNilpPrimes (c : ℕ → ℤ[X]) (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∀ k ≥ 1, ∃ i < n, (ackRemU c n (k * p) i).map (Int.castRingHom (ZMod p)) ≠ 0}

/-- Membership in `ackNonNilpPrimes`, unfolded. -/
theorem ack_mem_nonNilpPrimes_iff (c : ℕ → ℤ[X]) (n p : ℕ) :
    p ∈ ackNonNilpPrimes c n ↔ p.Prime ∧
      ∀ k ≥ 1, ∃ i < n, (ackRemU c n (k * p) i).map (Int.castRingHom (ZMod p)) ≠ 0 :=
  Iff.rfl

/-- A prime outside `ackNonNilpPrimes c n` has a nilpotency witness `k ≥ 1`: all remainders
`ackRemU c n (k * p) i`, `i < n`, vanish modulo `p`. -/
theorem ack_exists_remU_map_eq_zero_of_notMem (c : ℕ → ℤ[X]) (n p : ℕ) (hp : p.Prime)
    (h : p ∉ ackNonNilpPrimes c n) :
    ∃ k ≥ 1, ∀ i < n, (ackRemU c n (k * p) i).map (Int.castRingHom (ZMod p)) = 0 := by
  by_contra hcon
  refine h ⟨hp, fun k hk ↦ ?_⟩
  by_contra hk'
  exact hcon ⟨k, hk, fun i hi ↦ by_contra fun hne ↦ hk' ⟨i, hi, hne⟩⟩

section Field

variable {k : Type*} [Field k]

/-- Fuchs' criterion at `α` for the operator `Σ_{i ≤ n} c i ∂ ^ i` over a field `k`:
`ord_α (c n) - n ≤ ord_α (c i) - i` for every nonzero coefficient `c i`, `i ≤ n`. -/
def AckRegularSingularAtK (c : ℕ → k[X]) (n : ℕ) (α : k) : Prop :=
  ∀ i ≤ n, c i ≠ 0 → ((c n).rootMultiplicity α : ℤ) - n ≤ ((c i).rootMultiplicity α : ℤ) - i

/-- The indicial polynomial at `α` of the operator `Σ_{i ≤ n} c i ∂ ^ i` over a field `k`:
with `e = ord_α (c n)`, it is
`Σ_{i ≤ n, n ≤ e + i} (c i)^{[e + i - n]}(α) · x (x - 1) ⋯ (x - i + 1)`
(`c^{[j]}` the `j`-th Hasse derivative). -/
noncomputable def ackIndicialPolyK (c : ℕ → k[X]) (n : ℕ) (α : k) : k[X] :=
  ∑ i ∈ Finset.range (n + 1),
    if n ≤ (c n).rootMultiplicity α + i then
      C ((hasseDeriv ((c n).rootMultiplicity α + i - n) (c i)).eval α) * descPochhammer k i
    else 0

/-- The Hasse derivative of order `ord_α p` of a nonzero polynomial `p` does not vanish at
`α`. -/
theorem ack_eval_hasseDeriv_rootMultiplicity_ne_zero (p : k[X]) (hp : p ≠ 0) (α : k) :
    (hasseDeriv (p.rootMultiplicity α) p).eval α ≠ 0 := by
  rw [← taylor_coeff, rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  have h0 : taylor α p ≠ 0 := fun h ↦ hp ((taylor_injective α) (by simpa using h))
  simpa [trailingCoeff] using (trailingCoeff_ne_zero.mpr h0)

/-- The Hasse derivatives of order `< ord_α p` vanish at `α`. -/
theorem ack_eval_hasseDeriv_eq_zero_of_lt (p : k[X]) (α : k) (j : ℕ)
    (hj : j < p.rootMultiplicity α) : (hasseDeriv j p).eval α = 0 := by
  rw [← taylor_coeff]
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply] at hj
  exact coeff_eq_zero_of_lt_natTrailingDegree hj

/-- If the Hasse derivatives of orders `< e` of a nonzero polynomial vanish at `α`, then
`e ≤ ord_α p`. -/
theorem ack_le_rootMultiplicity_of_hasseDeriv (p : k[X]) (hp : p ≠ 0) (α : k) (e : ℕ)
    (h : ∀ j < e, (hasseDeriv j p).eval α = 0) : e ≤ p.rootMultiplicity α := by
  by_contra hlt
  exact ack_eval_hasseDeriv_rootMultiplicity_ne_zero p hp α (h _ (not_le.mp hlt))

/-- **L-F0 over a field** (coefficient form): the coefficient of `x ^ n` of the indicial
polynomial is the (nonzero) lowest Taylor coefficient of `c n` at `α`. -/
theorem ackIndicialPolyK_coeff (c : ℕ → k[X]) (n : ℕ) (α : k) :
    (ackIndicialPolyK c n α).coeff n =
      (hasseDeriv ((c n).rootMultiplicity α) (c n)).eval α := by
  classical
  rw [ackIndicialPolyK, finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero]
  · have hmon : (descPochhammer k n).coeff n = 1 := by
      have h := (monic_descPochhammer k n).coeff_natDegree
      rwa [descPochhammer_natDegree] at h
    simp [coeff_C_mul, hmon]
  · intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    split_ifs
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree]),
        mul_zero]
    · simp

/-- The indicial polynomial over a field has degree at most `n`. -/
theorem ackIndicialPolyK_natDegree_le (c : ℕ → k[X]) (n : ℕ) (α : k) :
    (ackIndicialPolyK c n α).natDegree ≤ n := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  split_ifs
  · exact (natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree k i).le.trans hin)
  · simp

/-- **L-F0 over a field**: if `c n ≠ 0`, the indicial polynomial is nonzero. -/
theorem ackIndicialPolyK_ne_zero (c : ℕ → k[X]) (n : ℕ) (hn : c n ≠ 0) (α : k) :
    ackIndicialPolyK c n α ≠ 0 := by
  intro h
  have h1 := ackIndicialPolyK_coeff c n α
  rw [h, coeff_zero] at h1
  exact ack_eval_hasseDeriv_rootMultiplicity_ne_zero (c n) hn α h1.symm

/-- **L-F0 over a field**: if `c n ≠ 0`, the indicial polynomial has degree exactly `n`. -/
theorem ackIndicialPolyK_natDegree (c : ℕ → k[X]) (n : ℕ) (hn : c n ≠ 0) (α : k) :
    (ackIndicialPolyK c n α).natDegree = n := by
  refine le_antisymm (ackIndicialPolyK_natDegree_le c n α) (le_natDegree_of_ne_zero ?_)
  rw [ackIndicialPolyK_coeff]
  exact ack_eval_hasseDeriv_rootMultiplicity_ne_zero (c n) hn α

/-- Fuchs' criterion holds trivially at a point which is not a root of the leading
coefficient. -/
theorem ackRegularSingularAtK_of_eval_ne_zero (c : ℕ → k[X]) (n : ℕ) (α : k)
    (h : (c n).eval α ≠ 0) : AckRegularSingularAtK c n α := by
  intro i hi _
  have h0 : (c n).rootMultiplicity α = 0 := rootMultiplicity_eq_zero h
  rw [h0]
  have : (0 : ℤ) ≤ ((c i).rootMultiplicity α : ℤ) := Int.natCast_nonneg _
  have hi' : (i : ℤ) ≤ n := Int.ofNat_le.mpr hi
  simp only [Nat.cast_zero]
  linarith

/-- Fuchs' criterion is empty for operators of order `0`. -/
theorem ackRegularSingularAtK_zero (c : ℕ → k[X]) (α : k) : AckRegularSingularAtK c 0 α := by
  intro i hi _
  obtain rfl := Nat.le_zero.mp hi
  exact le_rfl

/-- At a point which is not a root of the leading coefficient, the indicial polynomial is
`c n (α) · x (x - 1) ⋯ (x - n + 1)`. -/
theorem ackIndicialPolyK_of_eval_ne_zero (c : ℕ → k[X]) (n : ℕ) (α : k)
    (h : (c n).eval α ≠ 0) :
    ackIndicialPolyK c n α = C ((c n).eval α) * descPochhammer k n := by
  have h0 : (c n).rootMultiplicity α = 0 := rootMultiplicity_eq_zero h
  rw [ackIndicialPolyK, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp [h0]
  · intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have : ¬ n ≤ (c n).rootMultiplicity α + i := by rw [h0]; omega
    simp [this]

/-- The roots of the falling factorial `x (x - 1) ⋯ (x - N + 1)` are the images of the integers
`0, …, N - 1`. -/
theorem ack_eval_descPochhammer_eq_zero (N : ℕ) (ρ : k)
    (h : (descPochhammer k N).eval ρ = 0) : ∃ j < N, ρ = (j : k) := by
  induction N with
  | zero => simp at h
  | succ N ih =>
    rw [descPochhammer_succ_right, eval_mul, mul_eq_zero] at h
    rcases h with h | h
    · obtain ⟨j, hj, rfl⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · refine ⟨N, Nat.lt_succ_self N, ?_⟩
      simpa [sub_eq_zero] using h

end Field

end Ising3D
