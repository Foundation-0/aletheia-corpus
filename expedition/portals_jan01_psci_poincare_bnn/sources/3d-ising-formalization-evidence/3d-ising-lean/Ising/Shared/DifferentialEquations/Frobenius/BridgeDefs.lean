import Ising.Shared.DifferentialEquations.Frobenius.Theta

/-!
# From an operator `q : ℕ →₀ ℚ[X]` at a real point `a` to the `θ`-normal form: definitions

Let `q = Σ_i c_i ∂^i` have order `n = ackOrd q`, let `e` be the order of vanishing of `c_n` at
`a`, and put `k_i = e + i - n` (truncated subtraction).  In the local variable `s = a - t`,
with `f(s) = g(a - s)` (so `g^{(i)}(a - s) = (-1)^i f^{(i)}(s)`), Fuchs' criterion gives
`c_i(a - s) = (-s)^{k_i} D_i(-s)` and

`s^n Σ_i c_i(a - s) (-1)^i f^{(i)}(s) = s^e Σ_{j ≤ n} m_j(s) θ^j f (s)`

with the coefficients `m_j = frobBridgeCoeff q a j` defined here (polynomials in `s`).

* `frobBridgePoly`, `frobBridgeOrd`, `frobBridgeShift`, `frobBridgeQuot`, `frobBridgeBeta`,
  `frobBridgeCoeff` — the data `c_i`, `e`, `k_i`, `D_i`, `β_i`, `m_j`;
* `frobBridgeBeta_zero` — `β_i(0) = (-1)^{e+n} c_i^{[e+i-n]}(a)` if `n ≤ e + i`, else `0`
  (no hypothesis on `q`);
* `frobBridge_thetaOp` — the operator identity above, under Fuchs' criterion.

All statements of this file are proved (the operator identity uses the locked Stirling
conversion `frob_pow_mul_iteratedDeriv`).
-/

open Polynomial Filter Topology

namespace Ising3D

/-- The coefficient `c_i` of `q = Σ_i c_i ∂^i`, as a real polynomial. -/
noncomputable def frobBridgePoly (q : ℕ →₀ ℚ[X]) (i : ℕ) : ℝ[X] := (q i).map (algebraMap ℚ ℝ)

/-- `e`: the order of vanishing at `a` of the leading coefficient of `q`. -/
noncomputable def frobBridgeOrd (q : ℕ →₀ ℚ[X]) (a : ℝ) : ℕ := ackOrdAt (q (ackOrd q)) (a : ℂ)

/-- `k_i = e + i - n` (truncated subtraction): the power of `t - a` that Fuchs' criterion
forces into `c_i`. -/
noncomputable def frobBridgeShift (q : ℕ →₀ ℚ[X]) (a : ℝ) (i : ℕ) : ℕ :=
  frobBridgeOrd q a + i - ackOrd q

/-- `D_i`, a polynomial in `x = t - a`: the Taylor expansion of `c_i` at `a` with its `k_i`
lowest coefficients removed and shifted down, so that `c_i(a + x) = x^{k_i} D_i(x)` under
Fuchs' criterion. -/
noncomputable def frobBridgeQuot (q : ℕ →₀ ℚ[X]) (a : ℝ) (i : ℕ) : ℝ[X] :=
  divX^[frobBridgeShift q a i] (taylor a (frobBridgePoly q i))

/-- The Euler coefficient `β_i(s) = (-1)^{k_i + i} s^{(n + k_i) - (e + i)} D_i(-s)`, so that
`s^n c_i(a - s) (-1)^i f^{(i)}(s) = s^e β_i(s) · s^i f^{(i)}(s)` under Fuchs' criterion. -/
noncomputable def frobBridgeBeta (q : ℕ →₀ ℚ[X]) (a : ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  (-1) ^ (frobBridgeShift q a i + i) *
    s ^ (ackOrd q + frobBridgeShift q a i - (frobBridgeOrd q a + i)) *
      (frobBridgeQuot q a i).eval (-s)

/-- The `θ`-coefficient `m_j(s) = Σ_i β_i(s) · [x^j](x (x - 1) ⋯ (x - i + 1))`. -/
noncomputable def frobBridgeCoeff (q : ℕ →₀ ℚ[X]) (a : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ q.support, frobBridgeBeta q a i s * (descPochhammer ℝ i).coeff j

/-! ## Polynomial preliminaries -/

/-- Coefficients of an iterated `divX`. -/
theorem frob_coeff_iterate_divX (p : ℝ[X]) (k N : ℕ) :
    (divX^[k] p).coeff N = p.coeff (N + k) := by
  induction k generalizing N with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', coeff_divX, ih, add_right_comm, add_assoc]

/-- A polynomial whose `k` lowest coefficients vanish is `X^k` times its `k`-fold `divX`. -/
theorem frob_X_pow_mul_iterate_divX (p : ℝ[X]) (k : ℕ) (h : ∀ l < k, p.coeff l = 0) :
    X ^ k * divX^[k] p = p := by
  ext N
  rw [coeff_X_pow_mul', frob_coeff_iterate_divX]
  split_ifs with hN
  · rw [Nat.sub_add_cancel hN]
  · exact (h N (not_le.mp hN)).symm

/-- **B.1.** The order of vanishing at a real point, computed over `ℝ`. -/
theorem frob_ackOrdAt_eq (p : ℚ[X]) (a : ℝ) :
    ackOrdAt p (a : ℂ) = (p.map (algebraMap ℚ ℝ)).rootMultiplicity a := by
  rw [ackOrdAt, eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective a, Polynomial.map_map]
  rfl

/-- **B.1 for the leading coefficient.** `e` is the root multiplicity of `c_n` at `a`. -/
theorem frobBridgeOrd_eq (q : ℕ →₀ ℚ[X]) (a : ℝ) :
    frobBridgeOrd q a = (frobBridgePoly q (ackOrd q)).rootMultiplicity a :=
  frob_ackOrdAt_eq _ a

/-- The Taylor coefficients of order `< ord_a p` of a real polynomial vanish at `a`. -/
theorem frob_taylor_coeff_eq_zero_of_lt (p : ℝ[X]) (a : ℝ) (l : ℕ)
    (hl : l < p.rootMultiplicity a) : (taylor a p).coeff l = 0 := by
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply] at hl
  exact coeff_eq_zero_of_lt_natTrailingDegree hl

/-- The Taylor coefficient of order `ord_a p` of a nonzero real polynomial does not vanish. -/
theorem frob_taylor_coeff_rootMultiplicity_ne_zero (p : ℝ[X]) (hp : p ≠ 0) (a : ℝ) :
    (taylor a p).coeff (p.rootMultiplicity a) ≠ 0 := by
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  have h0 : taylor a p ≠ 0 := fun h ↦ hp ((taylor_injective a) (by simpa using h))
  simpa [trailingCoeff] using (trailingCoeff_ne_zero.mpr h0)

/-- Every index in the support of `q` is at most the order of `q`. -/
theorem frob_le_ackOrd (q : ℕ →₀ ℚ[X]) {i : ℕ} (hi : i ∈ q.support) : i ≤ ackOrd q :=
  Finset.le_sup (f := id) hi

/-- The order of a nonzero operator is in its support. -/
theorem frob_ackOrd_mem_support (q : ℕ →₀ ℚ[X]) (hq : q ≠ 0) : ackOrd q ∈ q.support := by
  have hne : q.support.Nonempty := Finsupp.support_nonempty_iff.mpr hq
  obtain ⟨i, hi, hsup⟩ := Finset.exists_mem_eq_sup q.support hne id
  rw [ackOrd, hsup]
  exact hi

/-! ## The data of the bridge -/

/-- **B.2 (value at `0`).** `D_i(0) = c_i^{[k_i]}(a)`, the `k_i`-th Hasse derivative. -/
theorem frobBridgeQuot_eval_zero (q : ℕ →₀ ℚ[X]) (a : ℝ) (i : ℕ) :
    (frobBridgeQuot q a i).eval 0 =
      (hasseDeriv (frobBridgeShift q a i) (frobBridgePoly q i)).eval a := by
  rw [← coeff_zero_eq_eval_zero, frobBridgeQuot, frob_coeff_iterate_divX, zero_add, taylor_coeff]

/-- Fuchs' criterion says `k_i ≤ ord_a c_i` on the support of `q`. -/
theorem frobBridgeShift_le_rootMultiplicity (q : ℕ →₀ ℚ[X]) (a : ℝ)
    (hreg : AckRegularSingularAt q (a : ℂ)) {i : ℕ} (hi : i ∈ q.support) :
    frobBridgeShift q a i ≤ (frobBridgePoly q i).rootMultiplicity a := by
  have h := hreg i hi
  rw [frob_ackOrdAt_eq (q i) a] at h
  change ((frobBridgeOrd q a : ℕ) : ℤ) - ackOrd q ≤
    (((frobBridgePoly q i).rootMultiplicity a : ℕ) : ℤ) - i at h
  unfold frobBridgeShift
  omega

/-- **B.2 (factorisation).** Under Fuchs' criterion, `c_i(a - s) = (-s)^{k_i} D_i(-s)` for
`i` in the support of `q`. -/
theorem frobBridgePoly_eval_sub (q : ℕ →₀ ℚ[X]) (a : ℝ)
    (hreg : AckRegularSingularAt q (a : ℂ)) {i : ℕ} (hi : i ∈ q.support) (s : ℝ) :
    (frobBridgePoly q i).eval (a - s) =
      (-s) ^ frobBridgeShift q a i * (frobBridgeQuot q a i).eval (-s) := by
  have hk := frobBridgeShift_le_rootMultiplicity q a hreg hi
  have hfac : X ^ frobBridgeShift q a i * frobBridgeQuot q a i = taylor a (frobBridgePoly q i) :=
    frob_X_pow_mul_iterate_divX _ _ fun l hl ↦
      frob_taylor_coeff_eq_zero_of_lt _ a l (hl.trans_le hk)
  have h1 : (frobBridgePoly q i).eval (a - s) = (taylor a (frobBridgePoly q i)).eval (-s) := by
    rw [taylor_eval]
    congr 1
    ring
  rw [h1, ← hfac, eval_mul, eval_pow, eval_X]

/-- **B.2 (`β_i` at `0`).** `β_i(0) = (-1)^{e+n} c_i^{[e+i-n]}(a)` if `n ≤ e + i`, and
`β_i(0) = 0` otherwise.  No hypothesis on `q` is needed. -/
theorem frobBridgeBeta_zero (q : ℕ →₀ ℚ[X]) (a : ℝ) (i : ℕ) :
    frobBridgeBeta q a i 0 =
      if ackOrd q ≤ frobBridgeOrd q a + i then
        (-1) ^ (frobBridgeOrd q a + ackOrd q) *
          (hasseDeriv (frobBridgeOrd q a + i - ackOrd q) (frobBridgePoly q i)).eval a
      else 0 := by
  unfold frobBridgeBeta
  rw [neg_zero, frobBridgeQuot_eval_zero]
  unfold frobBridgeShift
  split_ifs with h
  · have h1 : ackOrd q + (frobBridgeOrd q a + i - ackOrd q) - (frobBridgeOrd q a + i) = 0 := by
      omega
    have h2 : (-1 : ℝ) ^ (frobBridgeOrd q a + i - ackOrd q + i) =
        (-1) ^ (frobBridgeOrd q a + ackOrd q) := by
      have h3 : frobBridgeOrd q a + i - ackOrd q + i + 2 * ackOrd q =
          frobBridgeOrd q a + ackOrd q + 2 * i := by omega
      have h4 := congrArg (fun N : ℕ ↦ (-1 : ℝ) ^ N) h3
      simpa [pow_add, pow_mul] using h4
    rw [h1, h2, pow_zero, mul_one]
  · have h1 : ackOrd q + (frobBridgeOrd q a + i - ackOrd q) - (frobBridgeOrd q a + i) ≠ 0 := by
      omega
    rw [zero_pow h1, mul_zero, zero_mul]

/-- The coefficients `β_i` are analytic everywhere (they are polynomials). -/
theorem frobBridgeBeta_analyticAt (q : ℕ →₀ ℚ[X]) (a : ℝ) (i : ℕ) (s : ℝ) :
    AnalyticAt ℝ (frobBridgeBeta q a i) s := by
  have h1 : AnalyticAt ℝ (fun x : ℝ ↦ (frobBridgeQuot q a i).eval (-x)) s := by
    have h2 : AnalyticAt ℝ (fun x : ℝ ↦ ((frobBridgeQuot q a i).comp (-X)).eval x) s :=
      AnalyticOnNhd.eval_polynomial _ s (Set.mem_univ s)
    simpa [eval_comp] using h2
  exact (analyticAt_const.mul (analyticAt_id.pow _)).mul h1

/-- The `θ`-coefficients `m_j` are analytic everywhere (they are polynomials). -/
theorem frobBridgeCoeff_analyticAt (q : ℕ →₀ ℚ[X]) (a : ℝ) (j : ℕ) (s : ℝ) :
    AnalyticAt ℝ (frobBridgeCoeff q a j) s :=
  Finset.analyticAt_fun_sum _ fun i _ ↦ (frobBridgeBeta_analyticAt q a i s).mul analyticAt_const

/-! ## The operator identity -/

/-- **B.3 (one term).** Under Fuchs' criterion, for `i` in the support of `q`:
`s^n c_i(a - s) (-1)^i = s^e β_i(s) s^i`. -/
theorem frobBridgeBeta_mul_pow (q : ℕ →₀ ℚ[X]) (a : ℝ)
    (hreg : AckRegularSingularAt q (a : ℂ)) {i : ℕ} (hi : i ∈ q.support) (s : ℝ) :
    s ^ ackOrd q * ((frobBridgePoly q i).eval (a - s) * (-1) ^ i) =
      s ^ frobBridgeOrd q a * (frobBridgeBeta q a i s * s ^ i) := by
  rw [frobBridgePoly_eval_sub q a hreg hi, frobBridgeBeta, neg_pow]
  have h1 : ackOrd q + frobBridgeShift q a i =
      frobBridgeOrd q a + (ackOrd q + frobBridgeShift q a i - (frobBridgeOrd q a + i)) + i := by
    unfold frobBridgeShift
    omega
  have h2 : s ^ ackOrd q * s ^ frobBridgeShift q a i =
      s ^ frobBridgeOrd q a *
        s ^ (ackOrd q + frobBridgeShift q a i - (frobBridgeOrd q a + i)) * s ^ i := by
    rw [← pow_add, ← pow_add, ← pow_add, ← h1]
  calc s ^ ackOrd q * ((-1) ^ frobBridgeShift q a i * s ^ frobBridgeShift q a i *
          (frobBridgeQuot q a i).eval (-s) * (-1) ^ i)
      = (s ^ ackOrd q * s ^ frobBridgeShift q a i) * ((-1) ^ frobBridgeShift q a i * (-1) ^ i) *
          (frobBridgeQuot q a i).eval (-s) := by ring
    _ = s ^ frobBridgeOrd q a * ((-1) ^ (frobBridgeShift q a i + i) *
          s ^ (ackOrd q + frobBridgeShift q a i - (frobBridgeOrd q a + i)) *
          (frobBridgeQuot q a i).eval (-s) * s ^ i) := by
        rw [h2, pow_add]
        ring

/-- **B.3–B.4 (operator identity).** Under Fuchs' criterion at `a`, for `f` analytic at `s`:
`s^n Σ_i c_i(a - s) (-1)^i f^{(i)}(s) = s^e Σ_{j ≤ n} m_j(s) θ^j f (s)`
with `n = ackOrd q`, `e = frobBridgeOrd q a`, `m_j = frobBridgeCoeff q a j`. -/
theorem frobBridge_thetaOp (q : ℕ →₀ ℚ[X]) (a : ℝ) (hreg : AckRegularSingularAt q (a : ℂ))
    {f : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s) :
    s ^ ackOrd q * ∑ i ∈ q.support,
        (frobBridgePoly q i).eval (a - s) * ((-1) ^ i * iteratedDeriv i f s) =
      s ^ frobBridgeOrd q a * frobThetaOp (frobBridgeCoeff q a) (ackOrd q) f s := by
  -- the right-hand side, with the two sums exchanged and Stirling's conversion undone
  have hR : frobThetaOp (frobBridgeCoeff q a) (ackOrd q) f s =
      ∑ i ∈ q.support, frobBridgeBeta q a i s * (s ^ i * iteratedDeriv i f s) := by
    unfold frobThetaOp frobBridgeCoeff
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ ackOrd q := frob_le_ackOrd q hi
    rw [frob_pow_mul_iteratedDeriv hf i, Finset.mul_sum]
    have hsub : Finset.range (i + 1) ⊆ Finset.range (ackOrd q + 1) :=
      Finset.range_subset_range.mpr (Nat.succ_le_succ hin)
    rw [Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · intro j _ hj
      have hij : i < j := by
        by_contra hcon
        exact hj (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hcon)))
      rw [coeff_eq_zero_of_natDegree_lt (by rwa [descPochhammer_natDegree])]
      ring
  rw [hR, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h := frobBridgeBeta_mul_pow q a hreg hi s
  calc s ^ ackOrd q * ((frobBridgePoly q i).eval (a - s) * ((-1) ^ i * iteratedDeriv i f s))
      = s ^ ackOrd q * ((frobBridgePoly q i).eval (a - s) * (-1) ^ i) *
          iteratedDeriv i f s := by ring
    _ = s ^ frobBridgeOrd q a * (frobBridgeBeta q a i s * (s ^ i * iteratedDeriv i f s)) := by
        rw [h]
        ring

end Ising3D
