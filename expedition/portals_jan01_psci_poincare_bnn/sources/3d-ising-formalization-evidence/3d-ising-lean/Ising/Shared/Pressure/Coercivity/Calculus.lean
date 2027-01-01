import Ising.Shared.Pressure.Coercivity.Definitions

/-!
# Curvature floors: log-sum-exp calculus and the conditional variance inequality

Abstract tools of the module `coerc_`.

* `coerc_logSumExp_hasDerivAt`, `coerc_logSumExp_hasDerivAt_mean`: for
  `F(x) = log Σ_i exp(φ_i(x))`, `F' = ⟨φ'⟩` and `F'' = ⟨φ''⟩ + Var(φ')`, the averages being
  taken with the weights `exp(φ_i)`.
* `coerc_condVar`: the conditional variance inequality. If the sites split as `I ⊔ O` and,
  given the spins of `O`, the Hamiltonian is linear in the spins of `I` with fields `f_j`, then
  an observable `C = Σ_{j ∈ I} σ_j g_j` (the `g_j` depending on the spins of `O` only) satisfies
  `⟨C⟩ = ⟨Σ_j g_j tanh f_j⟩` and `Var(C) ≥ ⟨Σ_j g_j² sech² f_j⟩`.

The proof of `coerc_condVar` differentiates the partition function of the tilted Hamiltonian
`H + s C` twice in `s`, in two ways: over all configurations (which gives the mean and the
variance of `C`) and after summing out the spins of `I` (which gives the averages of
`Σ_j g_j tanh(f_j + s g_j)` and of its derivative, plus a variance, which is nonnegative).
-/

open Filter Topology

namespace Ising3D

/-- The derivative of `tanh` is `sech²`. -/
theorem coerc_hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : Real.sinh / Real.cosh = Real.tanh :=
    funext fun y ↦ (Real.tanh_eq_sinh_div_cosh y).symm
  rw [e] at h
  convert h using 1
  rw [← sq, ← sq, Real.cosh_sq]
  ring

/-- The derivative of `s ↦ log(2 cosh(a + s b))` is `b tanh(a + s b)`. -/
theorem coerc_hasDerivAt_log_two_cosh (a b s : ℝ) :
    HasDerivAt (fun y ↦ Real.log (2 * Real.cosh (a + y * b))) (b * Real.tanh (a + s * b)) s := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a + y * b) b s := (hasDerivAt_mul_const b).const_add a
  have hc : 0 < Real.cosh (a + s * b) := Real.cosh_pos _
  have h2 : HasDerivAt (fun y : ℝ ↦ 2 * Real.cosh (a + y * b))
      (2 * (Real.sinh (a + s * b) * b)) s :=
    h1.cosh.const_mul 2
  have h3 := h2.log (mul_pos two_pos hc).ne'
  convert h3 using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- The derivative of `s ↦ b tanh(a + s b)` is `b² sech²(a + s b)`. -/
theorem coerc_hasDerivAt_mul_tanh (a b s : ℝ) :
    HasDerivAt (fun y ↦ b * Real.tanh (a + y * b)) (b ^ 2 / Real.cosh (a + s * b) ^ 2) s := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a + y * b) b s := (hasDerivAt_mul_const b).const_add a
  have h := (coerc_hasDerivAt_tanh (a + s * b)).comp s h1
  have h0 : HasDerivAt (fun y : ℝ ↦ Real.tanh (a + y * b))
      (1 / Real.cosh (a + s * b) ^ 2 * b) s := h
  have h2 := h0.const_mul b
  convert h2 using 1
  ring

/-- The derivative of `log Σ_i exp(φ_i)` is the average of the `φ_i'` with weights
`exp(φ_i)`. -/
theorem coerc_logSumExp_hasDerivAt {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (φ φ' : ι → ℝ → ℝ) (x : ℝ) (h1 : ∀ i ∈ s, HasDerivAt (φ i) (φ' i x) x) :
    HasDerivAt (fun y ↦ Real.log (∑ i ∈ s, Real.exp (φ i y)))
      ((∑ i ∈ s, φ' i x * Real.exp (φ i x)) / ∑ i ∈ s, Real.exp (φ i x)) x := by
  have hZ : HasDerivAt (fun y ↦ ∑ i ∈ s, Real.exp (φ i y))
      (∑ i ∈ s, φ' i x * Real.exp (φ i x)) x := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    simpa [mul_comm] using (h1 i hi).exp
  exact hZ.log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs).ne'

/-- The derivative of the average `⟨φ'⟩` (weights `exp(φ_i)`) is `⟨φ'' + φ'²⟩ - ⟨φ'⟩²`. -/
theorem coerc_logSumExp_hasDerivAt_mean {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (φ φ' φ'' : ι → ℝ → ℝ) (x : ℝ) (h1 : ∀ i ∈ s, HasDerivAt (φ i) (φ' i x) x)
    (h2 : ∀ i ∈ s, HasDerivAt (φ' i) (φ'' i x) x) :
    HasDerivAt (fun y ↦ (∑ i ∈ s, φ' i y * Real.exp (φ i y)) / ∑ i ∈ s, Real.exp (φ i y))
      ((∑ i ∈ s, (φ'' i x + φ' i x ^ 2) * Real.exp (φ i x)) / (∑ i ∈ s, Real.exp (φ i x)) -
        ((∑ i ∈ s, φ' i x * Real.exp (φ i x)) / ∑ i ∈ s, Real.exp (φ i x)) ^ 2) x := by
  have hpos : 0 < ∑ i ∈ s, Real.exp (φ i x) := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hs
  have hZ : HasDerivAt (fun y ↦ ∑ i ∈ s, Real.exp (φ i y))
      (∑ i ∈ s, φ' i x * Real.exp (φ i x)) x := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    simpa [mul_comm] using (h1 i hi).exp
  have hN : HasDerivAt (fun y ↦ ∑ i ∈ s, φ' i y * Real.exp (φ i y))
      (∑ i ∈ s, (φ'' i x + φ' i x ^ 2) * Real.exp (φ i x)) x := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    convert (h2 i hi).mul (h1 i hi).exp using 1
    ring
  convert hN.div hZ hpos.ne' using 1
  field_simp

/-- The square of a weighted mean is at most the weighted mean of the squares. -/
theorem coerc_sq_mean_le {ι : Type*} (s : Finset ι) (a w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) :
    ((∑ i ∈ s, a i * w i) / ∑ i ∈ s, w i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 * w i) / ∑ i ∈ s, w i := by
  set W := ∑ i ∈ s, w i with hWdef
  set m := (∑ i ∈ s, a i * w i) / W with hmdef
  have h0 : 0 ≤ ∑ i ∈ s, (a i - m) ^ 2 * w i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (sq_nonneg _) (hw i hi)
  have hm : ∑ i ∈ s, a i * w i = m * W := by rw [hmdef, div_mul_cancel₀ _ hW.ne']
  have e : ∑ i ∈ s, (a i - m) ^ 2 * w i = ∑ i ∈ s, a i ^ 2 * w i - m ^ 2 * W := by
    calc _ = ∑ i ∈ s, (a i ^ 2 * w i - 2 * m * (a i * w i) + m ^ 2 * w i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, hm]
          ring
  rw [le_div_iff₀ hW]
  linarith

/-- Summing out the spins of `I`: if, for configurations `X ∪ T` (`X ⊆ I`, `T ⊆ O`), the
Hamiltonian is `R(T) + Σ_{j ∈ I} σ_j f_j(T)` and `C = Σ_{j ∈ I} σ_j g_j(T)`, then the tilted
weights `exp(H + s C)` sum over `X` to `exp(R(T)) ∏_j 2 cosh(f_j(T) + s g_j(T))`. -/
theorem coerc_marginal {I O : Finset Site} (hIO : Disjoint I O) (H C R : Finset Site → ℝ)
    (f g : Site → Finset Site → ℝ)
    (hH : ∀ X ∈ I.powerset, ∀ T ∈ O.powerset, H (X ∪ T) = R T + ∑ j ∈ I, spin X j * f j T)
    (hC : ∀ X ∈ I.powerset, ∀ T ∈ O.powerset, C (X ∪ T) = ∑ j ∈ I, spin X j * g j T)
    (G γ : Finset Site → ℝ) (hG : ∀ X ∈ I.powerset, ∀ T ∈ O.powerset, G (X ∪ T) = γ T)
    (s : ℝ) :
    ∑ S ∈ (I ∪ O).powerset, G S * Real.exp (H S + s * C S) =
      ∑ T ∈ O.powerset, γ T *
        Real.exp (R T + ∑ j ∈ I, Real.log (2 * Real.cosh (f j T + s * g j T))) := by
  rw [zeroField_sum_powerset_union hIO, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have e : ∀ X ∈ I.powerset, G (X ∪ T) * Real.exp (H (X ∪ T) + s * C (X ∪ T)) =
      γ T * Real.exp (R T) * Real.exp (∑ j ∈ I, spin X j * (f j T + s * g j T)) := by
    intro X hX
    rw [hG X hX T hT, hH X hX T hT, hC X hX T hT, mul_assoc, ← Real.exp_add]
    congr 2
    rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, zeroField_dec_sum_exp, Real.exp_add,
    Real.exp_sum, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.exp_log (by positivity)]

/-- **Conditional variance inequality.** Let the sites split as `I ⊔ O`, and suppose that on
configurations `X ∪ T` (`X ⊆ I`, `T ⊆ O`) the Hamiltonian is `R(T) + Σ_{j ∈ I} σ_j f_j(T)` and
`C = Σ_{j ∈ I} σ_j g_j(T)`. Then, in the Gibbs state with weights `exp H`,
`⟨C⟩ = ⟨Σ_j g_j tanh f_j⟩` and `⟨Σ_j g_j² sech² f_j⟩ ≤ ⟨C²⟩ - ⟨C⟩²`. -/
theorem coerc_condVar {I O : Finset Site} (hIO : Disjoint I O) (H C R : Finset Site → ℝ)
    (f g : Site → Finset Site → ℝ)
    (hH : ∀ X ∈ I.powerset, ∀ T ∈ O.powerset, H (X ∪ T) = R T + ∑ j ∈ I, spin X j * f j T)
    (hC : ∀ X ∈ I.powerset, ∀ T ∈ O.powerset, C (X ∪ T) = ∑ j ∈ I, spin X j * g j T)
    (P Q : Finset Site → ℝ)
    (hP : ∀ X ∈ I.powerset, ∀ T ∈ O.powerset,
      P (X ∪ T) = ∑ j ∈ I, g j T * Real.tanh (f j T))
    (hQ : ∀ X ∈ I.powerset, ∀ T ∈ O.powerset,
      Q (X ∪ T) = ∑ j ∈ I, g j T ^ 2 / Real.cosh (f j T) ^ 2) :
    (∑ S ∈ (I ∪ O).powerset, C S * Real.exp (H S)) / (∑ S ∈ (I ∪ O).powerset, Real.exp (H S)) =
        (∑ S ∈ (I ∪ O).powerset, P S * Real.exp (H S)) /
          (∑ S ∈ (I ∪ O).powerset, Real.exp (H S)) ∧
      (∑ S ∈ (I ∪ O).powerset, Q S * Real.exp (H S)) /
          (∑ S ∈ (I ∪ O).powerset, Real.exp (H S)) ≤
        (∑ S ∈ (I ∪ O).powerset, C S ^ 2 * Real.exp (H S)) /
            (∑ S ∈ (I ∪ O).powerset, Real.exp (H S)) -
          ((∑ S ∈ (I ∪ O).powerset, C S * Real.exp (H S)) /
            (∑ S ∈ (I ∪ O).powerset, Real.exp (H S))) ^ 2 := by
  have hne : (I ∪ O).powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have hOne : O.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  -- the tilted family over all configurations
  set φ : Finset Site → ℝ → ℝ := fun S s ↦ H S + s * C S with hφdef
  have hφ : ∀ S (s : ℝ), HasDerivAt (φ S) (C S) s := fun S s ↦
    (hasDerivAt_mul_const (C S)).const_add (H S)
  have d1 := fun s ↦ coerc_logSumExp_hasDerivAt (I ∪ O).powerset hne φ (fun S _ ↦ C S) s
    (fun S _ ↦ hφ S s)
  have d2 := fun s ↦ coerc_logSumExp_hasDerivAt_mean (I ∪ O).powerset hne φ (fun S _ ↦ C S)
    (fun _ _ ↦ 0) s (fun S _ ↦ hφ S s) (fun S _ ↦ hasDerivAt_const s (C S))
  -- the same family after summing out the spins of `I`
  set ψ : Finset Site → ℝ → ℝ := fun T s ↦
    R T + ∑ j ∈ I, Real.log (2 * Real.cosh (f j T + s * g j T)) with hψdef
  set ψ' : Finset Site → ℝ → ℝ := fun T s ↦
    ∑ j ∈ I, g j T * Real.tanh (f j T + s * g j T) with hψ'def
  set ψ'' : Finset Site → ℝ → ℝ := fun T s ↦
    ∑ j ∈ I, g j T ^ 2 / Real.cosh (f j T + s * g j T) ^ 2 with hψ''def
  have hψ : ∀ T (s : ℝ), HasDerivAt (ψ T) (ψ' T s) s := fun T s ↦
    (HasDerivAt.fun_sum fun j _ ↦ coerc_hasDerivAt_log_two_cosh (f j T) (g j T) s).const_add
      (R T)
  have hψ' : ∀ T (s : ℝ), HasDerivAt (ψ' T) (ψ'' T s) s := fun T s ↦
    HasDerivAt.fun_sum fun j _ ↦ coerc_hasDerivAt_mul_tanh (f j T) (g j T) s
  have e1 := fun s ↦ coerc_logSumExp_hasDerivAt O.powerset hOne ψ ψ' s (fun T _ ↦ hψ T s)
  have e2 := fun s ↦ coerc_logSumExp_hasDerivAt_mean O.powerset hOne ψ ψ' ψ'' s
    (fun T _ ↦ hψ T s) (fun T _ ↦ hψ' T s)
  have marg : ∀ G γ : Finset Site → ℝ,
      (∀ X ∈ I.powerset, ∀ T ∈ O.powerset, G (X ∪ T) = γ T) → ∀ s : ℝ,
      ∑ S ∈ (I ∪ O).powerset, G S * Real.exp (φ S s) =
        ∑ T ∈ O.powerset, γ T * Real.exp (ψ T s) :=
    fun G γ hG s ↦ coerc_marginal hIO H C R f g hH hC G γ hG s
  have hZ : ∀ s : ℝ, ∑ S ∈ (I ∪ O).powerset, Real.exp (φ S s) =
      ∑ T ∈ O.powerset, Real.exp (ψ T s) := by
    intro s
    simpa using marg (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl) s
  -- uniqueness of derivatives
  have hfun : (fun y ↦ Real.log (∑ S ∈ (I ∪ O).powerset, Real.exp (φ S y))) =
      fun y ↦ Real.log (∑ T ∈ O.powerset, Real.exp (ψ T y)) := funext fun y ↦ by rw [hZ y]
  have hM : ∀ s : ℝ, (∑ S ∈ (I ∪ O).powerset, C S * Real.exp (φ S s)) /
        ∑ S ∈ (I ∪ O).powerset, Real.exp (φ S s) =
      (∑ T ∈ O.powerset, ψ' T s * Real.exp (ψ T s)) / ∑ T ∈ O.powerset, Real.exp (ψ T s) := by
    intro s
    have h := d1 s
    rw [hfun] at h
    exact h.unique (e1 s)
  have hV := d2 0
  rw [funext hM] at hV
  have hV' := hV.unique (e2 0)
  have hvar := coerc_sq_mean_le O.powerset (fun T ↦ ψ' T 0) (fun T ↦ Real.exp (ψ T 0))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hOne)
  have h0 : ∀ S, φ S 0 = H S := fun S ↦ by simp [hφdef]
  have hP' := marg P (fun T ↦ ψ' T 0) (fun X hX T hT ↦ by
    simp only [hψ'def, zero_mul, add_zero]
    exact hP X hX T hT) 0
  have hQ' := marg Q (fun T ↦ ψ'' T 0) (fun X hX T hT ↦ by
    simp only [hψ''def, zero_mul, add_zero]
    exact hQ X hX T hT) 0
  have hM0 := hM 0
  have hZ0 := hZ 0
  simp only [h0] at hP' hQ' hM0 hZ0 hV'
  refine ⟨?_, ?_⟩
  · rw [hM0, hP', hZ0]
  · rw [hQ', hZ0]
    have hsplit : ∑ T ∈ O.powerset, (ψ'' T 0 + ψ' T 0 ^ 2) * Real.exp (ψ T 0) =
        ∑ T ∈ O.powerset, ψ'' T 0 * Real.exp (ψ T 0) +
          ∑ T ∈ O.powerset, ψ' T 0 ^ 2 * Real.exp (ψ T 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun T _ ↦ by ring
    have hC2 : ∑ S ∈ (I ∪ O).powerset, (0 + C S ^ 2) * Real.exp (H S) =
        ∑ S ∈ (I ∪ O).powerset, C S ^ 2 * Real.exp (H S) :=
      Finset.sum_congr rfl fun S _ ↦ by rw [zero_add]
    rw [hC2, hZ0] at hV'
    rw [hV', hsplit, add_div]
    linarith
