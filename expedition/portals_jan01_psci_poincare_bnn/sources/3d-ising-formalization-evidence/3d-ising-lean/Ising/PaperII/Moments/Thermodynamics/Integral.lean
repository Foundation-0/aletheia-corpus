import Ising.PaperII.Moments.Thermodynamics.Kernel
import Ising.PaperII.Moments.Heights.Height
import Ising.PaperII.Cubic.BoundaryRecursion.Main

/-!
# Stage ExAG: the two zero-field theorems, in `B_n` form and from the recovery identity

Theorems ons:integral-theorem (tex 592-614, inventory entry J39) and ons:global-theorem (tex
619-635, J41) of `cubic_ising_onsager.tex`, the identification with the bulk pressure (tex 636,
J42), and the residue forms of (ons:moment), (ons:kernel-resolvent), (ons:mag-kernel-identity)
(J43, J50, J51).

Two-phase delivery, as fixed by the stage plan:

* the `B_n` forms (`exAG_integral_theorem_B`, `exAG_global_theorem_B`, `exAG_bulk_pressure_B`)
  are proved without any hypothesis; they use the series `Σ_n ξ^n B_n(y)` (`exAG_AisoB`,
  `exAG_kernelB`) in place of the arithmetic kernel;
* the paper's statements, with the arithmetic kernel `exAF_Aiso` built from the balanced residues
  `bal_{2^{9n}}(b_{n,k})` and the regularized kernel `exAG_kernel`, are derived from the single
  hypothesis `hrec : exAG_Recovery` (the recovery identity (ons:recovery) of stage ExAF):
  `exAG_Aiso_of_recovery`, `exAG_kernel_of_recovery`, and the theorems named `*_of_recovery`.

The versions without hypothesis are in `ExAGRecovery.lean`.
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-! ### The `B_n` forms -/

/-- **Theorem ons:integral-theorem (tex 592-614, J39) in `B_n` form.** For every `K ≥ 0`, with
`y = e^{-4K}`, `d = d(K)`, `A(y, ξ) = Σ_{n ≥ 1} ξ^n B_n(y)` and
`𝒦(K, u) = (2u/(1 - u²)) A(y, d(1 - u²))`:
(1) `x ↦ A(y, d x)/x` is integrable on `(0,1)`;
(2) (ons:integral) `ψ₃(K) = 3K + log 2 - ∫_0^1 A(y, d x) dx/x`;
(3) the same value as an improper integral, `lim_{b ↑ 1} ∫_0^b`;
(4) `𝒦(K, ·)` is integrable on `(0,1)`;
(5) (ons:regularized) `ψ₃(K) = 3K + log 2 - ∫_0^1 𝒦(K, u) du`;
(6) (ons:kernel-bound) `0 ≤ 𝒦(K, u) ≤ 1/(1 + u) ≤ 1` for `0 < u < 1`;
(7) the kernel extends continuously to `[0,1]`, with the values `m_+(K)` at `0`
(ons:magnetization) and `M_1(K)` at `1`;
(8) `𝒦(K, u) → m_+(K)` as `u ↓ 0`. -/
theorem exAG_integral_theorem_B (K : ℝ) (hK : 0 ≤ K) :
    IntegrableOn (fun x ↦ exAG_AisoB (exAE_y K) (exAE_d K * x) / x) (Set.Ioo 0 1) ∧
    isoPressure K = 3 * K + Real.log 2 -
      ∫ x in Set.Ioo 0 1, exAG_AisoB (exAE_y K) (exAE_d K * x) / x ∧
    Tendsto (fun b ↦ ∫ x in (0 : ℝ)..b, exAG_AisoB (exAE_y K) (exAE_d K * x) / x)
      (𝓝[<] 1) (𝓝 (3 * K + Real.log 2 - isoPressure K)) ∧
    IntegrableOn (exAG_kernelB K) (Set.Ioo 0 1) ∧
    isoPressure K = 3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernelB K u ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ exAG_kernelB K u ∧ exAG_kernelB K u ≤ 1 / (1 + u) ∧ 1 / (1 + u) ≤ 1) ∧
    (∃ Kc : ℝ → ℝ, ContinuousOn Kc (Set.Icc 0 1) ∧
      Set.EqOn Kc (exAG_kernelB K) (Set.Ioo 0 1) ∧
      Kc 0 = spontaneousMagnetization K ∧ Kc 1 = exAE_M 1 K) ∧
    Tendsto (exAG_kernelB K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) := by
  obtain ⟨h1, h2, h3⟩ := exAG_integralB K hK
  obtain ⟨h4, h5⟩ := exAG_regularizedB K hK
  exact ⟨h1, by rw [h2]; ring, h3, h4, by rw [h5]; ring,
    fun u hu ↦ exAG_kernelB_bound K hK u hu.1 hu.2, exAG_kernelB_extension K hK,
    exAG_kernelB_tendsto_zero K hK⟩

/-- **Theorem ons:global-theorem (tex 619-635, J41) in `B_n` form.**
(1) (ons:series) for `K ≥ 0`: `ψ₃(K) = 3K + log 2 - Σ_{n ≥ 1} (d(K)^n/n) B_n(y)`, a convergent
series;
(2) the generalized Onsager-type integral equals this series;
(3) (ons:moment-bound) `0 ≤ M_n(K) ≤ min(1, √(π/n))` for `n ≥ 1`, `K ≥ 0`;
(4) (ons:tail) for `N ≥ 1` and every `K ≥ 0`: `|ψ_{3,N}(K) - ψ₃(K)| ≤ √(π/N)`, where `ψ_{3,N}`
is the series truncated at `n = N` (the bound is uniform in `K`). -/
theorem exAG_global_theorem_B :
    (∀ K : ℝ, 0 ≤ K → HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) *
        aeval (exAE_y K) (exAE_B (n + 1))) (3 * K + Real.log 2 - isoPressure K)) ∧
    (∀ K : ℝ, 0 ≤ K → ∫ x in Set.Ioo 0 1, exAG_AisoB (exAE_y K) (exAE_d K * x) / x =
        ∑' n : ℕ, exAE_d K ^ (n + 1) / (n + 1) * aeval (exAE_y K) (exAE_B (n + 1))) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ n : ℕ, 1 ≤ n →
      0 ≤ exAE_M n K ∧ exAE_M n K ≤ min 1 (Real.sqrt (Real.pi / n))) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ K : ℝ, 0 ≤ K →
      |(3 * K + Real.log 2 - ∑ n ∈ Finset.range N, exAE_d K ^ (n + 1) / (n + 1) *
          aeval (exAE_y K) (exAE_B (n + 1))) - isoPressure K| ≤ Real.sqrt (Real.pi / N)) := by
  refine ⟨fun K hK ↦ exAG_series_B K hK, fun K hK ↦ ?_, fun K hK n hn ↦
    exAG_moment_bound K hK n hn, fun N hN K hK ↦ ?_⟩
  · rw [(exAG_integralB K hK).2.1, (exAG_series_B K hK).tsum_eq]
  · obtain ⟨h0, h1⟩ := exAG_series_remainder K hK N hN
    rw [abs_of_nonneg h0]
    exact h1

/-- **The integral and the series give the bulk pressure (tex 636, J42), in `B_n` form.** For
every `K ≥ 0` (no restriction to a temperature range: both phases and the critical point): the
cube pressures `N^{-3} log Z_{C_N}(K, K, K)` of (bulk:physical-pressure) converge to
`3K + log 2 - ∫_0^1 𝒦(K, u) du`; this number is also `3K + log 2 - Σ_{n ≥ 1} (d^n/n) B_n(y)`
and `log 2 + 3 log cosh K + φ₃(tanh K)`. -/
theorem exAG_bulk_pressure_B (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N (fun _ ↦ K)) / (N : ℝ) ^ 3) atTop
      (𝓝 (3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernelB K u)) ∧
    3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernelB K u =
      3 * K + Real.log 2 - ∑' n : ℕ, exAE_d K ^ (n + 1) / (n + 1) *
        aeval (exAE_y K) (exAE_B (n + 1)) ∧
    3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernelB K u =
      Real.log 2 + 3 * Real.log (Real.cosh K) + cubAD_phi3 (fun _ ↦ Real.tanh K) := by
  obtain ⟨h1, h2, h3⟩ := cubAD_I25_physical_pressure (fun _ ↦ K) (fun _ ↦ hK)
  have hiso : isoPressure K = pressure (fun _ ↦ K) 0 := rfl
  have hint : 3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernelB K u = isoPressure K := by
    rw [(exAG_regularizedB K hK).2]
    ring
  have hsum : (∑ _i : Fin 3, Real.log (Real.cosh K)) = 3 * Real.log (Real.cosh K) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hsum] at h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [hint, hiso, h3, ← h2]
    exact h1
  · rw [hint, (exAG_series_B K hK).tsum_eq]
    ring
  · rw [hint, hiso, h3]

/-! ### From the `B_n` forms to the residue forms -/

/-- Under the recovery identity, the inner sum of (ons:recovery) is the polynomial `B_n`: for
`n ≥ 1` and real `y`, `Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k}) = B_n(y)` (the degree of `B_n` is
at most `2n` by Theorem ons:height). -/
theorem exAG_inner_of_recovery (hrec : exAG_Recovery) (n : ℕ) (hn : 1 ≤ n) (y : ℝ) :
    ∑ k ∈ Finset.range (2 * n + 1),
      y ^ k * (exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ) : ℝ) = aeval y (exAE_B n) := by
  have hdeg := (exAE_height_divisibility n hn).2
  rw [aeval_eq_sum_range' (show (exAE_B n).natDegree < 2 * n + 1 by omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hrec n k hn, Algebra.smul_def, eq_intCast, mul_comm]

/-- The inner sum of (ons:arithmetic-kernel) at index `n + 1`, under the recovery identity. -/
theorem exAG_inner_succ_of_recovery (hrec : exAG_Recovery) (n : ℕ) (y : ℝ) :
    ∑ k ∈ Finset.range (2 * (n + 1) + 1),
      y ^ k * (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ) =
      aeval y (exAE_B (n + 1)) :=
  exAG_inner_of_recovery hrec (n + 1) (by omega) y

/-- Under the recovery identity the arithmetic kernel (ons:arithmetic-kernel) is the series
`Σ_{n ≥ 1} ξ^n B_n(y)`: `exAF_Aiso = exAG_AisoB` (termwise, for all real `y`, `ξ`). -/
theorem exAG_Aiso_of_recovery (hrec : exAG_Recovery) : exAF_Aiso = exAG_AisoB := by
  funext y ξ
  unfold exAF_Aiso exAG_AisoB
  simp only [exAG_inner_succ_of_recovery hrec]

/-- Under the recovery identity the regularized kernel (ons:regularized-kernel) is its `B_n`
form: `exAG_kernel = exAG_kernelB`. -/
theorem exAG_kernel_of_recovery (hrec : exAG_Recovery) : exAG_kernel = exAG_kernelB := by
  funext K u
  unfold exAG_kernel exAG_kernelB
  rw [exAG_Aiso_of_recovery hrec]

/-- **(ons:moment), tex 641-643, from the recovery identity.** For `K ≥ 0` and `n ≥ 1`:
`M_n(K) = ∫ λ^n dν_K(λ) = 2 d(K)^n Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})`. -/
theorem exAG_moment_of_recovery (hrec : exAG_Recovery) (K : ℝ) (hK : 0 ≤ K) (n : ℕ)
    (hn : 1 ≤ n) :
    ∫ t, t ^ n ∂(exAG_nu K) = exAE_M n K ∧
    exAE_M n K = 2 * exAE_d K ^ n * ∑ k ∈ Finset.range (2 * n + 1),
      exAE_y K ^ k * (exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ) : ℝ) := by
  refine ⟨exAG_nu_moment K hK n, ?_⟩
  rw [exAG_inner_of_recovery hrec n hn, exAG_M_eq K n hn]

/-- **(ons:kernel-resolvent), tex 676-679, from the recovery identity.** For `K ≥ 0` and
`0 ≤ x < 1`: the series (ons:arithmetic-kernel) converges at `ξ = d(K) x`,
`A_iso(y, d x) = ½ Σ_{n ≥ 1} M_n(K) x^n = ½ ∫ λx/(1 - λx) dν_K(λ)`, and the integrand is
`ν_K`-integrable. -/
theorem exAG_resolvent_of_recovery (hrec : exAG_Recovery) (K : ℝ) (hK : 0 ≤ K) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (exAE_d K * x) ^ (n + 1) *
        ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
          (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
      (exAF_Aiso (exAE_y K) (exAE_d K * x)) ∧
    HasSum (fun n : ℕ ↦ 1 / 2 * (exAE_M (n + 1) K * x ^ (n + 1)))
      (exAF_Aiso (exAE_y K) (exAE_d K * x)) ∧
    Integrable (fun t : ℝ ↦ t * x / (1 - t * x)) (exAG_nu K) ∧
    exAF_Aiso (exAE_y K) (exAE_d K * x) =
      1 / 2 * ∫ t, t * x / (1 - t * x) ∂(exAG_nu K) := by
  simp only [exAG_inner_succ_of_recovery hrec, exAG_Aiso_of_recovery hrec]
  exact exAG_resolventB K hK x hx0 hx1

/-- **(ons:mag-kernel-identity) and the endpoints, tex 681-685, from the recovery identity.**
For `K ≥ 0`:
(1) for `0 < u < 1`, `λ ↦ λ/(1 - λ(1 - u²))` is `ν_K`-integrable and
`𝒦(K, u) = u ∫ λ/(1 - λ(1 - u²)) dν_K(λ) = (m(K, artanh u) - u)/(1 - u²)`;
(2) `𝒦(K, ·)` is continuous on `(0,1)`;
(3) `𝒦(K, u) → M_1(K)` as `u ↑ 1`;
(4) `𝒦(K, u) → m_+(K)` as `u ↓ 0`. -/
theorem exAG_kernel_identity_of_recovery (hrec : exAG_Recovery) (K : ℝ) (hK : 0 ≤ K) :
    (∀ u : ℝ, 0 < u → u < 1 →
      Integrable (fun t : ℝ ↦ t / (1 - t * (1 - u ^ 2))) (exAG_nu K) ∧
      exAG_kernel K u = u * ∫ t, t / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K) ∧
      exAG_kernel K u = (exAG_mag K (Real.artanh u) - u) / (1 - u ^ 2)) ∧
    ContinuousOn (exAG_kernel K) (Set.Ioo 0 1) ∧
    Tendsto (exAG_kernel K) (𝓝[<] 1) (𝓝 (exAE_M 1 K)) ∧
    Tendsto (exAG_kernel K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) := by
  rw [exAG_kernel_of_recovery hrec]
  exact ⟨fun u hu0 hu1 ↦ ⟨(exAG_kernelB_resolvent K hK u hu0 hu1).1,
    (exAG_kernelB_resolvent K hK u hu0 hu1).2, exAG_kernelB_mag K hK u hu0 hu1⟩,
    exAG_kernelB_continuousOn K hK, exAG_kernelB_tendsto_one K hK,
    exAG_kernelB_tendsto_zero K hK⟩

/-- **Theorem ons:integral-theorem (tex 592-614, J39) from the recovery identity.** The
statement of `exAG_integral_theorem_B` with the arithmetic kernel `exAF_Aiso` (balanced
residues) and the regularized kernel `exAG_kernel` of the paper. -/
theorem exAG_integral_theorem_of_recovery (hrec : exAG_Recovery) (K : ℝ) (hK : 0 ≤ K) :
    IntegrableOn (fun x ↦ exAF_Aiso (exAE_y K) (exAE_d K * x) / x) (Set.Ioo 0 1) ∧
    isoPressure K = 3 * K + Real.log 2 -
      ∫ x in Set.Ioo 0 1, exAF_Aiso (exAE_y K) (exAE_d K * x) / x ∧
    Tendsto (fun b ↦ ∫ x in (0 : ℝ)..b, exAF_Aiso (exAE_y K) (exAE_d K * x) / x)
      (𝓝[<] 1) (𝓝 (3 * K + Real.log 2 - isoPressure K)) ∧
    IntegrableOn (exAG_kernel K) (Set.Ioo 0 1) ∧
    isoPressure K = 3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u ∧
    (∀ u ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ exAG_kernel K u ∧ exAG_kernel K u ≤ 1 / (1 + u) ∧ 1 / (1 + u) ≤ 1) ∧
    (∃ Kc : ℝ → ℝ, ContinuousOn Kc (Set.Icc 0 1) ∧
      Set.EqOn Kc (exAG_kernel K) (Set.Ioo 0 1) ∧
      Kc 0 = spontaneousMagnetization K ∧ Kc 1 = exAE_M 1 K) ∧
    Tendsto (exAG_kernel K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) := by
  rw [exAG_Aiso_of_recovery hrec, exAG_kernel_of_recovery hrec]
  exact exAG_integral_theorem_B K hK

/-- **Theorem ons:global-theorem (tex 619-635, J41) from the recovery identity.** The statement
of `exAG_global_theorem_B` with the balanced residues `bal_{2^{9n}}(b_{n,k})` of the paper in
(ons:series), in the kernel and in the truncations `ψ_{3,N}`. -/
theorem exAG_global_theorem_of_recovery (hrec : exAG_Recovery) :
    (∀ K : ℝ, 0 ≤ K → HasSum (fun n : ℕ ↦ exAE_d K ^ (n + 1) / (n + 1) *
        ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
          (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
        (3 * K + Real.log 2 - isoPressure K)) ∧
    (∀ K : ℝ, 0 ≤ K → ∫ x in Set.Ioo 0 1, exAF_Aiso (exAE_y K) (exAE_d K * x) / x =
        ∑' n : ℕ, exAE_d K ^ (n + 1) / (n + 1) *
          ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
            (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ n : ℕ, 1 ≤ n →
      0 ≤ exAE_M n K ∧ exAE_M n K ≤ min 1 (Real.sqrt (Real.pi / n))) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ K : ℝ, 0 ≤ K →
      |(3 * K + Real.log 2 - ∑ n ∈ Finset.range N, exAE_d K ^ (n + 1) / (n + 1) *
          ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
            (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ)) -
        isoPressure K| ≤ Real.sqrt (Real.pi / N)) := by
  simp only [exAG_inner_succ_of_recovery hrec, exAG_Aiso_of_recovery hrec]
  exact exAG_global_theorem_B

/-- **The integral and the series give the bulk pressure (tex 636, J42), from the recovery
identity.** The statement of `exAG_bulk_pressure_B` with the regularized kernel `exAG_kernel`
and the balanced residues of the paper. -/
theorem exAG_bulk_pressure_of_recovery (hrec : exAG_Recovery) (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N (fun _ ↦ K)) / (N : ℝ) ^ 3) atTop
      (𝓝 (3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u)) ∧
    3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u =
      3 * K + Real.log 2 - ∑' n : ℕ, exAE_d K ^ (n + 1) / (n + 1) *
        ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
          (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ) ∧
    3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u =
      Real.log 2 + 3 * Real.log (Real.cosh K) + cubAD_phi3 (fun _ ↦ Real.tanh K) := by
  simp only [exAG_inner_succ_of_recovery hrec, exAG_kernel_of_recovery hrec]
  exact exAG_bulk_pressure_B K hK

end Ising3D
