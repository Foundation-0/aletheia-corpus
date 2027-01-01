import Ising.PaperII.Moments.Thermodynamics.Integral
import Ising.PaperII.Moments.Recovery.Recovery

/-!
# Stage ExAG: the zero-field theorems with the arithmetic kernel

The final statements of stage ExAG that involve the arithmetic kernel
`A_iso(y, ξ) = Σ_{n ≥ 1} ξ^n Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})` (`exAF_Aiso`) or the
regularized kernel `𝒦(K, u)` (`exAG_kernel`) of `cubic_ising_onsager.tex`, stated WITHOUT any
hypothesis: Theorem ons:integral-theorem (J39), Theorem ons:global-theorem (J41), the bulk
pressure (J42), and the residue forms of (ons:moment) (J43), (ons:kernel-resolvent) (J50),
(ons:mag-kernel-identity) (J51).

Each of them is proved in `ExAGIntegral.lean` from the single hypothesis
`hrec : exAG_Recovery`, i.e.
`∀ n k, 1 ≤ n → exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ) = (exAE_B n).coeff k`,
which is the recovery identity (ons:recovery) of Theorem ons:height, clause (d). It is proved
in stage ExAF (`exAF_bal_val`, from the height bound `exAF_height`); `exAG_recovery` below
records it, and every other declaration of this file is the corresponding
`*_of_recovery` statement applied to it.
-/

open Filter Topology MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-- **The recovery identity (ons:recovery), tex 582-585.** For `n ≥ 1` and every `k`, the
balanced residue modulo `2^{9n}` of the canonical representative of
`b_{n,k} = [y^k] B_n mod 2^{9n}` is the integer `[y^k] B_n`. This is `exAF_bal_val` of stage
ExAF: the height bound `|[y^k] B_n| < 2^{8n} ≤ 2^{9n-1}` of Theorem ons:height and uniqueness
of the balanced representative. -/
theorem exAG_recovery : exAG_Recovery :=
  fun n k hn ↦ exAF_bal_val n hn k

/-- The arithmetic kernel (ons:arithmetic-kernel) is the series `Σ_{n ≥ 1} ξ^n B_n(y)`:
`exAF_Aiso = exAG_AisoB`. -/
theorem exAG_Aiso_eq : exAF_Aiso = exAG_AisoB :=
  exAG_Aiso_of_recovery exAG_recovery

/-- The regularized kernel (ons:regularized-kernel) is its `B_n` form:
`exAG_kernel = exAG_kernelB`. -/
theorem exAG_kernel_eq : exAG_kernel = exAG_kernelB :=
  exAG_kernel_of_recovery exAG_recovery

/-- **(ons:moment), tex 641-643 (inventory entry J43, residue form).** For `K ≥ 0` and `n ≥ 1`:
`M_n(K) = ∫ λ^n dν_K(λ) = 2 d(K)^n Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})`, `y = e^{-4K}`. -/
theorem exAG_moment (K : ℝ) (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    ∫ t, t ^ n ∂(exAG_nu K) = exAE_M n K ∧
    exAE_M n K = 2 * exAE_d K ^ n * ∑ k ∈ Finset.range (2 * n + 1),
      exAE_y K ^ k * (exAA_bal (2 ^ (9 * n)) ((exAF_b n k).val : ℤ) : ℝ) :=
  exAG_moment_of_recovery exAG_recovery K hK n hn

/-- **(ons:kernel-resolvent), tex 676-679 (inventory entry J50).** For `K ≥ 0` and
`0 ≤ x < 1`: the series (ons:arithmetic-kernel) converges at `ξ = d(K) x`,
`A_iso(y, d x) = ½ Σ_{n ≥ 1} M_n(K) x^n = ½ ∫ λx/(1 - λx) dν_K(λ)`, and the integrand is
`ν_K`-integrable. -/
theorem exAG_resolvent (K : ℝ) (hK : 0 ≤ K) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ (exAE_d K * x) ^ (n + 1) *
        ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
          (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ))
      (exAF_Aiso (exAE_y K) (exAE_d K * x)) ∧
    HasSum (fun n : ℕ ↦ 1 / 2 * (exAE_M (n + 1) K * x ^ (n + 1)))
      (exAF_Aiso (exAE_y K) (exAE_d K * x)) ∧
    Integrable (fun t : ℝ ↦ t * x / (1 - t * x)) (exAG_nu K) ∧
    exAF_Aiso (exAE_y K) (exAE_d K * x) =
      1 / 2 * ∫ t, t * x / (1 - t * x) ∂(exAG_nu K) :=
  exAG_resolvent_of_recovery exAG_recovery K hK x hx0 hx1

/-- **(ons:mag-kernel-identity) and the endpoints of the kernel, tex 681-685 (inventory entry
J51).** For `K ≥ 0`:
(1) for `0 < u < 1`, `λ ↦ λ/(1 - λ(1 - u²))` is `ν_K`-integrable and
`𝒦(K, u) = u ∫ λ/(1 - λ(1 - u²)) dν_K(λ) = (m(K, artanh u) - u)/(1 - u²)`;
(2) `𝒦(K, ·)` is continuous on `(0,1)`;
(3) `𝒦(K, u) → M_1(K)` as `u ↑ 1`;
(4) `𝒦(K, u) → m_+(K)` as `u ↓ 0`. -/
theorem exAG_kernel_identity (K : ℝ) (hK : 0 ≤ K) :
    (∀ u : ℝ, 0 < u → u < 1 →
      Integrable (fun t : ℝ ↦ t / (1 - t * (1 - u ^ 2))) (exAG_nu K) ∧
      exAG_kernel K u = u * ∫ t, t / (1 - t * (1 - u ^ 2)) ∂(exAG_nu K) ∧
      exAG_kernel K u = (exAG_mag K (Real.artanh u) - u) / (1 - u ^ 2)) ∧
    ContinuousOn (exAG_kernel K) (Set.Ioo 0 1) ∧
    Tendsto (exAG_kernel K) (𝓝[<] 1) (𝓝 (exAE_M 1 K)) ∧
    Tendsto (exAG_kernel K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) :=
  exAG_kernel_identity_of_recovery exAG_recovery K hK

/-- **Theorem ons:integral-theorem (generalized Onsager-type integral representation), tex
592-614, inventory entry J39.** For every `K ≥ 0`, with `y = e^{-4K}`, `d(K) = (1 - y)/4`,
`ψ₃(K) = isoPressure K`, the arithmetic kernel `A_iso = exAF_Aiso` and the regularized kernel
`𝒦(K, u) = (2u/(1 - u²)) A_iso(y, d(K)(1 - u²)) = exAG_kernel K u`:
(1) `x ↦ A_iso(e^{-4K}, (1 - e^{-4K}) x/4)/x` is integrable on `(0,1)`;
(2) (ons:integral) `ψ₃(K) = 3K + log 2 - ∫_0^1 A_iso(e^{-4K}, (1 - e^{-4K}) x/4) dx/x`;
(3) the integral is also the improper integral `lim_{b ↑ 1} ∫_0^b`;
(4) `𝒦(K, ·)` is integrable on `(0,1)`;
(5) (ons:regularized) `ψ₃(K) = 3K + log 2 - ∫_0^1 𝒦(K, u) du`;
(6) (ons:kernel-bound) `0 ≤ 𝒦(K, u) ≤ 1/(1 + u) ≤ 1` for `0 < u < 1`;
(7) the kernel extends continuously to the two endpoints: there is a function continuous on
`[0,1]` equal to `𝒦(K, ·)` on `(0,1)`, with the value `m_+(K)` at `0` (ons:magnetization,
`𝒦(K, 0) = m_+(K)`, the spontaneous magnetization) and `M_1(K)` at `1`;
(8) `𝒦(K, u) → m_+(K)` as `u ↓ 0`. -/
theorem exAG_integral_theorem (K : ℝ) (hK : 0 ≤ K) :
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
    Tendsto (exAG_kernel K) (𝓝[>] 0) (𝓝 (spontaneousMagnetization K)) :=
  exAG_integral_theorem_of_recovery exAG_recovery K hK

/-- **Theorem ons:global-theorem (uniform arithmetic reconstruction on the physical temperature
domain), tex 619-635, inventory entry J41.**
(1) (ons:series) for every `K ≥ 0`,
`ψ₃(K) = 3K + log 2 - Σ_{n ≥ 1} (d(K)^n/n) Σ_{k=0}^{2n} y^k bal_{2^{9n}}(b_{n,k})`, as a
convergent series (`HasSum`);
(2) the generalized Onsager-type integral equals this series;
(3) (ons:moment-bound) the moments `M_n(K) = 2 d(K)^n B_n(y)` satisfy
`0 ≤ M_n(K) ≤ min(1, √(π/n))` for `n ≥ 1`, `K ≥ 0`;
(4) (ons:tail) for every `N ≥ 1` and every `K ≥ 0`, `|ψ_{3,N}(K) - ψ₃(K)| ≤ √(π/N)`, where
`ψ_{3,N}` is (ons:series) truncated at `n = N` (so the supremum over `K ≥ 0` is at most
`√(π/N)`). -/
theorem exAG_global_theorem :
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
        isoPressure K| ≤ Real.sqrt (Real.pi / N)) :=
  exAG_global_theorem_of_recovery exAG_recovery

/-- **The integral and the series give the bulk pressure (tex 636, inventory entry J42).** For
every `K ≥ 0` (both phases and the critical point; no analytic continuation is involved): the
cube pressures `N^{-3} log Z_{C_N}(K, K, K)` of (bulk:physical-pressure) converge to
`3K + log 2 - ∫_0^1 𝒦(K, u) du`; this number equals the series (ons:series) and
`log 2 + 3 log cosh K + φ₃(tanh K)`. -/
theorem exAG_bulk_pressure (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun N : ℕ ↦ Real.log (cubAD_Zcube N (fun _ ↦ K)) / (N : ℝ) ^ 3) atTop
      (𝓝 (3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u)) ∧
    3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u =
      3 * K + Real.log 2 - ∑' n : ℕ, exAE_d K ^ (n + 1) / (n + 1) *
        ∑ k ∈ Finset.range (2 * (n + 1) + 1), exAE_y K ^ k *
          (exAA_bal (2 ^ (9 * (n + 1))) ((exAF_b (n + 1) k).val : ℤ) : ℝ) ∧
    3 * K + Real.log 2 - ∫ u in Set.Ioo 0 1, exAG_kernel K u =
      Real.log 2 + 3 * Real.log (Real.cosh K) + cubAD_phi3 (fun _ ↦ Real.tanh K) :=
  exAG_bulk_pressure_of_recovery exAG_recovery K hK

end Ising3D
