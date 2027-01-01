import Ising.Shared.DifferentialEquations.Frobenius.Theta
import Ising.Shared.DifferentialEquations.Frobenius.Taylor
import Ising.Shared.DifferentialEquations.Frobenius.CoeffSeq

/-!
# Frobenius series with analytic coefficients (stage G2 of the local Frobenius theory)

* `frob_series_of_coeff_seq` (locked, F.5–F.6): a geometrically bounded solution of the
  Frobenius recursion is the Taylor sequence of an analytic `H` with
  `L (s^λ H) = s^λ h` on some `(0, r)`.
* `frob_exists_series` (proved from the two locked halves): the inhomogeneous Frobenius theorem
  `L (s^λ H) = s^λ h` for an exponent `λ` with no resonance above it.
* `frob_exists_theta_primitive` (proved): the first-order case `θ (s^λ H) = s^λ h`.
-/

open Polynomial Filter Topology

namespace Ising3D

/-- **F.5 (Taylor coefficients of the conjugated operator).** For `Hf` analytic at `0`, the
function `Σ_{j ≤ n} m_j Σ_{l ≤ j} C(j, l) λ^{j-l} θ^l Hf` (that is, `s^{-λ} L (s^λ Hf)`) has
`N`-th Taylor coefficient `Σ_{k ≤ N} P_k(λ + (N - k)) · tc Hf (N - k)`. -/
theorem frob_series_frobTc_conj (m : ℕ → ℝ → ℝ) (n : ℕ) (hm : ∀ j ≤ n, AnalyticAt ℝ (m j) 0)
    (lam : ℝ) {Hf : ℝ → ℝ} (hHf : AnalyticAt ℝ Hf 0) (N : ℕ) :
    frobTc (fun s ↦ ∑ j ∈ Finset.range (n + 1), m j s * ∑ l ∈ Finset.range (j + 1),
        (j.choose l : ℝ) * lam ^ (j - l) * (frobTheta^[l] Hf) s) N =
      ∑ k ∈ Finset.range (N + 1), frobSeqPoly (fun j k ↦ frobTc (m j) k) n k
        (lam + ((N - k : ℕ) : ℝ)) * frobTc Hf (N - k) := by
  have hT : ∀ j l : ℕ, AnalyticAt ℝ
      (fun s ↦ (j.choose l : ℝ) * lam ^ (j - l) * (frobTheta^[l] Hf) s) 0 :=
    fun _ l ↦ analyticAt_const.mul (frobTheta_iterate_analyticAt hHf l)
  have hU : ∀ j : ℕ, AnalyticAt ℝ (fun s ↦ ∑ l ∈ Finset.range (j + 1),
      (j.choose l : ℝ) * lam ^ (j - l) * (frobTheta^[l] Hf) s) 0 :=
    fun j ↦ Finset.analyticAt_fun_sum _ fun l _ ↦ hT j l
  have hUc : ∀ j i : ℕ, frobTc (fun s ↦ ∑ l ∈ Finset.range (j + 1),
      (j.choose l : ℝ) * lam ^ (j - l) * (frobTheta^[l] Hf) s) i =
        (lam + i) ^ j * frobTc Hf i := by
    intro j i
    rw [frobTc_sum _ fun l _ ↦ hT j l]
    simp_rw [frobTc_const_mul, frobTc_theta_iterate hHf]
    rw [add_comm lam (i : ℝ), add_pow, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hMU : ∀ j ∈ Finset.range (n + 1), AnalyticAt ℝ (fun s ↦ m j s *
      ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * lam ^ (j - l) * (frobTheta^[l] Hf) s) 0 :=
    fun j hj ↦ (hm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul (hU j)
  rw [frobTc_sum _ hMU]
  rw [Finset.sum_congr rfl fun j hj ↦
    frobTc_mul (hm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (hU j) N]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [frobSeqPoly, Finset.sum_mul, hUc, Nat.cast_sub hk']
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **G2, function level (F.5–F.6).** Let `m_j` (`j ≤ n`) and `h` be analytic at `0` and let
`H` be a geometrically bounded sequence solving the Frobenius recursion
`Σ_{k ≤ N} P_k(λ + (N - k)) H (N - k) = tc h N` with `P_k(x) = Σ_{j ≤ n} tc (m_j) k · x^j`.
Then `H` is the Taylor sequence of a function `Hf` analytic at `0` (in particular
`Hf 0 = H 0`) such that `Σ_{j ≤ n} m_j θ^j (x^λ Hf) = s^λ h` on some interval `(0, r)`. -/
theorem frob_series_of_coeff_seq (m : ℕ → ℝ → ℝ) (n : ℕ) (hm : ∀ j ≤ n, AnalyticAt ℝ (m j) 0)
    (lam : ℝ) (h : ℝ → ℝ) (hh : AnalyticAt ℝ h 0) (H : ℕ → ℝ)
    (hH : ∃ C Q : ℝ, 0 < Q ∧ ∀ N, |H N| ≤ C * Q ^ N)
    (hrec : ∀ N, ∑ k ∈ Finset.range (N + 1),
      frobSeqPoly (fun j k ↦ frobTc (m j) k) n k (lam + ((N - k : ℕ) : ℝ)) * H (N - k) =
        frobTc h N) :
    ∃ Hf : ℝ → ℝ, AnalyticAt ℝ Hf 0 ∧ Hf 0 = H 0 ∧ ∃ r > 0, ∀ s ∈ Set.Ioo 0 r,
      frobThetaOp m n (fun x ↦ x ^ lam * Hf x) s = s ^ lam * h s := by
  obtain ⟨C, Q, hQ, hHb⟩ := hH
  obtain ⟨Hf, hHf, hHfc⟩ := frob_exists_analyticAt_of_geometric H C Q hQ hHb
  set G : ℝ → ℝ := fun s ↦ ∑ j ∈ Finset.range (n + 1), m j s * ∑ l ∈ Finset.range (j + 1),
    (j.choose l : ℝ) * lam ^ (j - l) * (frobTheta^[l] Hf) s with hG
  have hGa : AnalyticAt ℝ G 0 :=
    Finset.analyticAt_fun_sum _ fun j hj ↦
      (hm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul <|
        Finset.analyticAt_fun_sum _ fun l _ ↦
          analyticAt_const.mul (frobTheta_iterate_analyticAt hHf l)
  have hGh : G =ᶠ[𝓝 0] h := by
    refine frob_eventuallyEq_of_frobTc_eq hGa hh fun N ↦ ?_
    rw [hG, frob_series_frobTc_conj m n hm lam hHf N, ← hrec N]
    simp only [hHfc]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hGh.and hHf.eventually_analyticAt)
  refine ⟨Hf, hHf, by rw [← frobTc_zero Hf, hHfc], r, hr, fun s hs ↦ ?_⟩
  have hsr : dist s 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2
  obtain ⟨hGs, hHs⟩ := hball hsr
  rw [← hGs, hG, frobThetaOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [frobTheta_iterate_rpow_mul hs.1 hHs lam j]
  ring

/-- **G2 (inhomogeneous Frobenius theorem).** Let `L = Σ_{j ≤ n} m_j θ^j` have coefficients
analytic at `0` with `m_n(0) ≠ 0` and indicial polynomial `P₀`, let `h` be analytic at `0`, and
let `λ`, `c` satisfy `P₀(λ + N) ≠ 0` for all `N ≥ 1` and `P₀(λ) c = h(0)`.  Then there is `H`
analytic at `0` with `H(0) = c` and `L (s^λ H) = s^λ h` on some interval `(0, r)`. -/
theorem frob_exists_series (m : ℕ → ℝ → ℝ) (n : ℕ) (hm : ∀ j ≤ n, AnalyticAt ℝ (m j) 0)
    (hlead : m n 0 ≠ 0) (lam : ℝ) (h : ℝ → ℝ) (hh : AnalyticAt ℝ h 0) (c : ℝ)
    (hres : ∀ N : ℕ, 1 ≤ N → (frobIndicial m n).eval (lam + N) ≠ 0)
    (h0 : (frobIndicial m n).eval lam * c = h 0) :
    ∃ H : ℝ → ℝ, AnalyticAt ℝ H 0 ∧ H 0 = c ∧ ∃ r > 0, ∀ s ∈ Set.Ioo 0 r,
      frobThetaOp m n (fun x ↦ x ^ lam * H x) s = s ^ lam * h s := by
  have hP : ∀ x : ℝ, frobSeqPoly (fun j k ↦ frobTc (m j) k) n 0 x = (frobIndicial m n).eval x :=
    fun x ↦ (frobIndicial_eval_eq_sum_frobTc m n x).symm
  obtain ⟨H, hH0, hHb, hrec⟩ := frob_exists_coeff_seq (fun j k ↦ frobTc (m j) k) n (frobTc h)
    lam c (fun j hj ↦ frob_exists_geometric_bound_frobTc (hm j hj))
    (frob_exists_geometric_bound_frobTc hh) (by simpa [frobTc_zero] using hlead)
    (fun N hN ↦ by rw [hP]; exact hres N hN) (by rw [hP, frobTc_zero]; exact h0)
  obtain ⟨Hf, hHf, hHf0, r, hr, hsol⟩ := frob_series_of_coeff_seq m n hm lam h hh H hHb hrec
  exact ⟨Hf, hHf, hHf0.trans hH0, r, hr, hsol⟩

/-- **G2, first order (`θ`-primitives of one term).** If `λ + N ≠ 0` for all `N ≥ 1` and
`λ c = h(0)`, there is `H` analytic at `0` with `H(0) = c` and `θ (s^λ H) = s^λ h` on some
interval `(0, r)`. -/
theorem frob_exists_theta_primitive (lam : ℝ) (h : ℝ → ℝ) (hh : AnalyticAt ℝ h 0) (c : ℝ)
    (hres : ∀ N : ℕ, 1 ≤ N → lam + N ≠ 0) (h0 : lam * c = h 0) :
    ∃ H : ℝ → ℝ, AnalyticAt ℝ H 0 ∧ H 0 = c ∧ ∃ r > 0, ∀ s ∈ Set.Ioo 0 r,
      frobTheta (fun x ↦ x ^ lam * H x) s = s ^ lam * h s := by
  set m : ℕ → ℝ → ℝ := fun j _ ↦ if j = 1 then 1 else 0 with hm
  have hev : ∀ x : ℝ, (frobIndicial m 1).eval x = x :=
    fun x ↦ frobIndicial_eval_one m (by simp [hm]) (by simp [hm]) x
  obtain ⟨H, hH, hH0, r, hr, hsol⟩ := frob_exists_series m 1 (fun j _ ↦ analyticAt_const)
    (by simp [hm]) lam h hh c (fun N hN ↦ by rw [hev]; exact hres N hN) (by rw [hev]; exact h0)
  refine ⟨H, hH, hH0, r, hr, fun s hs ↦ ?_⟩
  have := hsol s hs
  simpa [frobThetaOp, Finset.sum_range_succ, hm] using this

end Ising3D
