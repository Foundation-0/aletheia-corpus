import Ising.Shared.DifferentialEquations.Chudnovsky.PadePackage
import Ising.Shared.DifferentialEquations.Chudnovsky.ZeroEstimate
import Ising.Shared.DifferentialEquations.Chudnovsky.Denominator

/-!
# Chudnovsky's theorem over `ℚ`: the system form

`chud_system`: for a differential system `T f' = B f` whose solution vector `f` consists of
G-series linearly independent over `ℚ[X]`, the matrices `H_m / m!` have common denominators of
geometric growth. Assembled from the Padé package (`chud_pade_package`), the zero estimate
(`chud_zero_estimate`), the denominator identity (`chud_denominator`) and the determinant bound
(`chudL1_det_le`), with the parameter choice `M = (s + n)(t + 1) + c + 1`, `N = 2 n M`.
-/

open Polynomial Matrix

namespace Ising3D

/-- The numerical inequality behind the size bound: with `K = N + M`, `N + 1 ≤ K` and `C ≥ 1`,
`2^N · ((N+1)² C^(2K)) · (K C^(2K)) ≤ (16 C⁴)^K`. -/
theorem chud_size_arith (C : ℝ) (hC1 : 1 ≤ C) (N M : ℕ) (hM : 1 ≤ M) :
    (2 : ℝ) ^ N * ((N + 1) ^ 2 * C ^ (2 * (N + M))) * ((N + M) * C ^ (2 * (N + M))) ≤
      (16 * C ^ 4) ^ (N + M) := by
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hC1
  have hlt : N + M < 2 ^ (N + M) := Nat.lt_two_pow_self
  have h1 : ((N : ℝ) + 1) ≤ 2 ^ (N + M) := by
    have : N + 1 ≤ 2 ^ (N + M) := by omega
    exact_mod_cast this
  have h2 : ((N : ℝ) + M) ≤ 2 ^ (N + M) := by
    have : N + M ≤ 2 ^ (N + M) := by omega
    exact_mod_cast this
  have h3 : (2 : ℝ) ^ N ≤ 2 ^ (N + M) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (2 : ℝ) ^ N * (((N : ℝ) + 1) ^ 2 * ((N : ℝ) + M)) ≤ 16 ^ (N + M) := by
    calc (2 : ℝ) ^ N * (((N : ℝ) + 1) ^ 2 * ((N : ℝ) + M))
        ≤ 2 ^ (N + M) * ((2 ^ (N + M)) ^ 2 * 2 ^ (N + M)) := by gcongr
      _ = 16 ^ (N + M) := by
          rw [show (16 : ℝ) = 2 * (2 ^ 2 * 2) by norm_num, mul_pow, mul_pow, ← pow_mul,
            ← pow_mul, mul_comm 2 (N + M)]
  calc (2 : ℝ) ^ N * ((N + 1) ^ 2 * C ^ (2 * (N + M))) * ((N + M) * C ^ (2 * (N + M)))
      = (2 : ℝ) ^ N * (((N : ℝ) + 1) ^ 2 * ((N : ℝ) + M)) * (C ^ 4) ^ (N + M) := by
        rw [← pow_mul, show 4 * (N + M) = 2 * (N + M) + 2 * (N + M) by ring, pow_add]
        ring
    _ ≤ 16 ^ (N + M) * (C ^ 4) ^ (N + M) :=
        mul_le_mul_of_nonneg_right h4 (pow_nonneg (pow_nonneg hC0 _) _)
    _ = (16 * C ^ 4) ^ (N + M) := by rw [mul_pow]

/-- **Chudnovsky's theorem over `ℚ`, system form.** Let `T ∈ ℤ[X]`, `T ≠ 0`,
`B ∈ M_n(ℚ[X])`, `n ≥ 1`, and let `f ∈ ℚ⟦X⟧^n` satisfy `T f' = B f`, the G-bounds with
constant `C`, and be linearly independent over `ℚ[X]`. Then there is `C'` such that for every
`s` some positive integer `q ≤ C'^(s+1)` makes `q H_m / m!` integral for all `m ≤ s`. -/
theorem chud_system {n : ℕ} (hn : 0 < n) (T : ℚ[X]) (hT : T ∈ chudIntPoly) (hT0 : T ≠ 0)
    (B : Matrix (Fin n) (Fin n) ℚ[X]) (f : Fin n → PowerSeries ℚ)
    (hode : ∀ i, T • PowerSeries.derivative (f i) = ∑ j, B i j • f j)
    (C : ℝ) (hG : ChudGVec f C)
    (hind : ∀ l : Fin n → ℚ[X], ∑ i, l i • f i = 0 → l = 0) :
    ∃ C' : ℝ, ∀ s : ℕ, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C' ^ (s + 1) ∧
      ∀ m ≤ s, ∀ a b, ((q : ℚ) / m.factorial) • chudH T B m a b ∈ chudIntPoly := by
  classical
  have hC1 : 1 ≤ C := hG.1
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hC1
  -- a common degree bound for `T` and `B`
  obtain ⟨t, ht, hBt⟩ : ∃ t : ℕ, T.natDegree ≤ t ∧ ∀ i j, (B i j).natDegree ≤ t := by
    refine ⟨T.natDegree + ∑ i, ∑ j, (B i j).natDegree, Nat.le_add_right _ _, fun i j ↦ ?_⟩
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact (Finset.single_le_sum (f := fun j ↦ (B i j).natDegree) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i ↦ ∑ j, (B i j).natDegree) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨c, hc⟩ := chud_zero_estimate T hT0 B f hind
  have hτ1 : (1 : ℝ) ≤ ((chudL1 T : ℚ) : ℝ) := by exact_mod_cast chudL1_one_le hT hT0
  have hτ0 : (0 : ℝ) ≤ ((chudL1 T : ℚ) : ℝ) := le_trans zero_le_one hτ1
  have hG1 : (1 : ℝ) ≤ 16 * C ^ 4 := by nlinarith [one_le_pow₀ hC1 (n := 4)]
  have hA1 : (1 : ℝ) ≤ n.factorial * ((chudL1 T : ℚ) : ℝ) ^ (n * n) :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast n.factorial_pos) (one_le_pow₀ hτ1)
  refine ⟨n.factorial * ((chudL1 T : ℚ) : ℝ) ^ (n * n) *
    (16 * C ^ 4) ^ ((2 * n + 1) * (n * (t + 1) + c + 1) * n), fun s ↦ ?_⟩
  -- the parameters
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = (s + n) * (t + 1) + c + 1 := ⟨_, rfl⟩
  have hsn : 1 ≤ (s + n) * (t + 1) := Nat.mul_pos (by omega) (Nat.succ_pos t)
  have hM2 : 2 ≤ M := by omega
  have hrange : ∀ h, h < s + n → h * (t + 1) < M := fun h hh ↦ by
    have : h * (t + 1) ≤ (s + n) * (t + 1) := Nat.mul_le_mul_right _ hh.le
    omega
  have hMle : M ≤ (n * (t + 1) + c + 1) * (s + 1) := by
    have h1 : s + n ≤ n * (s + 1) := by nlinarith [Nat.mul_le_mul_right s hn]
    have h2 : (s + n) * (t + 1) ≤ n * (s + 1) * (t + 1) := Nat.mul_le_mul_right _ h1
    have h3 : c + 1 ≤ (c + 1) * (s + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos s)
    calc M = (s + n) * (t + 1) + (c + 1) := by omega
      _ ≤ n * (s + 1) * (t + 1) + (c + 1) * (s + 1) := Nat.add_le_add h2 h3
      _ = (n * (t + 1) + c + 1) * (s + 1) := by ring
  have hKle : (2 * n * M + M) * n ≤ (2 * n + 1) * (n * (t + 1) + c + 1) * n * (s + 1) := by
    calc (2 * n * M + M) * n = (2 * n + 1) * n * M := by ring
      _ ≤ (2 * n + 1) * n * ((n * (t + 1) + c + 1) * (s + 1)) := Nat.mul_le_mul_left _ hMle
      _ = (2 * n + 1) * (n * (t + 1) + c + 1) * n * (s + 1) := by ring
  -- the Padé approximant
  obtain ⟨Q, P, hQ0, hQN, hPade, hZ⟩ :=
    chud_pade_package hn T hT B t ht hBt f hode C hG (2 * n * M) M hM2 le_rfl
  have hdet : (chudZmat T B P).det ≠ 0 :=
    (chudZmat_det_ne_zero_iff T B P).mpr (hc (2 * n * M) M (by omega) Q P hQ0 hQN hPade)
  obtain ⟨q, hq0, hqV, hq⟩ := chud_denominator T hT hT0 B P s
    (fun h hh i ↦ (hZ h (hrange h hh) i).1) hdet
  refine ⟨q, hq0, ?_, hq⟩
  -- the size of the entries of `Zmat`
  have hβ : ∀ a b : Fin n, ((chudL1 (chudZmat T B P a b) : ℚ) : ℝ) ≤
      ((chudL1 T : ℚ) : ℝ) ^ n * (16 * C ^ 4) ^ (2 * n * M + M) := by
    intro a b
    have h1 := (hZ b (hrange b (by omega)) a).2
    rw [chudZmat_apply]
    have h2 := chud_size_arith C hC1 (2 * n * M) M (by omega)
    have h3 : ((chudL1 T : ℚ) : ℝ) ^ (b : ℕ) ≤ ((chudL1 T : ℚ) : ℝ) ^ n :=
      pow_le_pow_right₀ hτ1 b.isLt.le
    push_cast at h1 h2
    calc ((chudL1 (chudZ T B P b a) : ℚ) : ℝ)
        ≤ ((chudL1 T : ℚ) : ℝ) ^ (b : ℕ) * (2 ^ (2 * n * M) *
            ((2 * (n : ℝ) * M + 1) ^ 2 * C ^ (2 * (2 * n * M + M))) *
            ((2 * (n : ℝ) * M + M) * C ^ (2 * (2 * n * M + M)))) := by
          refine h1.trans (le_of_eq ?_)
          ring
      _ ≤ ((chudL1 T : ℚ) : ℝ) ^ n * (16 * C ^ 4) ^ (2 * n * M + M) :=
          mul_le_mul h3 h2 (by positivity) (pow_nonneg hτ0 _)
  -- the size of the determinant
  have : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  obtain ⟨x₀, hmax⟩ := Finite.exists_max
    (fun x : Fin n × Fin n ↦ chudL1 (chudZmat T B P x.1 x.2))
  have hV := chudL1_det_le (chudZmat T B P) (chudL1 (chudZmat T B P x₀.1 x₀.2))
    (fun a b ↦ hmax (a, b))
  have hV' : ((chudL1 (chudZmat T B P).det : ℚ) : ℝ) ≤
      n.factorial * (((chudL1 T : ℚ) : ℝ) ^ n * (16 * C ^ 4) ^ (2 * n * M + M)) ^ n := by
    calc ((chudL1 (chudZmat T B P).det : ℚ) : ℝ)
        ≤ ((n.factorial * chudL1 (chudZmat T B P x₀.1 x₀.2) ^ n : ℚ) : ℝ) := by
          exact_mod_cast hV
      _ = n.factorial * ((chudL1 (chudZmat T B P x₀.1 x₀.2) : ℚ) : ℝ) ^ n := by push_cast; ring
      _ ≤ n.factorial * (((chudL1 T : ℚ) : ℝ) ^ n * (16 * C ^ 4) ^ (2 * n * M + M)) ^ n := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact pow_le_pow_left₀ (by exact_mod_cast chudL1_nonneg _) (hβ x₀.1 x₀.2) n
  calc (q : ℝ) = (((q : ℕ) : ℚ) : ℝ) := by norm_cast
    _ ≤ ((chudL1 (chudZmat T B P).det : ℚ) : ℝ) := by exact_mod_cast hqV
    _ ≤ n.factorial * (((chudL1 T : ℚ) : ℝ) ^ n * (16 * C ^ 4) ^ (2 * n * M + M)) ^ n := hV'
    _ = n.factorial * ((chudL1 T : ℚ) : ℝ) ^ (n * n) *
          (16 * C ^ 4) ^ ((2 * n * M + M) * n) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        ring
    _ ≤ n.factorial * ((chudL1 T : ℚ) : ℝ) ^ (n * n) *
          (16 * C ^ 4) ^ ((2 * n + 1) * (n * (t + 1) + c + 1) * n * (s + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG1 hKle) (by positivity)
    _ ≤ (n.factorial * ((chudL1 T : ℚ) : ℝ) ^ (n * n)) ^ (s + 1) *
          (16 * C ^ 4) ^ ((2 * n + 1) * (n * (t + 1) + c + 1) * n * (s + 1)) :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ hA1 (Nat.succ_ne_zero s)) (by positivity)
    _ = (n.factorial * ((chudL1 T : ℚ) : ℝ) ^ (n * n) *
          (16 * C ^ 4) ^ ((2 * n + 1) * (n * (t + 1) + c + 1) * n)) ^ (s + 1) := by
        rw [pow_mul (16 * C ^ 4) ((2 * n + 1) * (n * (t + 1) + c + 1) * n) (s + 1), ← mul_pow]

end Ising3D
