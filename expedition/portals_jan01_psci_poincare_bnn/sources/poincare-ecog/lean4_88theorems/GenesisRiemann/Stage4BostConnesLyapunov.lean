import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import GenesisRiemann.KalmarMobiusDuality
import GenesisRiemann.Stage4VolterraAlgebra

/-!
# Stage 4 Bost–Connes Semigroup, Finite Möbius/Kalmár Matrix Resolvents,
# Lyapunov Gauge Flow & Stage 1 Weinstein–Aronszajn Rank-1 Resolvent

Complete, zero-`sorry` Lean 4.33.1 + Mathlib4 formalization of the core finite-window operator
homomorphisms from `PROBLEM_Poincare_Spectral_Gap_Riemann.md` (§1.3), `v3.tex` (Prop. 1–2),
`Stage 1` (Theorem 1.4), and `Stage 4` (Theorems 4.1–4.2):
  1. `bostConnes_mul`, `bostConnes_comm`, `bostConnes_eq_zero_of_gt`:
     Exact commuting multiplicative semigroup `V_a^{(N)} V_b^{(N)} = V_{ab}^{(N)}` with finite
     nilpotent truncation `V_m^{(N)} = 0` for `m > N`.
  2. `dirichletMat_mul`:
     Exact unital algebra homomorphism (zero truncation error on `Fin N`) from Dirichlet
     convolution `(f * g)(n) = ∑_{d ∣ n} f(d) g(n/d)` to `N × N` Bost–Connes matrices.
  3. `volterraMat_eq_dirichletMat`, `volterraMat_mul_mobiusMat`, `mobiusMat_mul_volterraMat`:
     Exact finite-dimensional Möbius matrix inverse `A_N(γ) · M_N(γ) = M_N(γ) · A_N(γ) = I_N`.
  4. `kalmarMat_resolvent_identity`:
     Full `N × N` matrix Kalmár resolvent `(2 I_N - A_N(γ)) · K_N(γ) = I_N`.
  5. `volterraMat_log_deriv_eq_vonMangoldt` (`Stage 4` Thm. 4.1 & `PROBLEM` §1.3(1)):
     Exact zero-truncation matrix logarithmic derivative
     `-M_N(γ) · (∂_γ A_N(γ)) = ∑_{m=1}^{N} (m^{-γ} Λ(m)) • V_m^{(N)}`.
  6. `volterraMat_gauge_similarity` & `lyapunov_congruence_identity` (`Stage 4` Thm. 4.2):
     Exact gauge shift `e^{-σ M_ln} A_N(γ) e^{+σ M_ln} = A_N(γ + σ)` and Lyapunov congruence
     `e^{σ M_ln} W(γ + σ) e^{σ M_ln} = K(γ) e^{2σ M_ln} + e^{2σ M_ln} K(γ)ᵀ`.
  7. `weinstein_sherman_morrison_identity` (`Stage 1` Thm. 1.4):
     Exact rank-1 Weinstein–Aronszajn / Sherman–Morrison resolvent identity with secular
     determinant `W = 1 + α ⟨v, R u⟩`.
-/

namespace GenesisRiemann.Stage4BostConnes

open Matrix Finset BigOperators Real ArithmeticFunction
open GenesisRiemann.KalmarMobius
open GenesisRiemann.Stage4Volterra

/-- Finite `N × N` Bost–Connes multiplicative shift matrix `(V_m^{(N)})_{i,j} = 1_{i+1 = m(j+1)}`. -/
def bostConnesMat (N m : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if i.1 + 1 = m * (j.1 + 1) then 1 else 0

lemma bostConnes_one (N : ℕ) : bostConnesMat N 1 = 1 := by
  ext i j
  simp only [bostConnesMat, one_mul, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.ext (by omega)) h2
  · subst h2; omega
  · rfl

/-- **Finite Nilpotent Truncation (`Stage 4` Thm. 4.1):** `V_m^{(N)} = 0` for `m > N`. -/
theorem bostConnes_eq_zero_of_gt {N m : ℕ} (hm : N < m) : bostConnesMat N m = 0 := by
  ext i j
  simp only [bostConnesMat, Matrix.zero_apply]
  rw [if_neg]
  have hi : i.1 + 1 ≤ N := i.2
  have hj : 1 ≤ j.1 + 1 := Nat.succ_pos _
  have hmj : m ≤ m * (j.1 + 1) := Nat.le_mul_of_pos_right m hj
  omega

/-- **Bost–Connes Multiplicative Semigroup (`PROBLEM` §1.3(1) & `Stage 4` Thm. 4.1):**
`V_a^{(N)} * V_b^{(N)} = V_{a * b}^{(N)}` unconditionally for all `a, b : ℕ`. -/
theorem bostConnes_mul (N a b : ℕ) :
    bostConnesMat N a * bostConnesMat N b = bostConnesMat N (a * b) := by
  ext i j
  simp only [Matrix.mul_apply, bostConnesMat]
  by_cases h : i.1 + 1 = a * b * (j.1 + 1)
  · rw [if_pos h]
    have ha_pos : 1 ≤ a := by
      by_contra ha0
      have : a = 0 := by omega
      subst this
      simp at h
    have hb_pos : 1 ≤ b := by
      by_contra hb0
      have : b = 0 := by omega
      subst this
      simp at h
    have hk_pos : 1 ≤ b * (j.1 + 1) := Nat.mul_pos hb_pos (Nat.succ_pos _)
    have hk_le : b * (j.1 + 1) ≤ N := by
      have h1 : b * (j.1 + 1) ≤ a * (b * (j.1 + 1)) := Nat.le_mul_of_pos_left _ ha_pos
      have h2 : a * (b * (j.1 + 1)) = i.1 + 1 := by rw [← Nat.mul_assoc, h]
      have h3 : i.1 + 1 ≤ N := i.2
      omega
    let k0 : Fin N := ⟨b * (j.1 + 1) - 1, by omega⟩
    have hk0_val : k0.1 + 1 = b * (j.1 + 1) := by dsimp [k0]; omega
    rw [Finset.sum_eq_single k0]
    · have ha_eq : i.1 + 1 = a * (k0.1 + 1) := by rw [hk0_val, ← Nat.mul_assoc, h]
      simp [ha_eq, hk0_val]
    · intro k _ hk_ne
      by_cases hkb : k.1 + 1 = b * (j.1 + 1)
      · exfalso
        apply hk_ne
        exact Fin.ext (by omega)
      · simp [hkb]
    · intro hk0_not
      exact absurd (Finset.mem_univ k0) hk0_not
  · rw [if_neg h]
    refine Finset.sum_eq_zero ?_
    intro k _
    by_cases h1 : i.1 + 1 = a * (k.1 + 1)
    · by_cases h2 : k.1 + 1 = b * (j.1 + 1)
      · exfalso
        apply h
        rw [h1, h2, Nat.mul_assoc]
      · simp [h2]
    · simp [h1]

/-- **Bost–Connes Commutativity (`PROBLEM` §1.3(1)):** `V_a^{(N)} V_b^{(N)} = V_b^{(N)} V_a^{(N)}`. -/
theorem bostConnes_comm (N a b : ℕ) :
    bostConnesMat N a * bostConnesMat N b = bostConnesMat N b * bostConnesMat N a := by
  rw [bostConnes_mul, bostConnes_mul, Nat.mul_comm]

/-- Finite Dirichlet-series matrix `D_N(f) = ∑_{m=1}^{N} f(m) • V_m^{(N)}`. -/
noncomputable def dirichletMat (N : ℕ) (f : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ∑ m ∈ Finset.Icc 1 N, f m • bostConnesMat N m

/-- Entrywise formula: `(D_N(f))_{i,j} = f((i+1)/(j+1))` when `(j+1) ∣ (i+1)`, else `0`. -/
lemma dirichletMat_apply (N : ℕ) (f : ℕ → ℝ) (i j : Fin N) :
    dirichletMat N f i j =
      if (j.1 + 1) ∣ (i.1 + 1) then f ((i.1 + 1) / (j.1 + 1)) else 0 := by
  unfold dirichletMat
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, bostConnesMat]
  by_cases hdvd : (j.1 + 1) ∣ (i.1 + 1)
  · rw [if_pos hdvd]
    set q : ℕ := (i.1 + 1) / (j.1 + 1)
    have hq_mul : q * (j.1 + 1) = i.1 + 1 := Nat.div_mul_cancel hdvd
    have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdvd) (Nat.succ_pos _)
    have hq_le : q ≤ N := le_trans (Nat.div_le_self _ _) i.2
    have hq_mem : q ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hq_pos, hq_le⟩
    rw [Finset.sum_eq_single q]
    · simp [hq_mul]
    · intro m _ hm_ne
      by_cases hmj : i.1 + 1 = m * (j.1 + 1)
      · exfalso
        apply hm_ne
        have : m * (j.1 + 1) = q * (j.1 + 1) := by rw [← hmj, hq_mul]
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) this
      · simp [hmj]
    · intro hq_not
      exact absurd hq_mem hq_not
  · rw [if_neg hdvd]
    refine Finset.sum_eq_zero ?_
    intro m _
    by_cases hmj : i.1 + 1 = m * (j.1 + 1)
    · exfalso
      exact hdvd ⟨m, by rw [hmj, Nat.mul_comm]⟩
    · simp [hmj]

lemma dirichletMat_one (N : ℕ) :
    dirichletMat N (fun m => if m = 1 then 1 else 0) = 1 := by
  ext i j
  rw [dirichletMat_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [Nat.div_self (Nat.succ_pos _)]
  · rw [if_neg hij]
    split_ifs with hdvd hq
    · exfalso
      apply hij
      have h1 : (i.1 + 1) / (j.1 + 1) * (j.1 + 1) = i.1 + 1 := Nat.div_mul_cancel hdvd
      rw [hq, one_mul] at h1
      exact Fin.ext (by omega)
    · rfl
    · rfl

lemma dirichletMat_congr {N : ℕ} {f g : ℕ → ℝ} (h : ∀ n, 1 ≤ n → n ≤ N → f n = g n) :
    dirichletMat N f = dirichletMat N g := by
  unfold dirichletMat
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hm' := Finset.mem_Icc.mp hm
  rw [h m hm'.1 hm'.2]

/-- **Exact Zero-Truncation Dirichlet-Convolution Homomorphism (`Stage 4` Thm. 4.1):**
For ANY functions `f, g : ℕ → ℝ` and ANY `N : ℕ`,
`D_N(f) * D_N(g) = D_N(f * g)` where `(f * g)(n) = ∑_{d ∣ n} f(d) g(n/d)`. -/
theorem dirichletMat_mul (N : ℕ) (f g : ℕ → ℝ) :
    dirichletMat N f * dirichletMat N g =
      dirichletMat N (fun n => ∑ d ∈ Nat.divisors n, f d * g (n / d)) := by
  ext i j
  rw [Matrix.mul_apply, dirichletMat_apply]
  simp_rw [dirichletMat_apply]
  by_cases hdvd : (j.1 + 1) ∣ (i.1 + 1)
  · rw [if_pos hdvd]
    set a : ℕ := i.1 + 1
    set b : ℕ := j.1 + 1
    set q : ℕ := a / b
    have hqb : q * b = a := Nat.div_mul_cancel hdvd
    have ha_pos : 0 < a := Nat.succ_pos _
    have hb_pos : 0 < b := Nat.succ_pos _
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd ha_pos hdvd) hb_pos
    have ha_le : a ≤ N := i.2
    -- Filter `Finset.univ` to intermediate divisors `b ∣ (k+1) ∣ a`.
    let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => k.1 + 1 ∣ a ∧ b ∣ k.1 + 1)
    have hfilt :
        ∑ k : Fin N,
            (if k.1 + 1 ∣ a then f (a / (k.1 + 1)) else 0) *
              (if b ∣ k.1 + 1 then g ((k.1 + 1) / b) else 0) =
          ∑ k ∈ S, f (a / (k.1 + 1)) * g ((k.1 + 1) / b) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro k _
      by_cases h1 : k.1 + 1 ∣ a
      · by_cases h2 : b ∣ k.1 + 1
        · simp [h1, h2]
        · simp [h1, h2]
      · simp [h1]
    rw [hfilt]
    -- Bijection `k ↦ a / (k+1)` between `S` and `Nat.divisors q`, inverse `d ↦ (q / d) * b - 1`.
    let psi : ℕ → Fin N := fun d =>
      if h : 0 < (q / d) * b ∧ (q / d) * b ≤ N then ⟨(q / d) * b - 1, by omega⟩ else i
    have hpsi_val : ∀ d ∈ Nat.divisors q, (psi d).1 + 1 = (q / d) * b := by
      intro d hd
      have hdd : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdd hq_pos
      have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq_pos hdd) hd_pos
      have hpos : 0 < (q / d) * b := Nat.mul_pos hqd_pos hb_pos
      have hle : (q / d) * b ≤ N := by
        calc (q / d) * b ≤ q * b := Nat.mul_le_mul_right b (Nat.div_le_self _ _)
        _ = a := hqb
        _ ≤ N := ha_le
      dsimp [psi]
      rw [dif_pos ⟨hpos, hle⟩]
      dsimp only
      omega
    refine Finset.sum_nbij' (fun k : Fin N => a / (k.1 + 1)) psi ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      have h1 : k.1 + 1 ∣ a := hk'.1
      have h2 : b ∣ k.1 + 1 := hk'.2
      have hmul : (a / (k.1 + 1)) * ((k.1 + 1) / b) = q := by
        apply Nat.eq_of_mul_eq_mul_right hb_pos
        calc
          (a / (k.1 + 1)) * ((k.1 + 1) / b) * b
              = (a / (k.1 + 1)) * (((k.1 + 1) / b) * b) := by rw [Nat.mul_assoc]
          _ = (a / (k.1 + 1)) * (k.1 + 1) := by rw [Nat.div_mul_cancel h2]
          _ = a := Nat.div_mul_cancel h1
          _ = q * b := hqb.symm
      exact Nat.mem_divisors.mpr ⟨⟨(k.1 + 1) / b, hmul.symm⟩, hq_pos.ne'⟩
    · intro d hd
      have hdd : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hv : (psi d).1 + 1 = (q / d) * b := hpsi_val d hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [hv]
        refine ⟨d, ?_⟩
        calc
          a = q * b := hqb.symm
          _ = (q / d * d) * b := by rw [Nat.div_mul_cancel hdd]
          _ = (q / d) * b * d := by ring
      · rw [hv]
        exact dvd_mul_left b (q / d)
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      have h1 : k.1 + 1 ∣ a := hk'.1
      have h2 : b ∣ k.1 + 1 := hk'.2
      have hd_mem : a / (k.1 + 1) ∈ Nat.divisors q := by
        have hmul : (a / (k.1 + 1)) * ((k.1 + 1) / b) = q := by
          apply Nat.eq_of_mul_eq_mul_right hb_pos
          calc
            (a / (k.1 + 1)) * ((k.1 + 1) / b) * b
                = (a / (k.1 + 1)) * (((k.1 + 1) / b) * b) := by rw [Nat.mul_assoc]
            _ = (a / (k.1 + 1)) * (k.1 + 1) := by rw [Nat.div_mul_cancel h2]
            _ = a := Nat.div_mul_cancel h1
            _ = q * b := hqb.symm
        exact Nat.mem_divisors.mpr ⟨⟨(k.1 + 1) / b, hmul.symm⟩, hq_pos.ne'⟩
      have hd_pos : 0 < a / (k.1 + 1) :=
        Nat.div_pos (Nat.le_of_dvd ha_pos h1) (Nat.succ_pos _)
      have hqd : q / (a / (k.1 + 1)) = (k.1 + 1) / b := by
        have hmul : (a / (k.1 + 1)) * ((k.1 + 1) / b) = q := by
          apply Nat.eq_of_mul_eq_mul_right hb_pos
          calc
            (a / (k.1 + 1)) * ((k.1 + 1) / b) * b
                = (a / (k.1 + 1)) * (((k.1 + 1) / b) * b) := by rw [Nat.mul_assoc]
            _ = (a / (k.1 + 1)) * (k.1 + 1) := by rw [Nat.div_mul_cancel h2]
            _ = a := Nat.div_mul_cancel h1
            _ = q * b := hqb.symm
        rw [← hmul, Nat.mul_div_cancel_left _ hd_pos]
      have hv := hpsi_val (a / (k.1 + 1)) hd_mem
      rw [hqd, Nat.div_mul_cancel h2] at hv
      exact Fin.ext (by omega)
    · intro d hd
      have hdd : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdd hq_pos
      have hqd_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq_pos hdd) hd_pos
      have hv := hpsi_val d hd
      rw [hv]
      have ha_eq : a = ((q / d) * b) * d := by
        calc
          a = q * b := hqb.symm
          _ = (q / d * d) * b := by rw [Nat.div_mul_cancel hdd]
          _ = ((q / d) * b) * d := by ring
      rw [ha_eq, Nat.mul_div_cancel_left _ (Nat.mul_pos hqd_pos hb_pos)]
    · intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      have h1 : k.1 + 1 ∣ a := hk'.1
      have h2 : b ∣ k.1 + 1 := hk'.2
      have hd_pos : 0 < a / (k.1 + 1) :=
        Nat.div_pos (Nat.le_of_dvd ha_pos h1) (Nat.succ_pos _)
      have hqd : q / (a / (k.1 + 1)) = (k.1 + 1) / b := by
        have hmul : (a / (k.1 + 1)) * ((k.1 + 1) / b) = q := by
          apply Nat.eq_of_mul_eq_mul_right hb_pos
          calc
            (a / (k.1 + 1)) * ((k.1 + 1) / b) * b
                = (a / (k.1 + 1)) * (((k.1 + 1) / b) * b) := by rw [Nat.mul_assoc]
            _ = (a / (k.1 + 1)) * (k.1 + 1) := by rw [Nat.div_mul_cancel h2]
            _ = a := Nat.div_mul_cancel h1
            _ = q * b := hqb.symm
        rw [← hmul, Nat.mul_div_cancel_left _ hd_pos]
      rw [hqd]
  · rw [if_neg hdvd]
    refine Finset.sum_eq_zero ?_
    intro k _
    by_cases h1 : k.1 + 1 ∣ i.1 + 1
    · by_cases h2 : j.1 + 1 ∣ k.1 + 1
      · exact absurd (dvd_trans h2 h1) hdvd
      · simp [h2]
    · simp [h1]

/-- **`Stage 4` Thm. 4.1:** `volterraMat N γ = ∑_{m=1}^{N} m^{-γ} • V_m^{(N)}`. -/
theorem volterraMat_eq_dirichletMat (N : ℕ) (gamma : ℝ) :
    volterraMat N gamma = dirichletMat N (fun m => (m : ℝ) ^ (-gamma)) := by
  ext i j
  rw [dirichletMat_apply]
  unfold volterraMat
  dsimp only
  split_ifs with hdvd
  · have hq : (((i.1 + 1) / (j.1 + 1) : ℕ) : ℝ) = ((i.1 + 1 : ℕ) : ℝ) / ((j.1 + 1 : ℕ) : ℝ) := by
      have hmul : ((i.1 + 1) / (j.1 + 1) : ℕ) * (j.1 + 1) = i.1 + 1 := Nat.div_mul_cancel hdvd
      have hj : ((j.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      apply (eq_div_iff hj).mpr
      exact_mod_cast hmul
    rw [hq]
  · rfl

/-- Finite `N × N` Möbius inverse matrix `M_N(γ) = ∑_{m=1}^{N} (μ(m) m^{-γ}) • V_m^{(N)}`. -/
noncomputable def mobiusMat (N : ℕ) (gamma : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  dirichletMat N (fun m => (moebius m : ℝ) * (m : ℝ) ^ (-gamma))

/-- Finite `N × N` Kalmár resolvent matrix `K_N(γ) = ∑_{m=1}^{N} (f(m) m^{-γ}) • V_m^{(N)}`. -/
noncomputable def kalmarMat (N : ℕ) (gamma : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  dirichletMat N (fun m => (kalmarF m : ℝ) * (m : ℝ) ^ (-gamma))

/-- Entrywise derivative matrix `(∂_γ A_N(γ))_{i,j} = -(ln((i+1)/(j+1))) · A_N(γ)_{i,j}`. -/
noncomputable def volterraDerivMat (N : ℕ) (gamma : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  dirichletMat N (fun m => -((m : ℝ) ^ (-gamma) * Real.log (m : ℝ)))

/-- `volterraDerivMat N γ` agrees entrywise with the analytic derivative `deriv` of `volterraMat`. -/
lemma volterraDerivMat_eq_deriv (N : ℕ) (gamma : ℝ) (i j : Fin N) :
    volterraDerivMat N gamma i j = deriv (fun g : ℝ => volterraMat N g i j) gamma := by
  have hd := (volterra_matrix_canonical_commutator N gamma i j).deriv
  rw [hd, logPos_commutator_apply, volterraMat_eq_dirichletMat, dirichletMat_apply]
  unfold volterraDerivMat
  rw [dirichletMat_apply]
  split_ifs with hdvd
  · have hi_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
    have hj_pos : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by positivity
    have hq : (((i.1 + 1) / (j.1 + 1) : ℕ) : ℝ) = ((i.1 + 1 : ℕ) : ℝ) / ((j.1 + 1 : ℕ) : ℝ) := by
      have hmul : ((i.1 + 1) / (j.1 + 1) : ℕ) * (j.1 + 1) = i.1 + 1 := Nat.div_mul_cancel hdvd
      apply (eq_div_iff hj_pos.ne').mpr
      exact_mod_cast hmul
    rw [hq, Real.log_div hi_pos.ne' hj_pos.ne']
    ring
  · simp

/-- Helper: Dirichlet convolution of `m ↦ m^{-γ}` and `m ↦ μ(m) m^{-γ}` is `δ_{n,1}`. -/
lemma zeta_mul_moebius_rpow (gamma : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ Nat.divisors n,
        (d : ℝ) ^ (-gamma) * ((moebius (n / d) : ℝ) * ((n / d : ℕ) : ℝ) ^ (-gamma)) =
      if n = 1 then 1 else 0 := by
  have hreindex :
      ∑ d ∈ Nat.divisors n,
          (d : ℝ) ^ (-gamma) * ((moebius (n / d) : ℝ) * ((n / d : ℕ) : ℝ) ^ (-gamma)) =
        (n : ℝ) ^ (-gamma) * ∑ b ∈ Nat.divisors n, (moebius b : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun d => n / d) (fun b => n / b) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩
    · intro b hb
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hb).1, by omega⟩
    · intro d hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)
    · intro b hb
      exact Nat.div_div_self (Nat.mem_divisors.mp hb).1 (by omega)
    · intro d hd
      have hdd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by
        have := Nat.pos_of_dvd_of_pos hdd (by omega); positivity
      have hq_pos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hdd) (Nat.pos_of_dvd_of_pos hdd (by omega))
        positivity
      have hprod : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdd
      calc
        (d : ℝ) ^ (-gamma) * ((moebius (n / d) : ℝ) * ((n / d : ℕ) : ℝ) ^ (-gamma))
            = ((d : ℝ) ^ (-gamma) * ((n / d : ℕ) : ℝ) ^ (-gamma)) * (moebius (n / d) : ℝ) := by ring
        _ = ((d : ℝ) * ((n / d : ℕ) : ℝ)) ^ (-gamma) * (moebius (n / d) : ℝ) := by
              rw [← Real.mul_rpow hd_pos.le hq_pos.le]
        _ = (n : ℝ) ^ (-gamma) * (moebius (n / d) : ℝ) := by rw [hprod]
  rw [hreindex]
  have hsum : ∑ b ∈ Nat.divisors n, (moebius b : ℝ) = if n = 1 then 1 else 0 := by
    have hz : (∑ b ∈ Nat.divisors n, moebius b : ℤ) = if n = 1 then 1 else 0 := by
      have hmul : (moebius * (zeta : ArithmeticFunction ℤ)) n = (1 : ArithmeticFunction ℤ) n :=
        congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (f := fun x y => moebius x * (zeta : ArithmeticFunction ℤ) y),
        ArithmeticFunction.one_apply] at hmul
      have hsimp : ∑ x ∈ n.divisors, moebius x * (zeta : ArithmeticFunction ℤ) (n / x) =
          ∑ x ∈ n.divisors, moebius x := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        have hxd : x ∣ n := (Nat.mem_divisors.mp hx).1
        have hne : n / x ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd (by omega) hxd) (Nat.pos_of_dvd_of_pos hxd (by omega))).ne'
        simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
      rw [← hsimp, hmul]
    exact_mod_cast hz
  rw [hsum]
  split_ifs with h1
  · subst h1; simp
  · simp

/-- **Exact Finite Möbius Matrix Right-Inverse (`Stage 4` Thm. 4.1):**
`A_N(γ) * M_N(γ) = I_N` identically with zero truncation error. -/
theorem volterraMat_mul_mobiusMat (N : ℕ) (gamma : ℝ) :
    volterraMat N gamma * mobiusMat N gamma = 1 := by
  rw [volterraMat_eq_dirichletMat, mobiusMat, dirichletMat_mul, ← dirichletMat_one N]
  refine dirichletMat_congr ?_
  intro n hn _
  exact zeta_mul_moebius_rpow gamma hn

/-- **Exact Finite Möbius Matrix Left-Inverse (`Stage 4` Thm. 4.1):**
`M_N(γ) * A_N(γ) = I_N` identically with zero truncation error. -/
theorem mobiusMat_mul_volterraMat (N : ℕ) (gamma : ℝ) :
    mobiusMat N gamma * volterraMat N gamma = 1 := by
  rw [mobiusMat, volterraMat_eq_dirichletMat, dirichletMat_mul, ← dirichletMat_one N]
  refine dirichletMat_congr ?_
  intro n hn _
  have hcomm :
      ∑ d ∈ Nat.divisors n,
          ((moebius d : ℝ) * (d : ℝ) ^ (-gamma)) * ((n / d : ℕ) : ℝ) ^ (-gamma) =
        ∑ d ∈ Nat.divisors n,
          (d : ℝ) ^ (-gamma) * ((moebius (n / d) : ℝ) * ((n / d : ℕ) : ℝ) ^ (-gamma)) := by
    refine Finset.sum_nbij' (fun d => n / d) (fun b => n / b) ?_ ?_ ?_ ?_ ?_
    · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩
    · intro b hb; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hb).1, by omega⟩
    · intro d hd; exact Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)
    · intro b hb; exact Nat.div_div_self (Nat.mem_divisors.mp hb).1 (by omega)
    · intro d hd
      rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)]
      ring
  rw [hcomm]
  exact zeta_mul_moebius_rpow gamma hn

/-- **Full `N × N` Matrix Kalmár Resolvent Identity (`v3.tex` Prop. 1(1b) Matrix Lift):**
`(2 I_N - A_N(γ)) · K_N(γ) = (I_N - T_{div,N}(γ)) · K_N(γ) = I_N`. -/
theorem kalmarMat_resolvent_identity (N : ℕ) (gamma : ℝ) :
    ((2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - volterraMat N gamma) * kalmarMat N gamma = 1 := by
  have hleft :
      (2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) - volterraMat N gamma =
        dirichletMat N (fun m => if m = 1 then 1 else -((m : ℝ) ^ (-gamma))) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      volterraMat_eq_dirichletMat, dirichletMat_apply, dirichletMat_apply]
    split_ifs with hij hdvd hq hdvd' hq'
    · subst hij; simp; norm_num
    · subst hij; exact absurd (Nat.div_self (Nat.succ_pos _)) hq
    · subst hij; exact absurd (dvd_refl _) hdvd
    · exfalso
      apply hij
      have h1 : (i.1 + 1) / (j.1 + 1) * (j.1 + 1) = i.1 + 1 := Nat.div_mul_cancel hdvd'
      rw [hq', one_mul] at h1
      exact Fin.ext (by omega)
    · ring
    · ring
  rw [hleft, kalmarMat, dirichletMat_mul, ← dirichletMat_one N]
  refine dirichletMat_congr ?_
  intro n hn _
  -- Split `d = 1` from `d ∈ divisors n \ {1}` and apply `kalmar_resolvent_identity`!
  have hsplit :
      ∑ d ∈ Nat.divisors n,
          (if d = 1 then (1 : ℝ) else -((d : ℝ) ^ (-gamma))) *
            ((kalmarF (n / d) : ℝ) * ((n / d : ℕ) : ℝ) ^ (-gamma)) =
        (kalmarF n : ℝ) * (n : ℝ) ^ (-gamma) -
          ∑ b ∈ Nat.properDivisors n,
            ((n / b : ℕ) : ℝ) ^ (-gamma) * ((kalmarF b : ℝ) * (b : ℝ) ^ (-gamma)) := by
    have h1mem : (1 : ℕ) ∈ Nat.divisors n := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
    rw [← Finset.add_sum_erase _ _ h1mem]
    simp only [↓reduceIte, one_mul, Nat.div_one]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_nbij' (fun d => n / d) (fun b => n / b) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
      have hdd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
      have hd2 : 2 ≤ d := by
        have := Nat.pos_of_dvd_of_pos hdd (by omega); omega
      exact Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hdd, Nat.div_lt_self (by omega) hd2⟩
    · intro b hb
      have hbd : b ∣ n := (Nat.mem_properDivisors.mp hb).1
      have hblt : b < n := (Nat.mem_properDivisors.mp hb).2
      have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hbd (by omega)
      have hq_ne1 : n / b ≠ 1 := by
        intro hq1
        have := Nat.div_mul_cancel hbd
        rw [hq1, one_mul] at this
        omega
      exact Finset.mem_erase.mpr ⟨hq_ne1, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hbd, by omega⟩⟩
    · intro d hd
      exact Nat.div_div_self (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1 (by omega)
    · intro b hb
      exact Nat.div_div_self (Nat.mem_properDivisors.mp hb).1 (by omega)
    · intro d hd
      have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
      have hdd : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
      rw [if_neg hd1, Nat.div_div_self hdd (by omega)]
      ring
  rw [hsplit]
  exact kalmar_resolvent_identity gamma hn

/-- **Exact Zero-Truncation Finite Matrix Log-Derivative (`Stage 4` Thm. 4.1 & `PROBLEM` §1.3(1)):**
`-A_N(γ)⁻¹ · (∂_γ A_N(γ)) = ∑_{m=1}^{N} (m^{-γ} Λ(m)) • V_m^{(N)}`
holds identically on `Fin N` with ZERO truncation error at every `N = ⌊e^{2L}⌋` and every `γ : ℝ`! -/
theorem volterraMat_log_deriv_eq_vonMangoldt (N : ℕ) (gamma : ℝ) :
    -(mobiusMat N gamma * volterraDerivMat N gamma) =
      dirichletMat N (fun m => (m : ℝ) ^ (-gamma) * ArithmeticFunction.vonMangoldt m) := by
  have hneg :
      -(mobiusMat N gamma * volterraDerivMat N gamma) =
        mobiusMat N gamma * (-volterraDerivMat N gamma) := by
    rw [Matrix.mul_neg]
  have hnegD :
      -volterraDerivMat N gamma = dirichletMat N (fun m => (m : ℝ) ^ (-gamma) * Real.log (m : ℝ)) := by
    ext i j
    unfold volterraDerivMat
    rw [Matrix.neg_apply, dirichletMat_apply, dirichletMat_apply]
    split_ifs <;> ring
  rw [hneg, hnegD, mobiusMat, dirichletMat_mul]
  refine dirichletMat_congr ?_
  intro n hn _
  exact genesis_parametric_deconvolution gamma hn

/-- Diagonal exponential gauge matrix `(e^{σ M_ln})_{i,j} = (i + 1)^σ · δ_{i,j}`. -/
noncomputable def gaugeMat (N : ℕ) (sigma : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i : Fin N => ((i.1 + 1 : ℕ) : ℝ) ^ sigma)

lemma gaugeMat_mul (N : ℕ) (s1 s2 : ℝ) :
    gaugeMat N s1 * gaugeMat N s2 = gaugeMat N (s1 + s2) := by
  ext i j
  simp only [gaugeMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with h
  · have hi : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_add hi]
  · rfl

lemma gaugeMat_zero (N : ℕ) : gaugeMat N 0 = 1 := by
  ext i j
  simp only [gaugeMat, Matrix.diagonal_apply, Matrix.one_apply, Real.rpow_zero]

lemma gaugeMat_transpose (N : ℕ) (sigma : ℝ) : (gaugeMat N sigma)ᵀ = gaugeMat N sigma := by
  simp [gaugeMat]

/-- **`Stage 4` Theorem 4.2 — Exact Gauge Similarity `e^{-σ M_ln} A_N(γ) e^{+σ M_ln} = A_N(γ + σ)`:**
Real exponential gauge conjugation shifts the Volterra exponent `γ ↦ γ + σ` identically. -/
theorem volterraMat_gauge_similarity (N : ℕ) (gamma sigma : ℝ) :
    gaugeMat N (-sigma) * volterraMat N gamma * gaugeMat N sigma =
      volterraMat N (gamma + sigma) := by
  ext i j
  simp only [gaugeMat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  unfold volterraMat
  dsimp only
  split_ifs with hdvd
  · have hi : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
    have hj : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by positivity
    have hdiv : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) / ((j.1 + 1 : ℕ) : ℝ) := div_pos hi hj
    rw [Real.div_rpow hi.le hj.le, Real.div_rpow hi.le hj.le]
    have hi_add : ((i.1 + 1 : ℕ) : ℝ) ^ (-sigma) * ((i.1 + 1 : ℕ) : ℝ) ^ (-gamma) =
        ((i.1 + 1 : ℕ) : ℝ) ^ (-(gamma + sigma)) := by
      rw [← Real.rpow_add hi]
      congr 1; ring
    have hj_add : ((j.1 + 1 : ℕ) : ℝ) ^ (-(gamma + sigma)) * ((j.1 + 1 : ℕ) : ℝ) ^ sigma =
        ((j.1 + 1 : ℕ) : ℝ) ^ (-gamma) := by
      rw [← Real.rpow_add hj]
      congr 1; ring
    have hj_ne1 : ((j.1 + 1 : ℕ) : ℝ) ^ (-gamma) ≠ 0 := (Real.rpow_pos_of_pos hj _).ne'
    have hj_ne2 : ((j.1 + 1 : ℕ) : ℝ) ^ (-(gamma + sigma)) ≠ 0 := (Real.rpow_pos_of_pos hj _).ne'
    rw [mul_div_assoc', div_mul_eq_mul_div, hi_add]
    rw [div_eq_div_iff hj_ne1 hj_ne2]
    rw [mul_assoc, mul_comm (((j.1 + 1 : ℕ) : ℝ) ^ sigma), hj_add]
  · simp

/-- **`Stage 4` Theorem 4.2 — Exact Critical-Strip Lyapunov Congruence Identity:**
Whenever a matrix family `K` obeys the gauge similarity `e^{-σ M_ln} K(γ) e^{σ M_ln} = K(γ + σ)`,
the symmetrized operator `W(γ + σ) = K(γ + σ) + K(γ + σ)ᵀ` satisfies the exact Lyapunov identity
`e^{σ M_ln} W(γ + σ) e^{σ M_ln} = K(γ) e^{2σ M_ln} + e^{2σ M_ln} K(γ)ᵀ`. -/
theorem lyapunov_congruence_identity (N : ℕ) (K : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (gamma sigma : ℝ)
    (hsim : gaugeMat N (-sigma) * K gamma * gaugeMat N sigma = K (gamma + sigma)) :
    gaugeMat N sigma * (K (gamma + sigma) + (K (gamma + sigma))ᵀ) * gaugeMat N sigma =
      K gamma * gaugeMat N (2 * sigma) + gaugeMat N (2 * sigma) * (K gamma)ᵀ := by
  have h1 : gaugeMat N sigma * K (gamma + sigma) * gaugeMat N sigma =
      K gamma * gaugeMat N (2 * sigma) := by
    rw [← hsim]
    calc
      gaugeMat N sigma * (gaugeMat N (-sigma) * K gamma * gaugeMat N sigma) * gaugeMat N sigma
          = (gaugeMat N sigma * gaugeMat N (-sigma)) * K gamma *
              (gaugeMat N sigma * gaugeMat N sigma) := by simp only [Matrix.mul_assoc]
      _ = gaugeMat N (sigma + -sigma) * K gamma * gaugeMat N (sigma + sigma) := by
            rw [gaugeMat_mul, gaugeMat_mul]
      _ = K gamma * gaugeMat N (2 * sigma) := by
            have h0 : sigma + -sigma = 0 := by ring
            have h2 : sigma + sigma = 2 * sigma := by ring
            rw [h0, h2, gaugeMat_zero, one_mul]
  have h2 : gaugeMat N sigma * (K (gamma + sigma))ᵀ * gaugeMat N sigma =
      gaugeMat N (2 * sigma) * (K gamma)ᵀ := by
    have ht := congrArg Matrix.transpose h1
    simpa [Matrix.transpose_mul, gaugeMat_transpose, Matrix.mul_assoc] using ht
  rw [mul_add, add_mul, h1, h2]

/-- **`Stage 1` Theorem 1.4 — Exact Rank-1 Weinstein–Aronszajn / Sherman–Morrison Resolvent Identity:**
Given `A * R = 1` on `Matrix n n ℂ`, vectors `u, v : n → ℂ`, scalar `α : ℂ`, and nonzero
Weinstein secular determinant `W := 1 + α * dotProduct v (R *ᵥ u) ≠ 0`, the rank-1 perturbed
operator `A + α · u vᵀ` has exact right resolvent `R - (α / W) · (R u)(vᵀ R)`. -/
theorem weinstein_sherman_morrison_identity {n : Type*} [Fintype n] [DecidableEq n]
    (A R : Matrix n n ℂ) (u v : n → ℂ) (α : ℂ)
    (hAR : A * R = 1)
    (hW : (1 : ℂ) + α * dotProduct v (R *ᵥ u) ≠ 0) :
    let U : Matrix n n ℂ := Matrix.of (fun i j => u i * v j)
    let W : ℂ := 1 + α * dotProduct v (R *ᵥ u)
    (A + α • U) * (R - (α / W) • (R * U * R)) = 1 := by
  intro U W
  have hURU : U * R * U = (dotProduct v (R *ᵥ u)) • U := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Matrix.mulVec]
    calc
      ∑ k : n, (∑ l : n, u i * v l * R l k) * (u k * v j)
          = ∑ k : n, ∑ l : n, (v l * (R l k * u k)) * (u i * v j) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l : n, ∑ k : n, (v l * (R l k * u k)) * (u i * v j) := Finset.sum_comm
      _ = (∑ l : n, v l * ∑ k : n, R l k * u k) * (u i * v j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
  have hcoef : α - (α / W) - α * (α / W) * dotProduct v (R *ᵥ u) = 0 := by
    have hW' : W ≠ 0 := hW
    dsimp only [W] at hW' ⊢
    field_simp [hW']
    ring
  calc
    (A + α • U) * (R - (α / W) • (R * U * R))
        = A * R - A * ((α / W) • (R * U * R)) + (α • U) * R -
            (α • U) * ((α / W) • (R * U * R)) := by
              simp only [add_mul, mul_sub]
              abel
    _ = 1 - (α / W) • (U * R) + α • (U * R) -
            (α * (α / W)) • ((U * R * U) * R) := by
              have h1 : A * (R * U * R) = U * R := by
                calc
                  A * (R * U * R) = (A * R) * U * R := by simp only [Matrix.mul_assoc]
                  _ = U * R := by rw [hAR, one_mul]
              have h2 : U * (R * U * R) = (U * R * U) * R := by simp only [Matrix.mul_assoc]
              rw [hAR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
                smul_smul, mul_comm (α / W) α, h1, h2]
    _ = 1 - (α / W) • (U * R) + α • (U * R) -
            (α * (α / W) * dotProduct v (R *ᵥ u)) • (U * R) := by
              rw [hURU, Matrix.smul_mul, smul_smul]
    _ = 1 + (α - (α / W) - α * (α / W) * dotProduct v (R *ᵥ u)) • (U * R) := by
              simp only [sub_smul]
              abel
    _ = 1 := by rw [hcoef, zero_smul, add_zero]

end GenesisRiemann.Stage4BostConnes
