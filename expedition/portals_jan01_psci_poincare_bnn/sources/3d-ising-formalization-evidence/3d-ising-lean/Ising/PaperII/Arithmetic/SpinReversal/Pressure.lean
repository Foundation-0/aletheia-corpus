import Ising.PaperII.Arithmetic.SpinReversal.Model

set_option autoImplicit false

/-!
# Paper II, stage P2N: the pressure formula (eq:directional-pressure) and the isotropic diagonal

Source: Appendix G of the paper, l.125-132, l.159-180 and l.270-273
(`appendices/G-dimensional-reduction.tex`).

* The thermodynamic limit exists for all `K_i ≥ 0` and all real `h`, with free and with periodic
  boundary conditions (`p2N_psi_tendsto`, `p2N_psiT_tendsto`); for `d = 3` the limit is the
  library's `pressure` (`p2N_psi_three`).
* (eq:directional-pressure) with the error `1/√N` (`p2N_directional_pressure`, G.21).
* Convergence of `𝓕_d` and `𝓑_d` for `|η| < 1/4` and of `𝓕_d` at `η = 1/4`
  (`p2N_series_analytic`, part of G.34).
* The isotropic diagonal of `d = 3`: `C_n^{(3)}(y, y, y) = (1 - y)^n B_n(y)` (`p2N_diagonal`, G.14),
  `𝓕_3(η, y, y, y) = 𝓕((1 - y)η, y)`, `𝓑_3(η, y, y, y) = 𝓑((1 - y)η, y)` (`p2N_diagonal_series`,
  `p2N_diagonal_quarter`, G.22).
-/

open Polynomial MeasureTheory Filter Topology
open scoped PowerSeries ENNReal

namespace Ising3D

noncomputable section

/-- The sum `𝓕_d(η, 𝐲) = Σ_{n ≥ 1} C_n^{(d)}(𝐲) η^n/n` at a real point `𝐲` and a complex number `η`
(the term `n = 0` is zero). -/
def p2N_Fan {d : ℕ} (y : Fin d → ℝ) (η : ℂ) : ℂ :=
  ∑' n : ℕ, ((p2N_ev y (p2N_C d n) : ℝ) : ℂ) / n * η ^ n

/-- The sum `𝓑_d(η, 𝐲) = Σ_{n ≥ 1} C_n^{(d)}(𝐲) η^n` at a real point `𝐲` and a complex number `η`
(`C_0^{(d)} = 0` by convention). -/
def p2N_Ban {d : ℕ} (y : Fin d → ℝ) (η : ℂ) : ℂ :=
  ∑' n : ℕ, ((p2N_ev y (p2N_C d n) : ℝ) : ℂ) * η ^ n

end

/-! ### Elementary identities -/

/-- (Appendix G l.160-168) `-¼ log Y_d = Σ_i K_i`, the zero-field part of the all-plus weight, and
`log(2 cosh h) = -½ log η`. -/
theorem p2N_log_terms {d : ℕ} (K : Fin d → ℝ) (h : ℝ) :
    -(1 / 4) * Real.log (∏ i, p2N_y K i) = ∑ i, K i ∧
      Real.log (2 * Real.cosh h) = -(1 / 2) * Real.log (p2N_eta h) := by
  constructor
  · have h1 : ∏ i, p2N_y K i = Real.exp (-4 * ∑ i, K i) := by
      rw [Finset.mul_sum, Real.exp_sum]
      rfl
    rw [h1, Real.log_exp]
    ring
  · have h1 : p2N_eta h = ((2 * Real.cosh h) ^ 2)⁻¹ := by
      rw [p2N_eta, one_div]
      congr 1
      ring
    rw [h1, Real.log_inv, Real.log_pow]
    push_cast
    ring

/-! ### The thermodynamic limit and (eq:directional-pressure) (G.21) -/

/-- For `d = 3` the pressure `ψ_{3D}` is the library's `pressure`. -/
theorem p2N_psi_three (K : Fin 3 → ℝ) (h : ℝ) : p2N_psi K h = pressure K h := by
  have h1 : ∀ L : Fin 3 → ℕ, p2N_ZF (p2N_box L) K h = partitionFn (box L) K h := fun L ↦ by
    rw [p2N_ZF, partitionFn]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [boltzmann]
    refine congrArg Real.exp (congrArg₂ (· + ·) ?_ rfl)
    exact Finset.sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm
  rw [p2N_psi, pressure]
  refine congrArg (limUnder atTop) (funext fun L ↦ ?_)
  rw [Fin.prod_univ_three, h1]

/-- A tail of `½ Σ a_n w^n/n` for a sequence `0 ≤ a_n ≤ 1/√(n+1)` and `0 ≤ w ≤ 1` lies between `0`
and `w^{M+1}/√M`. -/
theorem p2N_tail (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n : ℕ, a n ≤ 1 / Real.sqrt (n + 1))
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (M : ℕ) (hM : 1 ≤ M) (T : ℝ)
    (hT : HasSum (fun n : ℕ ↦ a (n + 1) / ((n : ℝ) + 1) * w ^ (n + 1)) T) :
    0 ≤ 1 / 2 * (T - ∑ n ∈ Finset.Icc 1 M, a n / n * w ^ n) ∧
      1 / 2 * (T - ∑ n ∈ Finset.Icc 1 M, a n / n * w ^ n) ≤ w ^ (M + 1) / Real.sqrt M := by
  obtain ⟨-, -, h3, h4, -, -, h5⟩ := p2F_tail_chain a ha0 ha1 w hw0 hw1 M hM
  have h1 := (hasSum_nat_add_iff' M).2 hT
  have h2 : ∑ i ∈ Finset.range M, a (i + 1) / ((i : ℝ) + 1) * w ^ (i + 1) =
      ∑ n ∈ Finset.Icc 1 M, a n / n * w ^ n := by
    have h := Finset.sum_Ico_add' (fun n : ℕ ↦ a n / (n : ℝ) * w ^ n) 0 M 1
    rw [← Finset.range_eq_Ico, zero_add] at h
    rw [show Finset.Icc 1 M = Finset.Ico 1 (M + 1) from rfl, ← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    rfl
  have h6 : (fun n : ℕ ↦ a (n + M + 1) / (((n + M : ℕ) : ℝ) + 1) * w ^ (n + M + 1)) =
      fun n : ℕ ↦ a (n + M + 1) / ((n + M + 1 : ℕ) : ℝ) * w ^ (n + M + 1) := by
    funext n
    push_cast
    rfl
  rw [h2, h6] at h1
  rw [← h1.tsum_eq]
  exact ⟨h3, h4.trans h5⟩

/-- The logarithmic series of the folded zeros: `Σ_{n ≥ 1} m_{V,n} w^n/n = -V⁻¹ Σ_r log(1 - w λ_r)`
at `w = 1/cosh² h`. -/
theorem p2N_log_series {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    HasSum (fun n : ℕ ↦ p2N_mom N K (n + 1) / ((n : ℝ) + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1))
      (2 * (Real.log (2 * Real.cosh h) + ∑ i, K i - p2N_psiT N K h)) := by
  set w : ℝ := 1 / Real.cosh h ^ 2 with hw
  obtain ⟨hw0, hw1⟩ := p2E_sech_sq_mem h
  have h1 : ∀ r ∈ p2N_zeros N K,
      HasSum (fun n : ℕ ↦ (w * exAH_fold r) ^ (n + 1) / ((n : ℝ) + 1))
        (-Real.log (1 - w * exAH_fold r)) := by
    intro r hr
    obtain ⟨h0, hlt⟩ := ((p2N_zeros_circle N K hK).2 r hr).2.2.2
    refine Real.hasSum_pow_div_log_of_abs_lt_one ?_
    rw [abs_of_nonneg (mul_nonneg hw0.le h0)]
    nlinarith
  have h2 := (p2E_ms_hasSum (p2N_zeros N K)
    (fun r n ↦ (w * exAH_fold r) ^ (n + 1) / ((n : ℝ) + 1))
    (fun r ↦ -Real.log (1 - w * exAH_fold r)) h1).div_const ((∏ i, N i : ℕ) : ℝ)
  have hterm : ∀ n : ℕ,
      ((p2N_zeros N K).map fun r ↦ (w * exAH_fold r) ^ (n + 1) / ((n : ℝ) + 1)).sum /
        ((∏ i, N i : ℕ) : ℝ) = p2N_mom N K (n + 1) / ((n : ℝ) + 1) * w ^ (n + 1) := by
    intro n
    have h3 : ((p2N_zeros N K).map fun r ↦ (w * exAH_fold r) ^ (n + 1) / ((n : ℝ) + 1)) =
        (p2N_zeros N K).map fun r ↦ (w ^ (n + 1) / ((n : ℝ) + 1)) * exAH_fold r ^ (n + 1) :=
      Multiset.map_congr rfl fun r _ ↦ by
        rw [mul_pow]
        ring
    rw [h3, Multiset.sum_map_mul_left, p2N_mom]
    ring
  have hval : ((p2N_zeros N K).map fun r ↦ -Real.log (1 - w * exAH_fold r)).sum /
      ((∏ i, N i : ℕ) : ℝ) =
      2 * (Real.log (2 * Real.cosh h) + ∑ i, K i - p2N_psiT N K h) := by
    have h4 : ((p2N_zeros N K).map fun r ↦ -Real.log (1 - w * exAH_fold r)) =
        (p2N_zeros N K).map fun r ↦ (-1 : ℝ) * Real.log (1 - exAH_fold r / Real.cosh h ^ 2) :=
      Multiset.map_congr rfl fun r _ ↦ by rw [hw, one_div, inv_mul_eq_div, neg_one_mul]
    have hV := (p2N_vol_real N).ne'
    rw [h4, Multiset.sum_map_mul_left, p2N_zero_log N K hK h]
    generalize ((p2N_zeros N K).map fun r ↦
      Real.log (1 - exAH_fold r / Real.cosh h ^ 2)).sum = s
    field_simp
    ring
  simp only [hterm] at h2
  rw [hval] at h2
  exact h2

/-- `C_n^{(d)}(𝐲) η^n/n = ½ m_n w^n/n` with `m_n = 2 C_n^{(d)}(𝐲)/4^n`, `w = 4η`. -/
theorem p2N_term {d : ℕ} (K : Fin d → ℝ) (h : ℝ) (n : ℕ) :
    p2N_ev (p2N_y K) (p2N_C d n) / n * p2N_eta h ^ n =
      1 / 2 * (2 * p2N_ev (p2N_y K) (p2N_C d n) / 4 ^ n / n * (1 / Real.cosh h ^ 2) ^ n) := by
  rw [← p2N_four_eta, mul_pow]
  field_simp

/-- The truncation `ψ_{dD,M}` in terms of `Σ K_i` and the moments. -/
theorem p2N_psiN_eq {d : ℕ} (M : ℕ) (K : Fin d → ℝ) (h : ℝ) :
    p2N_psiN M K h = Real.log (2 * Real.cosh h) + ∑ i, K i -
      1 / 2 * ∑ n ∈ Finset.Icc 1 M,
        2 * p2N_ev (p2N_y K) (p2N_C d n) / 4 ^ n / n * (1 / Real.cosh h ^ 2) ^ n := by
  rw [p2N_psiN, ← (p2N_log_terms K h).1, Finset.mul_sum, Finset.sum_congr rfl fun n _ ↦
    p2N_term K h n]
  ring

/-- `ψ_{dD,M} - V⁻¹ log Z_V` on a torus with sides at least `2M`. -/
theorem p2N_finite_tail {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (h : ℝ) (M : ℕ) (hM : 1 ≤ M) (hN : ∀ i, 2 * M ≤ N i) :
    0 ≤ p2N_psiN M K h - p2N_psiT N K h ∧
      p2N_psiN M K h - p2N_psiT N K h ≤ (1 / Real.cosh h ^ 2) ^ (M + 1) / Real.sqrt M := by
  obtain ⟨hw0, hw1⟩ := p2E_sech_sq_mem h
  have h1 := p2N_tail (p2N_mom N K) (fun n ↦ (p2N_moment_bound N K hK n).1)
    (fun n ↦ (p2N_moment_bound N K hK n).2) _ hw0.le hw1 M hM _ (p2N_log_series N K hK h)
  have h2 : p2N_psiN M K h - p2N_psiT N K h =
      1 / 2 * (2 * (Real.log (2 * Real.cosh h) + ∑ i, K i - p2N_psiT N K h) -
        ∑ n ∈ Finset.Icc 1 M, p2N_mom N K n / n * (1 / Real.cosh h ^ 2) ^ n) := by
    have h3 : ∑ n ∈ Finset.Icc 1 M, p2N_mom N K n / n * (1 / Real.cosh h ^ 2) ^ n =
        ∑ n ∈ Finset.Icc 1 M,
          2 * p2N_ev (p2N_y K) (p2N_C d n) / 4 ^ n / n * (1 / Real.cosh h ^ 2) ^ n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.1 hn
      rw [p2N_mom_stable N K hK n hn1 fun i ↦ by have := hN i; omega]
    rw [h3, p2N_psiN_eq]
    ring
  rw [h2]
  exact h1

/-- The limiting moments, with `m_0 = 1`. -/
noncomputable def p2N_mlim {d : ℕ} (K : Fin d → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else 2 * p2N_ev (p2N_y K) (p2N_C d n) / 4 ^ n

/-- `0 ≤ m_n ≤ 1/√(n+1)` for every `n`. -/
theorem p2N_mlim_bound {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (n : ℕ) :
    0 ≤ p2N_mlim K n ∧ p2N_mlim K n ≤ 1 / Real.sqrt (n + 1) := by
  unfold p2N_mlim
  split_ifs with hn
  · rw [hn]
    norm_num
  · exact p2N_moment_limit_bound K hK n (by omega)

/-- `Σ_{n ≥ 1} m_n w^n/n` converges at `0 ≤ w ≤ 1`. -/
theorem p2N_mlim_summable {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (w : ℝ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) :
    Summable fun n : ℕ ↦ p2N_mlim K (n + 1) / ((n : ℝ) + 1) * w ^ (n + 1) := by
  obtain ⟨-, h2, -⟩ := p2F_tail_chain (p2N_mlim K) (fun n ↦ (p2N_mlim_bound K hK n).1)
    (fun n ↦ (p2N_mlim_bound K hK n).2) w hw0 hw1 1 le_rfl
  refine (summable_nat_add_iff 1).1 (h2.congr fun n ↦ ?_)
  push_cast
  rfl

/-- The value of the limiting pressure, as a series in `w = 1/cosh² h`. -/
noncomputable def p2N_lim {d : ℕ} (K : Fin d → ℝ) (h : ℝ) : ℝ :=
  Real.log (2 * Real.cosh h) + ∑ i, K i -
    1 / 2 * ∑' n : ℕ, p2N_mlim K (n + 1) / ((n : ℝ) + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1)

/-- `ψ_{dD,M}` minus the limiting value. -/
theorem p2N_limit_tail {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) (M : ℕ)
    (hM : 1 ≤ M) :
    0 ≤ p2N_psiN M K h - p2N_lim K h ∧
      p2N_psiN M K h - p2N_lim K h ≤ (1 / Real.cosh h ^ 2) ^ (M + 1) / Real.sqrt M := by
  obtain ⟨hw0, hw1⟩ := p2E_sech_sq_mem h
  have h1 := p2N_tail (p2N_mlim K) (fun n ↦ (p2N_mlim_bound K hK n).1)
    (fun n ↦ (p2N_mlim_bound K hK n).2) _ hw0.le hw1 M hM _
    (p2N_mlim_summable K hK _ hw0.le hw1).hasSum
  have h3 : ∑ n ∈ Finset.Icc 1 M, p2N_mlim K n / n * (1 / Real.cosh h ^ 2) ^ n =
      ∑ n ∈ Finset.Icc 1 M,
        2 * p2N_ev (p2N_y K) (p2N_C d n) / 4 ^ n / n * (1 / Real.cosh h ^ 2) ^ n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by have := Finset.mem_Icc.1 hn; omega
    simp only [p2N_mlim, hn0, ↓reduceIte]
  have h2 : p2N_psiN M K h - p2N_lim K h = 1 / 2 * ((∑' n : ℕ, p2N_mlim K (n + 1) /
      ((n : ℝ) + 1) * (1 / Real.cosh h ^ 2) ^ (n + 1)) -
        ∑ n ∈ Finset.Icc 1 M, p2N_mlim K n / n * (1 / Real.cosh h ^ 2) ^ n) := by
    rw [h3, p2N_psiN_eq, p2N_lim]
    ring
  rw [h2]
  exact h1

/-- On a torus with sides at least `2M` the finite-volume pressure is within `1/√M` of its limit. -/
theorem p2N_psiT_sub_lim {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (h : ℝ) (M : ℕ) (hM : 1 ≤ M) (hN : ∀ i, 2 * M ≤ N i) :
    |p2N_psiT N K h - p2N_lim K h| ≤ 1 / Real.sqrt M := by
  obtain ⟨hw0, hw1⟩ := p2E_sech_sq_mem h
  obtain ⟨h1, h2⟩ := p2N_finite_tail N K hK h M hM hN
  obtain ⟨h3, h4⟩ := p2N_limit_tail K hK h M hM
  have h5 : (1 / Real.cosh h ^ 2) ^ (M + 1) / Real.sqrt M ≤ 1 / Real.sqrt M :=
    div_le_div_of_nonneg_right (pow_le_one₀ hw0.le hw1) (Real.sqrt_nonneg _)
  rw [abs_le]
  constructor <;> linarith

/-- The representative in the box `∏ [0, L_i)` of a point of the torus. -/
def p2N_rep {d : ℕ} (L : Fin d → ℕ) [∀ i, NeZero (L i)] : p2A_TorusSite L ↪ (Fin d → ℤ) where
  toFun x i := ((x i).val : ℤ)
  inj' x y h := by
    funext i
    have h1 : ((x i).val : ℤ) = ((y i).val : ℤ) := congrFun h i
    exact ZMod.val_injective (L i) (Int.ofNat_injective h1)

/-- The representatives are the points of the box. -/
theorem p2N_box_eq_map {d : ℕ} (L : Fin d → ℕ) [∀ i, NeZero (L i)] :
    p2N_box L = Finset.univ.map (p2N_rep L) := by
  ext x
  rw [p2N_box, Fintype.mem_piFinset, Finset.mem_map]
  constructor
  · intro hx
    refine ⟨fun i ↦ ((x i).toNat : ZMod (L i)), Finset.mem_univ _, ?_⟩
    funext i
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 (hx i)
    change (((((x i).toNat : ℕ) : ZMod (L i))).val : ℤ) = x i
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  · rintro ⟨z, -, rfl⟩ i
    change ((z i).val : ℤ) ∈ _
    rw [Finset.mem_Ico]
    have := ZMod.val_lt (z i)
    omega

/-- If the bond `(x, i)` does not leave the box, its second end represents `x + e_i`. -/
theorem p2N_rep_add {d : ℕ} (L : Fin d → ℕ) [∀ i, NeZero (L i)] (x : p2A_TorusSite L) (i : Fin d)
    (h : p2N_rep L x + p2N_lu d i ∈ p2N_box L) :
    p2N_rep L x + p2N_lu d i = p2N_rep L (x + p2N_tu L i) := by
  rw [p2N_box, Fintype.mem_piFinset] at h
  funext j
  have h1 := h j
  rw [Finset.mem_Ico] at h1
  change ((x j).val : ℤ) + (Pi.single i 1 : Fin d → ℤ) j =
    (((x j + (Pi.single i 1 : p2A_TorusSite L) j : ZMod (L j))).val : ℤ)
  change _ ≤ ((x j).val : ℤ) + (Pi.single i 1 : Fin d → ℤ) j ∧
    ((x j).val : ℤ) + (Pi.single i 1 : Fin d → ℤ) j < _ at h1
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same] at h1 ⊢
    rw [Pi.single_eq_same]
    have h3 : (x j + 1 : ZMod (L j)) = (((x j).val + 1 : ℕ) : ZMod (L j)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    push_cast
    rfl
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, add_zero, add_zero]

/-- If the bond `(x, i)` leaves the box, `x` lies in the last layer in direction `i`. -/
theorem p2N_rep_not_mem {d : ℕ} (L : Fin d → ℕ) [∀ i, NeZero (L i)] (x : p2A_TorusSite L)
    (i : Fin d) (h : p2N_rep L x + p2N_lu d i ∉ p2N_box L) :
    x i = ((L i - 1 : ℕ) : ZMod (L i)) := by
  by_contra hne
  apply h
  rw [p2N_box, Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Ico]
  change _ ≤ ((x j).val : ℤ) + (Pi.single i 1 : Fin d → ℤ) j ∧
    ((x j).val : ℤ) + (Pi.single i 1 : Fin d → ℤ) j < _
  have h1 := ZMod.val_lt (x j)
  rcases eq_or_ne j i with rfl | hj
  · rw [Pi.single_eq_same]
    have h2 : (x j).val ≠ L j - 1 := fun h3 ↦ hne (by rw [← h3, ZMod.natCast_zmod_val])
    omega
  · rw [Pi.single_eq_of_ne hj]
    omega

/-- The number of points of a layer `x_i = c` of the torus, times `L_i`, is the volume. -/
theorem p2N_card_layer {d : ℕ} (L : Fin d → ℕ) [∀ i, NeZero (L i)] (i : Fin d) (c : ZMod (L i)) :
    L i * (Finset.univ.filter fun x : p2A_TorusSite L ↦ x i = c).card = ∏ j, L j := by
  have h := Fintype.card_filter_piFinset_eq_of_mem (fun j ↦ (Finset.univ : Finset (ZMod (L j)))) i
    (Finset.mem_univ c)
  rw [Fintype.piFinset_univ] at h
  rw [h, ← Finset.mul_prod_erase Finset.univ L (Finset.mem_univ i)]
  refine congrArg (L i * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
  rw [Finset.card_univ, ZMod.card]

/-- The free partition function of the box `∏ [0, L_i)` as a sum over the configurations of the
torus, with the bonds leaving the box removed. -/
theorem p2N_ZF_box {d : ℕ} (L : Fin d → ℕ) [∀ i, NeZero (L i)] (K : Fin d → ℝ) (h : ℝ) :
    p2N_ZF (p2N_box L) K h = ∑ S : Finset (p2A_TorusSite L), Real.exp
      (∑ b ∈ Finset.univ.filter (fun b : p2A_TorusSite L × Fin d ↦
          p2N_rep L b.1 + p2N_lu d b.2 ∈ p2N_box L),
          K b.2 * (spin S b.1 * spin S (b.1 + p2N_tu L b.2)) +
        h * ∑ x : p2A_TorusSite L, spin S x) := by
  have hsp : ∀ (S : Finset (p2A_TorusSite L)) (x : p2A_TorusSite L),
      spin (S.map (p2N_rep L)) (p2N_rep L x) = spin S x := fun S x ↦ by
    rw [spin, spin]
    simp only [Finset.mem_map' (p2N_rep L)]
  rw [p2N_ZF]
  symm
  refine Finset.sum_bij (fun S _ ↦ S.map (p2N_rep L)) ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_powerset, p2N_box_eq_map]
    exact Finset.map_subset_map.2 (Finset.subset_univ S)
  · intro S _ T _ hST
    exact Finset.map_injective _ hST
  · intro T hT
    rw [Finset.mem_powerset, p2N_box_eq_map, Finset.subset_map_iff] at hT
    obtain ⟨S, -, hS⟩ := hT
    exact ⟨S, Finset.mem_univ _, hS.symm⟩
  · intro S _
    refine congrArg Real.exp (congrArg₂ (· + ·) ?_ ?_)
    · refine Finset.sum_bij (fun b _ ↦ (p2N_rep L b.1, b.2)) ?_ ?_ ?_ ?_
      · intro b hb
        rw [p2A_latBonds, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨?_, Finset.mem_univ _⟩, (Finset.mem_filter.1 hb).2⟩
        rw [p2N_box_eq_map]
        exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
      · intro b _ b' _ hbb
        exact Prod.ext ((p2N_rep L).injective (congrArg Prod.fst hbb))
          (congrArg (Prod.snd (α := Fin d → ℤ)) hbb)
      · intro b hb
        rw [p2A_latBonds, Finset.mem_filter, Finset.mem_product] at hb
        have h1 := hb.1.1
        rw [p2N_box_eq_map, Finset.mem_map] at h1
        obtain ⟨x, -, hx⟩ := h1
        refine ⟨(x, b.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Prod.ext hx rfl⟩
        change p2N_rep L x + _ ∈ _
        rw [hx]
        exact hb.2
      · intro b hb
        change _ = K b.2 * (spin (S.map (p2N_rep L)) (p2N_rep L b.1) *
          spin (S.map (p2N_rep L)) (p2N_rep L b.1 + p2N_lu d b.2))
        rw [p2N_rep_add L b.1 b.2 (Finset.mem_filter.1 hb).2, hsp, hsp]
    · rw [p2N_box_eq_map, Finset.sum_map]
      exact congrArg (h * ·) (Finset.sum_congr rfl fun x _ ↦ (hsp S x).symm)

/-- **Free box versus torus.** `|log Z_torus - log Z_free| ≤ Σ_i |K_i| V/L_i` for the box with sides
`L_i`, for all real couplings and fields. -/
theorem p2N_torus_sub_free {d : ℕ} (L : Fin d → ℕ) [∀ i, NeZero (L i)] (K : Fin d → ℝ) (h : ℝ) :
    |Real.log (p2N_ZT L K h) - Real.log (p2N_ZF (p2N_box L) K h)| ≤
      ((∏ i, L i : ℕ) : ℝ) * ∑ i, |K i| / L i := by
  rw [p2N_ZF_box, p2N_ZT]
  refine abs_log_sum_exp_sub_log_sum_exp_le ⟨∅, Finset.mem_univ _⟩ fun S _ ↦ ?_
  have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (p2A_TorusSite L × Fin d))
    (fun b ↦ p2N_rep L b.1 + p2N_lu d b.2 ∈ p2N_box L)
    (fun b ↦ K b.2 * (spin S b.1 * spin S (b.1 + p2N_tu L b.2)))
  rw [← h1, add_sub_add_right_eq_sub, add_sub_cancel_left]
  have hs : ∀ x : p2A_TorusSite L, |spin S x| = 1 := fun x ↦ by
    unfold spin
    split_ifs <;> simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ b : p2A_TorusSite L × Fin d,
      |K b.2 * (spin S b.1 * spin S (b.1 + p2N_tu L b.2))| = |K b.2| := fun b ↦ by
    rw [abs_mul, abs_mul, hs, hs, mul_one, mul_one]
  rw [Finset.sum_congr rfl fun b _ ↦ h2 b, Finset.sum_filter, Fintype.sum_prod_type_right,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change ∑ x, (if ¬(p2N_rep L x + p2N_lu d i ∈ p2N_box L) then |K i| else 0) ≤ _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hLi : (0 : ℝ) < L i := Nat.cast_pos.2 (NeZero.pos (L i))
  have h3 : ((Finset.univ.filter fun x : p2A_TorusSite L ↦
      ¬(p2N_rep L x + p2N_lu d i ∈ p2N_box L)).card : ℝ) * L i ≤ ((∏ i, L i : ℕ) : ℝ) := by
    rw [← p2N_card_layer L i ((L i - 1 : ℕ) : ZMod (L i)), Nat.cast_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_le_card ?_)) hLi.le
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, p2N_rep_not_mem L x i hx.2⟩
  rw [mul_div_assoc', le_div_iff₀ hLi]
  calc _ = ((Finset.univ.filter fun x : p2A_TorusSite L ↦
      ¬(p2N_rep L x + p2N_lu d i ∈ p2N_box L)).card : ℝ) * L i * |K i| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

/-- All coordinates tend to infinity along `atTop` on `Fin d → ℕ`. -/
theorem p2N_eventually_ge {d : ℕ} (M : ℕ) : ∀ᶠ L : Fin d → ℕ in atTop, ∀ i, M ≤ L i :=
  (eventually_ge_atTop (fun _ : Fin d ↦ M)).mono fun _ hL i ↦ hL i

/-- `1/√M` is eventually smaller than any `ε > 0`. -/
theorem p2N_exists_sqrt (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, 1 ≤ M ∧ 1 / Real.sqrt M < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε ^ 2)
  have h1 : 0 < 1 / ε ^ 2 := by positivity
  have hM0 : (0 : ℝ) < M := h1.trans hM
  refine ⟨M, Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hM0), ?_⟩
  rw [div_lt_iff₀ (Real.sqrt_pos.2 hM0)]
  have h2 : 1 / ε < Real.sqrt M := by
    rw [Real.lt_sqrt (by positivity), div_pow, one_pow]
    exact hM
  rw [div_lt_iff₀ hε] at h2
  linarith

/-- The free-box pressures converge to `p2N_lim`. -/
theorem p2N_free_tendsto {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    Tendsto (fun L : Fin d → ℕ ↦
      Real.log (p2N_ZF (p2N_box L) K h) / ((∏ i, L i : ℕ) : ℝ)) atTop (𝓝 (p2N_lim K h)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM1, hM2⟩ := p2N_exists_sqrt (ε / 2) (by positivity)
  have hC : 0 ≤ ∑ i, |K i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨R, hR⟩ := exists_nat_gt ((∑ i, |K i|) / (ε / 2))
  filter_upwards [p2N_eventually_ge (d := d) (2 * M + R + 1)] with L hL
  have : ∀ i, NeZero (L i) := fun i ↦ ⟨by have := hL i; omega⟩
  have hV := p2N_vol_real L
  have h1 := p2N_psiT_sub_lim L K hK h M hM1 fun i ↦ by have := hL i; omega
  have h2 := p2N_torus_sub_free L K h
  have h3 : |p2N_psiT L K h - Real.log (p2N_ZF (p2N_box L) K h) / ((∏ i, L i : ℕ) : ℝ)| ≤
      ∑ i, |K i| / L i := by
    rw [p2N_psiT, ← sub_div, abs_div, abs_of_pos hV, div_le_iff₀ hV, mul_comm]
    exact h2
  have hR0 : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR
  have h4 : ∑ i, |K i| / (L i : ℝ) ≤ (∑ i, |K i|) / R := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (abs_nonneg _) hR0 ?_
    have := hL i
    exact_mod_cast (by omega : R ≤ L i)
  have h5 : (∑ i, |K i|) / R < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hR
    rw [div_lt_iff₀ hR0]
    linarith
  rw [Real.dist_eq]
  have h6 := abs_le.1 h1
  have h7 := abs_le.1 h3
  rw [abs_lt]
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

/-- The pressure is the limiting value. -/
theorem p2N_psi_eq_lim {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    p2N_psi K h = p2N_lim K h :=
  (p2N_free_tendsto K hK h).limUnder_eq

/-- For `K_i ≥ 0` and every real `h` the limit defining `ψ_{dD}(𝐊, h)` exists: free boxes with all
sides tending to infinity. -/
theorem p2N_psi_tendsto {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    Tendsto (fun L : Fin d → ℕ ↦
      Real.log (p2N_ZF (p2N_box L) K h) / ((∏ i, L i : ℕ) : ℝ)) atTop (𝓝 (p2N_psi K h)) := by
  rw [p2N_psi_eq_lim K hK h]
  exact p2N_free_tendsto K hK h

/-- For `K_i ≥ 0` and every real `h` the pressures of the tori with side lengths `L_i + 1` tend to
`ψ_{dD}(𝐊, h)` when all sides tend to infinity. -/
theorem p2N_psiT_tendsto {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    Tendsto (fun L : Fin d → ℕ ↦ p2N_psiT (fun i ↦ L i + 1) K h) atTop
      (𝓝 (p2N_psi K h)) := by
  rw [p2N_psi_eq_lim K hK h, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM1, hM2⟩ := p2N_exists_sqrt ε hε
  filter_upwards [p2N_eventually_ge (d := d) (2 * M)] with L hL
  rw [Real.dist_eq]
  exact (p2N_psiT_sub_lim (fun i ↦ L i + 1) K hK h M hM1 fun i ↦ by
    have := hL i; omega).trans_lt hM2

/-- Finite volume: on a torus with all sides at least `2M` the truncated pressure `ψ_{dD,M}` exceeds
`V⁻¹ log Z_V` by at most `(4η)^{M+1}/√M`, uniformly in the couplings. -/
theorem p2N_finite_error {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (K : Fin d → ℝ)
    (hK : ∀ i, 0 ≤ K i) (h : ℝ) (M : ℕ) (hM : 1 ≤ M) (hN : ∀ i, 2 * M ≤ N i) :
    0 ≤ p2N_psiN M K h - p2N_psiT N K h ∧
      p2N_psiN M K h - p2N_psiT N K h ≤ (4 * p2N_eta h) ^ (M + 1) / Real.sqrt M := by
  rw [p2N_four_eta]
  exact p2N_finite_tail N K hK h M hM hN

/-- The series `Σ C_n η^n/n` (from `n = 0`) in terms of the moments. -/
theorem p2N_series_hasSum {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    HasSum (fun n : ℕ ↦ p2N_ev (p2N_y K) (p2N_C d n) / n * p2N_eta h ^ n)
      (1 / 2 * ∑' n : ℕ, p2N_mlim K (n + 1) / ((n : ℝ) + 1) *
        (1 / Real.cosh h ^ 2) ^ (n + 1)) := by
  obtain ⟨hw0, hw1⟩ := p2E_sech_sq_mem h
  have h1 := (p2N_mlim_summable K hK _ hw0.le hw1).hasSum.mul_left (1 / 2)
  rw [← hasSum_nat_add_iff' 1]
  have h0 : ∑ i ∈ Finset.range 1, p2N_ev (p2N_y K) (p2N_C d i) / (i : ℝ) * p2N_eta h ^ i = 0 := by
    rw [Finset.sum_range_one, Nat.cast_zero, div_zero, zero_mul]
  rw [h0, sub_zero]
  refine h1.congr_fun fun n ↦ ?_
  rw [p2N_term]
  simp only [p2N_mlim, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  push_cast
  rfl

/-- The terms of the series are nonnegative. -/
theorem p2N_ev_C_nonneg {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (n : ℕ) :
    0 ≤ p2N_ev (p2N_y K) (p2N_C d n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [p2N_C, p2D_fwd]
    simp
  · have h := (p2N_moment_limit_bound K hK n hn).1
    have h4 : (0 : ℝ) < 4 ^ n := by positivity
    rw [le_div_iff₀ h4, zero_mul] at h
    linarith

/-- **(eq:directional-pressure)** For `K_i ≥ 0` (`0 < y_i ≤ 1`) and every real `h`, with
`η = 1/(4 cosh² h) ∈ (0, 1/4]`:
`ψ_{dD}(𝐊, h) = log(2 cosh h) - ¼ log Y_d - 𝓕_d(η, 𝐲)`, the series being absolutely convergent, and
the truncation `ψ_{dD,M}` satisfies `0 ≤ ψ_{dD,M} - ψ_{dD} ≤ 1/√M` for every `M ≥ 1` (more precisely
`≤ (4η)^{M+1}/√M`). -/
theorem p2N_directional_pressure {d : ℕ} (K : Fin d → ℝ) (hK : ∀ i, 0 ≤ K i) (h : ℝ) :
    (Summable fun n : ℕ ↦ |p2N_ev (p2N_y K) (p2N_C d n) / n * p2N_eta h ^ n|) ∧
    p2N_psi K h = Real.log (2 * Real.cosh h) - 1 / 4 * Real.log (∏ i, p2N_y K i) -
      ∑' n : ℕ, p2N_ev (p2N_y K) (p2N_C d n) / n * p2N_eta h ^ n ∧
    ∀ M : ℕ, 1 ≤ M → 0 ≤ p2N_psiN M K h - p2N_psi K h ∧
      p2N_psiN M K h - p2N_psi K h ≤ (4 * p2N_eta h) ^ (M + 1) / Real.sqrt M ∧
      p2N_psiN M K h - p2N_psi K h ≤ 1 / Real.sqrt M := by
  obtain ⟨hw0, hw1⟩ := p2E_sech_sq_mem h
  have h1 := p2N_series_hasSum K hK h
  have h2 : p2N_psi K h = p2N_lim K h := p2N_psi_eq_lim K hK h
  refine ⟨?_, ?_, fun M hM ↦ ?_⟩
  · exact h1.summable.abs
  · rw [h2, h1.tsum_eq, p2N_lim, ← (p2N_log_terms K h).1]
    ring
  · obtain ⟨h3, h4⟩ := p2N_limit_tail K hK h M hM
    rw [h2, p2N_four_eta]
    exact ⟨h3, h4, h4.trans (div_le_div_of_nonneg_right (pow_le_one₀ hw0.le hw1)
      (Real.sqrt_nonneg _))⟩

/-! ### Convergence of the series (part of G.34) -/

/-- `C_0^{(d)} = 0` by the convention of the transform. -/
theorem p2N_C_zero (d : ℕ) : p2N_C d 0 = 0 := by
  rw [p2N_C, p2D_fwd]
  simp

/-- Every point `𝐲 ∈ (0, 1]^d` is `e^{-4𝐊}` with `K_i ≥ 0`. -/
theorem p2N_exists_K {d : ℕ} (y : Fin d → ℝ) (hy : ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ K : Fin d → ℝ, (∀ i, 0 ≤ K i) ∧ p2N_y K = y := by
  refine ⟨fun i ↦ -Real.log (y i) / 4, fun i ↦ ?_, funext fun i ↦ ?_⟩
  · have := Real.log_nonpos (hy i).1.le (hy i).2
    linarith
  · rw [p2N_y, show -4 * (-Real.log (y i) / 4) = Real.log (y i) by ring,
      Real.exp_log (hy i).1]

/-- `0 ≤ C_n^{(d)}(𝐲) ≤ 4^n/2` for `0 < y_i ≤ 1`. -/
theorem p2N_ev_C_bound {d : ℕ} (y : Fin d → ℝ) (hy : ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ p2N_ev y (p2N_C d n) ∧ p2N_ev y (p2N_C d n) ≤ 4 ^ n / 2 := by
  obtain ⟨K, hK, rfl⟩ := p2N_exists_K y hy
  refine ⟨p2N_ev_C_nonneg K hK n, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [p2N_C_zero]
    simp
  · have h := (p2N_moment_limit_bound K hK n hn).2
    have h1 : 1 / Real.sqrt ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.2 (by positivity)), Real.one_le_sqrt]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h2 := h.trans h1
    rw [div_le_one (by positivity)] at h2
    linarith

/-- (Appendix G l.270-273) For `0 < y_i ≤ 1` the series `𝓕_d(η, 𝐲)` and `𝓑_d(η, 𝐲)` converge
absolutely for complex `|η| < 1/4`, "since `C_n^{(d)} = 4^n m_n/2`", they are analytic there and
`𝓑_d = η ∂_η 𝓕_d`; and "at `η = 1/4` the bound on `m_n/n` still makes the series for `𝓕_d`
summable". (No claim is made for `𝓑_d` at `η = 1/4`.) -/
theorem p2N_series_analytic {d : ℕ} (y : Fin d → ℝ) (hy : ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1) :
    (∀ η : ℂ, ‖η‖ < 1 / 4 →
      (Summable fun n : ℕ ↦ ‖((p2N_ev y (p2N_C d n) : ℝ) : ℂ) / n * η ^ n‖) ∧
      (Summable fun n : ℕ ↦ ‖((p2N_ev y (p2N_C d n) : ℝ) : ℂ) * η ^ n‖) ∧
      η * deriv (p2N_Fan y) η = p2N_Ban y η) ∧
    AnalyticOnNhd ℂ (p2N_Fan y) (Metric.ball 0 (1 / 4)) ∧
    AnalyticOnNhd ℂ (p2N_Ban y) (Metric.ball 0 (1 / 4)) ∧
    Summable fun n : ℕ ↦ |p2N_ev y (p2N_C d n) / n * (1 / 4) ^ n| := by
  have hb : ∀ (n : ℕ) (η : ℂ), ‖((p2N_ev y (p2N_C d n) : ℝ) : ℂ) * η ^ n‖ ≤
      1 / 2 * (4 * ‖η‖) ^ n := by
    intro n η
    obtain ⟨h1, h2⟩ := p2N_ev_C_bound y hy n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h1, mul_pow]
    calc _ ≤ 4 ^ n / 2 * ‖η‖ ^ n := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  have hb' : ∀ (n : ℕ) (η : ℂ), ‖((p2N_ev y (p2N_C d n) : ℝ) : ℂ) / n * η ^ n‖ ≤
      1 / 2 * (4 * ‖η‖) ^ n := by
    intro n η
    refine le_trans ?_ (hb n η)
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, div_zero]
      exact norm_nonneg _
    · exact div_le_self (norm_nonneg _) (by exact_mod_cast hn)
  have hgeom : ∀ r : ℝ, 0 ≤ r → r < 1 / 4 → Summable fun n : ℕ ↦ 1 / 2 * (4 * r) ^ n :=
    fun r hr0 hr ↦ (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left _
  have hterm : ∀ (c : ℕ → ℂ) (n : ℕ) (U : Set ℂ), DifferentiableOn ℂ (fun η ↦ c n * η ^ n) U :=
    fun c n U ↦ ((differentiable_id.pow n).const_mul (c n)).differentiableOn
  have hmono : ∀ (r : ℝ) (n : ℕ) (w : ℂ), w ∈ Metric.ball (0 : ℂ) r →
      1 / 2 * (4 * ‖w‖) ^ n ≤ 1 / 2 * (4 * r) ^ n := by
    intro r n w hw
    rw [mem_ball_zero_iff] at hw
    gcongr
  refine ⟨fun η hη ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hb' n η)
      (hgeom _ (norm_nonneg _) hη)
  · exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hb n η)
      (hgeom _ (norm_nonneg _) hη)
  · obtain ⟨r, hr1, hr2⟩ := exists_between hη
    have h1 := Complex.hasSum_deriv_of_summable_norm (z := η)
      (hgeom r ((norm_nonneg _).trans hr1.le) hr2)
      (fun n ↦ hterm (fun n ↦ ((p2N_ev y (p2N_C d n) : ℝ) : ℂ) / n) n _) Metric.isOpen_ball
      (fun n w hw ↦ (hb' n w).trans (hmono r n w hw)) (by rwa [mem_ball_zero_iff])
    have h2 := h1.mul_left η
    rw [p2N_Ban]
    refine (h2.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_))
    rw [deriv_const_mul_field, deriv_pow_field]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [p2N_C_zero]
      simp
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      field_simp
      ring
  · intro η hη
    rw [mem_ball_zero_iff] at hη
    obtain ⟨r, hr1, hr2⟩ := exists_between hη
    have h1 := Complex.differentiableOn_tsum_of_summable_norm
      (hgeom r ((norm_nonneg _).trans hr1.le) hr2)
      (fun n ↦ hterm (fun n ↦ ((p2N_ev y (p2N_C d n) : ℝ) : ℂ) / n) n _) Metric.isOpen_ball
      (fun n w hw ↦ (hb' n w).trans (hmono r n w hw))
    exact h1.analyticAt (Metric.isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff]))
  · intro η hη
    rw [mem_ball_zero_iff] at hη
    obtain ⟨r, hr1, hr2⟩ := exists_between hη
    have h1 := Complex.differentiableOn_tsum_of_summable_norm
      (hgeom r ((norm_nonneg _).trans hr1.le) hr2)
      (fun n ↦ hterm (fun n ↦ ((p2N_ev y (p2N_C d n) : ℝ) : ℂ)) n _) Metric.isOpen_ball
      (fun n w hw ↦ (hb n w).trans (hmono r n w hw))
    exact h1.analyticAt (Metric.isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff]))
  · obtain ⟨K, hK, rfl⟩ := p2N_exists_K y hy
    have h1 := (p2N_directional_pressure K hK 0).1
    have h2 : p2N_eta 0 = 1 / 4 := by rw [p2N_eta, Real.cosh_zero]; norm_num
    rw [h2] at h1
    exact h1

/-- The numbers `C_n^{(d)}(𝐲)/n` and `C_n^{(d)}(𝐲)` of the convergent series are the coefficients of
the formal series `𝓕_d` and `𝓑_d = η ∂_η 𝓕_d` at `𝐲`. -/
theorem p2N_F_coeff (d n : ℕ) :
    (∀ {A : Type*} [Field A] [CharZero A] [Algebra ℚ A] (y : Fin d → A),
      MvPolynomial.aeval y (PowerSeries.coeff n (p2N_F d)) = p2N_ev y (p2N_C d n) / n) ∧
      PowerSeries.coeff n (p2N_B d) = p2N_toQ d (p2N_C d n) ∧ p2N_C d 0 = 0 := by
  refine ⟨fun {A} _ _ _ y ↦ ?_, ?_, p2N_C_zero d⟩
  · rw [p2N_F, PowerSeries.coeff_mk]
    split_ifs with hn
    · rw [hn, map_zero, Nat.cast_zero, div_zero]
    · rw [map_smul, p2N_aeval_toQ, Algebra.smul_def, map_inv₀, map_natCast, div_eq_inv_mul]
  · rw [p2N_B]
    cases n with
    | zero => rw [PowerSeries.coeff_zero_X_mul, p2N_C_zero, map_zero]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, p2N_F, PowerSeries.coeff_mk]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h1 : ((k : MvPolynomial (Fin d) ℚ) + 1) = MvPolynomial.C ((k + 1 : ℕ) : ℚ) := by
        rw [map_natCast, Nat.cast_add, Nat.cast_one]
      rw [h1, mul_comm, ← MvPolynomial.smul_eq_C_mul, smul_smul,
        mul_inv_cancel₀ (by positivity), one_smul]

/-! ### The isotropic diagonal (G.14, G.22) -/

/-- On the diagonal the torus polynomial is the library's `exAH_Q L`. -/
theorem p2N_QT_diagonal (L : ℕ) [NeZero L] :
    p2N_QT (fun _ : Fin 3 ↦ L) (X : (ℤ[X])[X]) (fun _ ↦ C X) = exAH_Q L := by
  rw [p2N_QT, p2N_Q, exAH_Q, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : ∑ i, p2N_ei (p2N_tu fun _ : Fin 3 ↦ L) S i = (exAH_torusBonds L S).card := by
    rw [exAH_torusBonds, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [p2N_ei, Finset.card_filter]
    rfl
  have h2 : ∑ i, p2N_pi (p2N_tu fun _ : Fin 3 ↦ L) S i =
      3 * S.card - (exAH_torusBonds L S).card := by
    have h3 : ∑ i, (p2N_pi (p2N_tu fun _ : Fin 3 ↦ L) S i +
        p2N_ei (p2N_tu fun _ : Fin 3 ↦ L) S i) = 3 * S.card := by
      rw [Finset.sum_congr rfl fun i _ ↦ p2N_pi_add_ei _ S i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, h1] at h3
    omega
  rw [Finset.prod_pow_eq_pow_sum, h2, ← map_pow, mul_comm, C_mul_X_pow_eq_monomial]

/-- On the diagonal `y_1 = y_2 = y_3 = y` the polynomial `G_m^{(3)}` is the isotropic `G_m(y)`. -/
theorem p2N_G_diagonal (m : ℕ) (hm : 1 ≤ m) :
    p2N_ev (fun _ : Fin 3 ↦ (X : ℤ[X])) (p2N_G 3 m) = exAE_q m := by
  have h1 := (p2N_G_spec (fun _ : Fin 3 ↦ 2 * m + 1) m hm (fun _ ↦ by omega) 0).2.2.2
  have h2 := congrArg (MvPolynomial.aeval fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom h1
  rw [← p2B_H_map _ _ (p2N_QTX_coeff_zero _), p2N_QTX_map, map_neg, map_mul, map_natCast] at h2
  have h3 : (fun i : Fin 3 ↦ C ((MvPolynomial.aeval fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom
      (MvPolynomial.X i))) = fun _ ↦ (C X : (ℤ[X])[X]) :=
    funext fun i ↦ congrArg C (MvPolynomial.aeval_X (R := ℤ) (fun _ : Fin 3 ↦ (X : ℤ[X])) i)
  rw [h3, p2N_QT_diagonal, p2B_H_torus _ m hm (by omega)] at h2
  have h4 : ((∏ _i : Fin 3, (2 * m + 1) : ℕ) : ℤ[X]) = ((2 * m + 1 : ℕ) : ℤ[X]) ^ 3 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  rw [h4, neg_inj] at h2
  exact (mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.2 (by omega))) h2).symm

/-- On the diagonal `C_n^{(3)}` is the isotropic `C_n(y)`. -/
theorem p2N_C_diagonal (n : ℕ) :
    p2N_ev (fun _ : Fin 3 ↦ (X : ℤ[X])) (p2N_C 3 n) = exAE_C n := by
  rw [p2N_C, exAE_C, p2D_fwd, p2N_ev, map_add, map_natCast, map_sum]
  simp only [map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_mul, map_natCast]
  exact congrArg _ (p2N_G_diagonal m (Finset.mem_Icc.1 hm).1)

/-- (Appendix G l.125-129) `C_n^{(3)}(y, y, y) = (1 - y)^n B_n(y)`, `n ≥ 1`. -/
theorem p2N_diagonal (n : ℕ) (hn : 1 ≤ n) :
    p2N_ev (fun _ : Fin 3 ↦ (X : ℤ[X])) (p2N_C 3 n) = (1 - X) ^ n * exAE_B n := by
  rw [p2N_C_diagonal]
  exact (exAE_main_J36 n hn).2.1

/-- The value on the diagonal over `ℚ[y]`. -/
theorem p2N_C_diagonal_rat (n : ℕ) :
    MvPolynomial.aeval (fun _ : Fin 3 ↦ (X : ℚ[X])) (p2N_toQ 3 (p2N_C 3 n)) =
      (exAE_C n).map (Int.castRingHom ℚ) := by
  rw [← p2N_C_diagonal, p2N_aeval_toQ]
  have h : (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ (X : ℚ[X])).toRingHom =
      (mapRingHom (Int.castRingHom ℚ)).comp
        (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
    · simp
    · simp
  exact congrFun (congrArg DFunLike.coe h) (p2N_C 3 n)

/-- (Appendix G l.176-179), with `ξ = (1 - y) η` (l.128): as identities of formal series in `η` over
`ℚ[y]`, `𝓕_3(η, y, y, y) = 𝓕((1 - y)η, y)` and `𝓑_3(η, y, y, y) = 𝓑((1 - y)η, y)`, where
`𝓕(ξ, y) = Σ B_n(y) ξ^n/n` and `𝓑(ξ, y) = Σ B_n(y) ξ^n` are the isotropic series. -/
theorem p2N_diagonal_series :
    PowerSeries.map (MvPolynomial.aeval (fun _ : Fin 3 ↦ (X : ℚ[X]))).toRingHom (p2N_F 3) =
        PowerSeries.rescale (1 - X : ℚ[X]) p2C_Fser ∧
      PowerSeries.map (MvPolynomial.aeval (fun _ : Fin 3 ↦ (X : ℚ[X]))).toRingHom (p2N_B 3) =
        PowerSeries.rescale (1 - X : ℚ[X]) p2C_Bser := by
  have key : ∀ n : ℕ, n ≠ 0 → (exAE_C n).map (Int.castRingHom ℚ) =
      (1 - X : ℚ[X]) ^ n * (exAE_B n).map (Int.castRingHom ℚ) := by
    intro n hn
    rw [(exAE_main_J36 n (by omega)).2.1, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  constructor
  · ext1 n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, p2N_F, p2C_Fser, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    split_ifs with hn
    · rw [map_zero, mul_zero]
    · refine (map_smul (MvPolynomial.aeval fun _ : Fin 3 ↦ (X : ℚ[X])) _ _).trans ?_
      rw [p2N_C_diagonal_rat, key n hn, mul_smul_comm]
  · ext1 n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, (p2N_F_coeff.{0} 3 n).2.1, p2C_Bser,
      PowerSeries.coeff_mk]
    refine (p2N_C_diagonal_rat n).trans ?_
    split_ifs with hn
    · have h0 : exAE_C 0 = 0 := by
        rw [← p2N_C_diagonal, p2N_C_zero]
        exact map_zero _
      rw [hn, h0, Polynomial.map_zero, mul_zero]
    · exact key n hn

/-- The value on the diagonal at a real `y`. -/
theorem p2N_C_diagonal_real (y : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    p2N_ev (fun _ : Fin 3 ↦ y) (p2N_C 3 n) = (1 - y) ^ n * aeval y (exAE_B n) := by
  have h : (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ y).toRingHom =
      (aeval (R := ℤ) y).toRingHom.comp
        (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
    · simp
    · simp
  have h1 := congrFun (congrArg DFunLike.coe h) (p2N_C 3 n)
  refine h1.trans ?_
  change aeval y (p2N_ev (fun _ : Fin 3 ↦ (X : ℤ[X])) (p2N_C 3 n)) = _
  rw [p2N_diagonal n hn]
  simp

/-- (Appendix G l.179-180) "The pressure bound extends the identity for `𝓕_3` to `η = 1/4` for all
physical `y`": for `0 < y ≤ 1` and `0 ≤ η ≤ 1/4` both series converge absolutely and
`𝓕_3(η, y, y, y) = 𝓕((1 - y)η, y)`. -/
theorem p2N_diagonal_quarter (y : ℝ) (hy : y ∈ Set.Ioc (0 : ℝ) 1) (η : ℝ)
    (hη : η ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    (Summable fun n : ℕ ↦ |p2N_ev (fun _ : Fin 3 ↦ y) (p2N_C 3 n) / n * η ^ n|) ∧
      (Summable fun n : ℕ ↦ |aeval y (exAE_B (n + 1)) / (n + 1) * ((1 - y) * η) ^ (n + 1)|) ∧
      ∑' n : ℕ, p2N_ev (fun _ : Fin 3 ↦ y) (p2N_C 3 n) / n * η ^ n =
        ∑' n : ℕ, aeval y (exAE_B (n + 1)) / (n + 1) * ((1 - y) * η) ^ (n + 1) := by
  obtain ⟨hη0, hη1⟩ := hη
  have h1 : Summable fun n : ℕ ↦ |p2N_ev (fun _ : Fin 3 ↦ y) (p2N_C 3 n) / n * η ^ n| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (p2N_series_analytic (fun _ : Fin 3 ↦ y) fun _ ↦ hy).2.2.2
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hη0 n),
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη0 hη1 n) (abs_nonneg _)
  have h2 : ∀ n : ℕ, p2N_ev (fun _ : Fin 3 ↦ y) (p2N_C 3 (n + 1)) / ((n + 1 : ℕ) : ℝ) *
      η ^ (n + 1) = aeval y (exAE_B (n + 1)) / (n + 1) * ((1 - y) * η) ^ (n + 1) := by
    intro n
    rw [p2N_C_diagonal_real y (n + 1) (by omega), mul_pow]
    push_cast
    ring
  refine ⟨h1, ?_, ?_⟩
  · refine ((summable_nat_add_iff 1).2 h1).congr fun n ↦ ?_
    rw [h2]
  · rw [← Summable.sum_add_tsum_nat_add 1 (Summable.of_abs h1), Finset.sum_range_one,
      Nat.cast_zero, div_zero, zero_mul, zero_add]
    exact tsum_congr h2

end Ising3D
