import Ising.PaperII.MagneticField.Transforms.PhiStab

/-!
# Stage ExAI (first part): the arrays `h_{i,k}`, `a_{m,k}` and their integrality

`cubic_ising_onsager.tex`, equation `field:ht-coefficients` (tex l.779-786, inventory J65),
Theorem `field:local-auto`, first assertion (tex l.788-789, inventory J66 (a)), and the
integrality argument of the appendix (tex l.4001-4005, inventory J117).

* `exAI_hQ_eq_coeff_pderiv`, `exAI_aQ_eq_coeff_pderiv`: `exAI_hQ i k = [v^i q^k] ∂_v Φ` and
  `exAI_aQ m k = [v^m q^k] q ∂_q Φ`, the paper's definition of the arrays;
* `exAI_euler_logP_int`: the unnormalised finite-volume Euler derivatives `v ∂_v log P_L` and
  `q ∂_q log P_L` have integer coefficients;
* `exAI_euler_Phi_int`: by exact stabilisation on the two consecutive tori of sides `m + 3` and
  `m + 4`, whose volumes are coprime, `e_i [v^m q^k] Φ ∈ ℤ`;
* `exAI_hQ_int`, `exAI_aQ_int`, `exAI_h_cast`, `exAI_a_cast`: the arrays are integral;
* `exAI_hQ_zero_right`, `exAI_aQ_zero_right`: `h_{i,0} = h_i` (`cubAB_h`) and `a_{m,0} = 0`;
* `exAI_hQ_eq_zero`, `exAI_aQ_eq_zero`, `exAI_aQ_zero_left`: the entries outside the range of
  the double sums of `field:ht-coefficients` vanish.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The arrays as coefficients of the two derivatives -/

/-- `exAI_hQ i k = [v^i q^k] ∂_v Φ` (equation `field:ht-coefficients`, first line). -/
theorem exAI_hQ_eq_coeff_pderiv (i k : ℕ) :
    exAI_hQ i k = MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 k)
      (MvPowerSeries.pderiv 0 exAI_Phi) := by
  have h1 : (Finsupp.single 0 i + Finsupp.single 1 k + Finsupp.single 0 1 : Fin 2 →₀ ℕ) =
      Finsupp.single 0 (i + 1) + Finsupp.single 1 k := by
    rw [Finsupp.single_add]
    abel
  rw [MvPowerSeries.coeff_pderiv, h1, exAI_hQ, mul_comm]
  simp

/-- `exAI_aQ m k = [v^m q^k] q ∂_q Φ` (equation `field:ht-coefficients`, second line). -/
theorem exAI_aQ_eq_coeff_pderiv (m k : ℕ) :
    exAI_aQ m k = MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k)
      (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 exAI_Phi) := by
  rw [MvPowerSeries.X_def]
  cases k with
  | zero =>
    rw [MvPowerSeries.coeff_monomial_mul, exAI_aQ, Nat.cast_zero, zero_mul]
    have hle : ¬ (Finsupp.single (1 : Fin 2) 1 ≤ Finsupp.single 0 m + Finsupp.single 1 0) := by
      intro h
      have h1 := h 1
      simp at h1
    simp only [hle, ↓reduceIte]
  | succ j =>
    have h1 : (Finsupp.single 0 m + Finsupp.single 1 (j + 1) : Fin 2 →₀ ℕ) =
        Finsupp.single 1 1 + (Finsupp.single 0 m + Finsupp.single 1 j) := by
      rw [Finsupp.single_add]
      abel
    have h2 : (Finsupp.single 0 m + Finsupp.single 1 j + Finsupp.single 1 1 : Fin 2 →₀ ℕ) =
        Finsupp.single 0 m + Finsupp.single 1 (j + 1) := by
      rw [Finsupp.single_add]
      abel
    rw [h1, MvPowerSeries.coeff_add_monomial_mul, one_mul, MvPowerSeries.coeff_pderiv, h2,
      exAI_aQ, mul_comm]
    simp

/-! ### Integrality -/

/-- The unnormalised finite-volume Euler derivatives `v ∂_v log P_L` (`i = 0`) and
`q ∂_q log P_L` (`i = 1`) have integer coefficients (tex l.4004): `e_i [x^e] log P_L ∈ ℤ`. -/
theorem exAI_euler_logP_int (L : ℕ) [NeZero L] (i : Fin 2) (e : Fin 2 →₀ ℕ) :
    ∃ z : ℤ, (e i : ℚ) * MvPowerSeries.coeff e (exAI_logP L) = z :=
  exAI_fm_euler_int (exAI_P L) (exAI_constantCoeff_P L) i e

/-- **Coprime volumes** (tex l.4004-4005): the Euler derivatives of `Φ` have integer
coefficients, `e_i [v^m q^k] Φ ∈ ℤ` for `e = (m, k)`, because the normalised coefficients are
stable on the two consecutive tori of sides `m + 3` and `m + 4`, whose volumes are coprime. -/
theorem exAI_euler_Phi_int (i : Fin 2) (m k : ℕ) :
    ∃ z : ℤ, ((Finsupp.single 0 m + Finsupp.single 1 k : Fin 2 →₀ ℕ) i : ℚ) *
      MvPowerSeries.coeff (Finsupp.single 0 m + Finsupp.single 1 k) exAI_Phi = z := by
  refine exAI_fm_int_of_coprime_volumes _ (m + 3) ?_ ?_
  · obtain ⟨z, hz⟩ := exAI_euler_logP_int (m + 3) i (Finsupp.single 0 m + Finsupp.single 1 k)
    refine ⟨z, ?_⟩
    rw [← hz, exAI_coeff_logP_stable (L := m + 3) (by omega) (by omega) k]
    ring
  · obtain ⟨z, hz⟩ := exAI_euler_logP_int (m + 3 + 1) i
      (Finsupp.single 0 m + Finsupp.single 1 k)
    refine ⟨z, ?_⟩
    rw [← hz, exAI_coeff_logP_stable (L := m + 3 + 1) (by omega) (by omega) k]
    ring

/-- The entries `h_{i,k}` are integers. -/
theorem exAI_hQ_int (i k : ℕ) : ∃ z : ℤ, exAI_hQ i k = z := by
  obtain ⟨z, hz⟩ := exAI_euler_Phi_int 0 (i + 1) k
  refine ⟨z, ?_⟩
  rw [← hz, exAI_hQ]
  simp

/-- The entries `a_{m,k}` are integers. -/
theorem exAI_aQ_int (m k : ℕ) : ∃ z : ℤ, exAI_aQ m k = z := by
  obtain ⟨z, hz⟩ := exAI_euler_Phi_int 1 m k
  refine ⟨z, ?_⟩
  rw [← hz, exAI_aQ]
  simp

/-- The integer array `exAI_h` is the array `h_{i,k}`. -/
theorem exAI_h_cast (i k : ℕ) : ((exAI_h i k : ℤ) : ℚ) = exAI_hQ i k := by
  obtain ⟨z, hz⟩ := exAI_hQ_int i k
  rw [exAI_h, hz, Int.floor_intCast]

/-- The integer array `exAI_a` is the array `a_{m,k}`. -/
theorem exAI_a_cast (m k : ℕ) : ((exAI_a m k : ℤ) : ℚ) = exAI_aQ m k := by
  obtain ⟨z, hz⟩ := exAI_aQ_int m k
  rw [exAI_a, hz, Int.floor_intCast]

/-! ### Zero field and the range of the indices -/

/-- `h_{i,0} = h_i`, the energy coefficient `[z^i] H₃` of the zero-field model (tex l.786). -/
theorem exAI_hQ_zero_right (i : ℕ) : exAI_hQ i 0 = cubAB_h i := by
  rw [exAI_hQ, Finsupp.single_zero, add_zero, exAI_coeff_Phi_q0, cubAB_h_eq]

/-- `a_{m,0} = 0`: the magnetic derivative vanishes at `q = 0` (tex l.786). -/
theorem exAI_aQ_zero_right (m : ℕ) : exAI_aQ m 0 = 0 := by
  rw [exAI_aQ, Nat.cast_zero, zero_mul]

/-- `h_{i,k} = 0` for `k > i + 1` (the paper's `h_{m-1,k}`, `k > m`). -/
theorem exAI_hQ_eq_zero {i k : ℕ} (h : i + 1 < k) : exAI_hQ i k = 0 := by
  rw [exAI_hQ, exAI_coeff_Phi_qdeg h, mul_zero]

/-- `a_{m,k} = 0` for `k > m`. -/
theorem exAI_aQ_eq_zero {m k : ℕ} (h : m < k) : exAI_aQ m k = 0 := by
  rw [exAI_aQ, exAI_coeff_Phi_qdeg h, mul_zero]

/-- `a_{0,k} = 0`: the double sum for `q ∂_q Φ` starts at `m = 1`, since `Φ(0, q) = 0`. -/
theorem exAI_aQ_zero_left (k : ℕ) : exAI_aQ 0 k = 0 := by
  rw [exAI_aQ, Finsupp.single_zero, zero_add, exAI_coeff_Phi_v0, mul_zero]

end

end Ising3D
