import Ising.PaperI.Anisotropic.Transfer.TransferDefs

/-!
# The transfer matrix `T = C_G D exp W₀` and the resonant normal form of `T` (audit entry NF0)

`manuscript/ising_obstructions_combined.tex`, l.565-575 and Lemma `aniso:normal` (l.585-594), in
the variables `c_b = artanh w_b` of the normal form. The transfer matrix in these variables is
`T = D ∏_b (I + tanh(c_b) X_b)` (`combQA_Tc`), and `C_G = ∏_b (1 - w_b²)^{1/2} = ∏_b sech c_b`
(`combQA_CGc`, `combQA_sech_sq`).

* `combQA_kernel_eq_prod`: the expanded kernel is the product `∏_b (I + t_b X_b)` taken in any
  order (so `combQA_Tc` and `combQA_Tw` are the matrices of eq. `aniso:transfer`).
* `combQA_transfer_eq_c` (NF0): `T = C_G D exp W₀` exactly, `W₀ = Σ_b c_b X_b`.
* `combQA_normal_form_T`: every resonant normal form `(A, A⁻¹, W')` of `D exp W₀` in the sense of
  the library is a normal form of `T` itself: `A T A⁻¹ ≡ C_G D exp W'` modulo degree `> 2m`.
* `combQA_resonant_normal_form_T` (Lemma `aniso:normal` for `T`): such a normal form exists, and
  `A` can be taken graded, supported in `𝔅` and local (`combAN_Loc`).

The identity in the variables `w` (with `artanh w_b` and `(1 - w_b²)^{1/2}`) is in
`CombQAArtanh.lean`.

Proof of NF0. Modulo every degree `d` the factors satisfy
`I + tanh(c_b) X_b ≡ sech(c_b) exp(c_b X_b)` (`combQA_map_one_add_tanh`: `X_b² = 1`, so
`exp(c_b X_b) = cosh c_b + sinh c_b X_b`, `combQA_expTrunc_flip`), and the exponentials of the
commuting nilpotent matrices `c_b X_b` multiply (`combQA_map_kernel_tanh`, by induction on `𝔅`
with `IsNilpotent.exp_add_of_commute` in the quotient modulo degree `> d`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {Ω : Finset Site}

/-! ### One-variable identities -/

/-- `cosh x + sinh x = exp x`. -/
theorem combQA_cosh_add_sinh :
    combQA_coshS + combQA_sinhS = PowerSeries.exp (RatFunc ℚ) := by
  ext n
  rw [map_add, combQA_coshS, combQA_sinhS, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_exp]
  rcases Nat.even_or_odd n with h | h
  · have hn : ¬ Odd n := Nat.not_odd_iff_even.mpr h
    simp [h, hn]
  · have hn : ¬ Even n := Nat.not_even_iff_odd.mpr h
    simp [h, hn]

/-- `cosh x - sinh x = exp (-x)`. -/
theorem combQA_cosh_sub_sinh :
    combQA_coshS - combQA_sinhS = PowerSeries.evalNegHom (PowerSeries.exp (RatFunc ℚ)) := by
  ext n
  rw [map_sub, combQA_coshS, combQA_sinhS, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  rcases Nat.even_or_odd n with h | h
  · have hn : ¬ Odd n := Nat.not_odd_iff_even.mpr h
    simp [h, hn]
  · have hn : ¬ Even n := Nat.not_even_iff_odd.mpr h
    simp [h, hn]

/-- `cosh² x - sinh² x = 1`. -/
theorem combQA_cosh_sq_sub_sinh_sq : combQA_coshS ^ 2 - combQA_sinhS ^ 2 = 1 := by
  have h : (combQA_coshS + combQA_sinhS) * (combQA_coshS - combQA_sinhS) = 1 := by
    rw [combQA_cosh_add_sinh, combQA_cosh_sub_sinh, PowerSeries.exp_mul_exp_neg_eq_one]
  linear_combination h

/-- The constant coefficient of `cosh` is `1`. -/
theorem combQA_constantCoeff_coshS : PowerSeries.constantCoeff combQA_coshS = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, combQA_coshS, PowerSeries.coeff_mk]
  simp

/-- `cosh x · sech x = 1`. -/
theorem combQA_cosh_mul_sech : combQA_coshS * combQA_sechS = 1 := by
  rw [combQA_sechS]
  exact PowerSeries.mul_inv_cancel _ (by rw [combQA_constantCoeff_coshS]; exact one_ne_zero)

/-- `sech² x = 1 - tanh² x`. -/
theorem combQA_sechS_sq : combQA_sechS ^ 2 = 1 - combQA_tanhS ^ 2 := by
  rw [combQA_tanhS]
  linear_combination (-(combQA_sechS ^ 2)) * combQA_cosh_sq_sub_sinh_sq +
    (combQA_coshS * combQA_sechS + 1) * combQA_cosh_mul_sech

/-! ### Substitution of a bond variable -/

/-- The coefficients of a one-variable series evaluated at the bond variable `c_b`: only the
monomials `c_b^n` occur, with the coefficient of `xⁿ`. -/
theorem combQA_coeff_subst_X (f : PowerSeries (RatFunc ℚ)) (b : Bond) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (f.subst (MvPowerSeries.X b : BondSeries)) =
      if μ = Finsupp.single b (μ b) then PowerSeries.coeff (μ b) f else 0 := by
  classical
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X b)]
  split_ifs with h
  · rw [finsum_eq_single _ (μ b)]
    · rw [MvPowerSeries.coeff_X_pow]
      simp only [← h, ↓reduceIte, smul_eq_mul, mul_one]
    · intro n hn
      have hne : μ ≠ Finsupp.single b n := by
        rintro h'
        apply hn
        rw [h', Finsupp.single_eq_same]
      rw [MvPowerSeries.coeff_X_pow]
      simp only [hne, ↓reduceIte, smul_zero]
  · refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
    have hne : μ ≠ Finsupp.single b n := by
      rintro h'
      apply h
      rw [h', Finsupp.single_eq_same]
    rw [MvPowerSeries.coeff_X_pow]
    simp only [hne, ↓reduceIte, smul_zero]

/-- `sech² c_b = 1 - tanh² c_b`: the scalar `C_G = ∏_b sech c_b` is `∏_b (1 - w_b²)^{1/2}` at
`w_b = tanh c_b`. -/
theorem combQA_sech_sq (b : Bond) : combQA_sech b ^ 2 = 1 - combQA_tanh b ^ 2 := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X b : BondSeries) := PowerSeries.HasSubst.X b
  have h1 : (1 : PowerSeries (RatFunc ℚ)).subst (MvPowerSeries.X b : BondSeries) = 1 := by
    rw [← PowerSeries.coe_substAlgHom ha, map_one]
  rw [combQA_sech, combQA_tanh, ← PowerSeries.subst_pow ha, ← PowerSeries.subst_pow ha,
    combQA_sechS_sq, PowerSeries.subst_sub ha, h1]

/-- The constant coefficient of `sech c_b` is `1` (the positive square root). -/
theorem combQA_constantCoeff_sech (b : Bond) :
    MvPowerSeries.constantCoeff (combQA_sech b) = 1 := by
  rw [combQA_sech, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (MvPowerSeries.constantCoeff_X b), combQA_sechS, PowerSeries.constantCoeff_inv,
    combQA_constantCoeff_coshS, inv_one, map_one]

/-- `tanh c_b = c_b + O(c_b³)`: no constant term, and the coefficient of `c_b` is `1`. -/
theorem combQA_coeff_tanh (b : Bond) :
    MvPowerSeries.constantCoeff (combQA_tanh b) = 0 ∧
      MvPowerSeries.coeff (Finsupp.single b 1) (combQA_tanh b) = 1 := by
  have hs0 : PowerSeries.coeff 0 combQA_sinhS = 0 := by
    rw [combQA_sinhS, PowerSeries.coeff_mk]
    simp
  have hs1 : PowerSeries.coeff 1 combQA_sinhS = 1 := by
    rw [combQA_sinhS, PowerSeries.coeff_mk]
    simp
  have hc0 : PowerSeries.coeff 0 combQA_sechS = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, combQA_sechS,
      PowerSeries.constantCoeff_inv, combQA_constantCoeff_coshS, inv_one]
  constructor
  · rw [combQA_tanh, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (MvPowerSeries.constantCoeff_X b), combQA_tanhS, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hs0, zero_mul, map_zero]
  · rw [combQA_tanh, combQA_coeff_subst_X, Finsupp.single_eq_same]
    simp only [↓reduceIte]
    rw [combQA_tanhS, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [hs0, hs1, hc0]

/-! ### The bond flips -/

/-- Multiplication on the left by a bond flip: `(X_b N)(S', S) = N(S' Δ ∂b, S)`. -/
theorem combQA_flip_mul_apply {b : Bond} (hb : b ∈ bonds Ω) (N : combA_Mat Ω)
    (S' S : combA_State Ω) :
    (combA_flip Ω b * N) S' S = N ⟨symmDiff (S' : Finset Site) {b.1, b.1 + unitVec b.2},
      combAN_symmDiff_mem_evenStates hb S'.2⟩ S := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨symmDiff (S' : Finset Site)
    {b.1, b.1 + unitVec b.2}, combAN_symmDiff_mem_evenStates hb S'.2⟩]
  · simp [combA_flip, symmDiff_symmDiff_cancel_right]
  · intro T _ hT
    have hne : (S' : Finset Site) ≠ symmDiff (T : Finset Site) {b.1, b.1 + unitVec b.2} := by
      intro h
      apply hT
      apply Subtype.ext
      simp only [h, symmDiff_symmDiff_cancel_right]
    simp [combA_flip, hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A bond flip is an involution: `X_b² = 1`. -/
theorem combQA_flip_mul_flip {b : Bond} (hb : b ∈ bonds Ω) :
    combA_flip Ω b * combA_flip Ω b = 1 := by
  refine Matrix.ext fun S' S ↦ ?_
  rw [combQA_flip_mul_apply hb, Matrix.one_apply, combA_flip]
  refine if_congr ?_ rfl rfl
  simp only [symmDiff_left_inj]
  exact Subtype.ext_iff.symm

/-- The bond flips commute. -/
theorem combQA_flip_commute {b c : Bond} (hb : b ∈ bonds Ω) (hc : c ∈ bonds Ω) :
    Commute (combA_flip Ω b) (combA_flip Ω c) := by
  have key : ∀ x y p q : Finset Site, symmDiff x p = symmDiff y q →
      symmDiff x q = symmDiff y p := by
    intro x y p q h
    calc symmDiff x q = symmDiff (symmDiff (symmDiff x p) p) q := by
          rw [symmDiff_symmDiff_cancel_right]
      _ = symmDiff y p := by
          rw [h, symmDiff_right_comm y q p, symmDiff_symmDiff_cancel_right]
  refine Matrix.ext fun S' S ↦ ?_
  rw [combQA_flip_mul_apply hb, combQA_flip_mul_apply hc, combA_flip, combA_flip]
  exact if_congr ⟨key _ _ _ _, key _ _ _ _⟩ rfl rfl

/-- The powers of a bond flip. -/
theorem combQA_flip_pow {b : Bond} (hb : b ∈ bonds Ω) (k : ℕ) :
    combA_flip Ω b ^ k = if Even k then 1 else combA_flip Ω b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    by_cases h : Even k
    · have hn : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      simp only [h, hn, ↓reduceIte, one_mul]
    · have hn : Even (k + 1) := by rw [Nat.even_add_one]; exact h
      simp only [h, hn, ↓reduceIte, combQA_flip_mul_flip hb]

/-! ### The expanded kernel as a product -/

/-- The expanded kernel of the empty set of bonds is the identity. -/
theorem combQA_kernel_empty (t : Bond → BondSeries) (Ω : Finset Site) :
    combQA_kernel t Ω ∅ = 1 := by
  classical
  refine Matrix.ext fun S' S ↦ ?_
  rw [Matrix.one_apply]
  simp only [combQA_kernel, Finset.powerset_empty, Finset.filter_singleton, oddSites_empty]
  by_cases h : S' = S
  · subst h
    simp
  · have hne : ¬ (∅ : Finset Site) = symmDiff (S : Finset Site) S' := by
      intro h'
      apply h
      exact Subtype.ext (symmDiff_eq_bot.mp h'.symm).symm
    simp [h, hne]

/-- Adding a bond to the expanded kernel: `(I + t_b X_b) ∏_{𝔅} = ∏_{𝔅 ∪ b}`. -/
theorem combQA_kernel_insert (t : Bond → BondSeries) {𝔅 : Finset Bond} {b : Bond}
    (hb : b ∈ bonds Ω) (hb𝔅 : b ∉ 𝔅) :
    (1 + t b • combA_flip Ω b) * combQA_kernel t Ω 𝔅 = combQA_kernel t Ω (insert b 𝔅) := by
  classical
  refine Matrix.ext fun S' S ↦ ?_
  rw [add_mul, one_mul, Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply,
    combQA_flip_mul_apply hb]
  simp only [combQA_kernel]
  rw [Finset.powerset_insert, Finset.filter_union, Finset.sum_union]
  · congr 1
    rw [Finset.filter_image, Finset.sum_image, smul_eq_mul, Finset.mul_sum]
    · have hset : 𝔅.powerset.filter (fun B ↦ oddSites B = symmDiff (S : Finset Site)
          (symmDiff (S' : Finset Site) {b.1, b.1 + unitVec b.2})) =
          𝔅.powerset.filter (fun B ↦ oddSites (insert b B) =
            symmDiff (S : Finset Site) S') := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine and_congr_right fun hB ↦ ?_
        rw [oddSites_insert B b (fun h ↦ hb𝔅 (hB h)), ← symmDiff_assoc]
        constructor
        · intro h
          rw [h, symmDiff_symmDiff_cancel_right]
        · intro h
          rw [← h, symmDiff_symmDiff_cancel_right]
      rw [hset]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hbB : b ∉ B := fun h ↦
        hb𝔅 (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 h)
      rw [Finset.prod_insert hbB]
    · intro B hB B' hB' h
      have hbB : b ∉ B := fun h ↦
        hb𝔅 (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 h)
      have hbB' : b ∉ B' := fun h ↦
        hb𝔅 (Finset.mem_powerset.mp (Finset.mem_filter.mp hB').1 h)
      rw [← Finset.erase_insert hbB, h, Finset.erase_insert hbB']
  · rw [Finset.disjoint_left]
    intro B hB hB'
    obtain ⟨B'', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB').1
    exact hb𝔅 (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 (Finset.mem_insert_self b B''))

/-- The expanded kernel is the product `∏_{b ∈ 𝔅} (I + t_b X_b)`, taken along any enumeration of
`𝔅` (the factors commute). -/
theorem combQA_kernel_eq_prod (t : Bond → BondSeries) {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    (l : List Bond) (hl : l.Nodup) (hl' : l.toFinset = 𝔅) :
    (l.map fun b ↦ (1 : combA_Mat Ω) + t b • combA_flip Ω b).prod = combQA_kernel t Ω 𝔅 := by
  classical
  induction l generalizing 𝔅 with
  | nil =>
    subst hl'
    rw [List.map_nil, List.prod_nil, List.toFinset_nil, combQA_kernel_empty]
  | cons b l ih =>
    subst hl'
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons] at h𝔅 ⊢
    rw [List.map_cons, List.prod_cons, ih ((Finset.subset_insert b _).trans h𝔅) hl.2 rfl,
      combQA_kernel_insert t (h𝔅 (Finset.mem_insert_self b _))
        (fun h ↦ hl.1 (List.mem_toFinset.mp h))]

/-- For `t_b = w_b` the expanded kernel is the kernel `combAN_Pi` of the library. -/
theorem combQA_kernel_X (Ω : Finset Site) (𝔅 : Finset Bond) :
    combQA_kernel (fun b ↦ (MvPowerSeries.X b : BondSeries)) Ω 𝔅 = combAN_Pi Ω 𝔅 := by
  refine Matrix.ext fun S' S ↦ ?_
  simp only [combQA_kernel, combAN_Pi, bondSource, bondMonomial]

/-! ### The coefficientwise exponential -/

/-- The coefficientwise exponential agrees with the truncated exponential modulo every
degree. -/
theorem combQA_exp_eqModDeg {W : combA_Mat Ω}
    (h0 : ∀ S' S, MvPowerSeries.constantCoeff (W S' S) = 0) (d : ℕ) :
    combA_EqModDeg d (combQA_exp W) (combA_expTrunc W d) := by
  intro S' S μ hμ
  have e : MvPowerSeries.coeff μ (combQA_exp W S' S) =
      MvPowerSeries.coeff μ (combA_expTrunc W μ.degree S' S) := rfl
  rw [e, combAN_expTrunc_apply, combAN_expTrunc_apply, map_sum, map_sum]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  rw [MvPowerSeries.coeff_C_mul, combAN_coeff_pow_eq_zero_of_degree_lt h0 k S' S (by omega),
    mul_zero]

/-! ### One bond modulo degree -/

/-- Agreement modulo degree `> j` is preserved by multiplication with a scalar series. -/
theorem combQA_map_smul_congr (j : ℕ) (c : BondSeries) {M N : combA_Mat Ω}
    (h : M.map (combAN_degMk j) = N.map (combAN_degMk j)) :
    (c • M).map (combAN_degMk j) = (c • N).map (combAN_degMk j) := by
  ext S' S
  have h1 := congrFun (congrFun h S') S
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul] at h1 ⊢
  rw [h1]

/-- Modulo degree `> d`, a one-variable series evaluated at `c_b` is its truncation at degree
`d`. -/
theorem combQA_degMk_subst (d : ℕ) (f : PowerSeries (RatFunc ℚ)) (b : Bond) :
    combAN_degMk d (f.subst (MvPowerSeries.X b : BondSeries)) =
      combAN_degMk d (∑ k ∈ Finset.range (d + 1),
        MvPowerSeries.C (PowerSeries.coeff k f) * (MvPowerSeries.X b : BondSeries) ^ k) := by
  classical
  refine combAN_degMk_eq_iff.mpr fun μ hμ ↦ ?_
  rw [combQA_coeff_subst_X, map_sum]
  simp only [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X_pow]
  split_ifs with h
  · have hdeg : μ.degree = μ b := by
      conv_lhs => rw [h]
      exact Finsupp.degree_single b (μ b)
    rw [Finset.sum_eq_single (μ b)]
    · simp only [← h, ↓reduceIte, mul_one]
    · intro k _ hk
      have hne : μ ≠ Finsupp.single b k := by
        rintro h'
        apply hk
        rw [h', Finsupp.single_eq_same]
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  · symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : μ ≠ Finsupp.single b k := by
      rintro h'
      apply h
      rw [h', Finsupp.single_eq_same]
    simp only [hne, ↓reduceIte, mul_zero]

/-- The truncated exponential of `c_b X_b` is `cosh(c_b) + sinh(c_b) X_b`, with `cosh` and
`sinh` truncated at the same degree (since `X_b² = 1`). -/
theorem combQA_expTrunc_flip {b : Bond} (hb : b ∈ bonds Ω) (d : ℕ) :
    combA_expTrunc ((MvPowerSeries.X b : BondSeries) • combA_flip Ω b) d =
      (∑ k ∈ Finset.range (d + 1), MvPowerSeries.C (PowerSeries.coeff k combQA_coshS) *
        (MvPowerSeries.X b : BondSeries) ^ k) • (1 : combA_Mat Ω) +
      (∑ k ∈ Finset.range (d + 1), MvPowerSeries.C (PowerSeries.coeff k combQA_sinhS) *
        (MvPowerSeries.X b : BondSeries) ^ k) • combA_flip Ω b := by
  rw [combA_expTrunc, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, combQA_flip_pow hb, combQA_coshS, combQA_sinhS, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  rcases Nat.even_or_odd k with h | h
  · have hn : ¬ Odd k := Nat.not_odd_iff_even.mpr h
    simp only [h, hn, ↓reduceIte, map_zero, zero_mul, zero_smul, add_zero, smul_smul]
  · have hn : ¬ Even k := Nat.not_even_iff_odd.mpr h
    simp only [h, hn, ↓reduceIte, map_zero, zero_mul, zero_smul, zero_add, smul_smul]

/-- The matrix `c_b X_b` has no constant term. -/
theorem combQA_ord_X_smul_flip (Ω : Finset Site) (b : Bond) :
    combAN_Ord 1 ((MvPowerSeries.X b : BondSeries) • combA_flip Ω b) := by
  refine combAN_ord_one_of_noConst fun S' S ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, MvPowerSeries.constantCoeff_X, zero_mul]

/-- One factor of the transfer matrix modulo degree `> d`:
`I + tanh(c_b) X_b ≡ sech(c_b) exp(c_b X_b)`. -/
theorem combQA_map_one_add_tanh {b : Bond} (hb : b ∈ bonds Ω) (d : ℕ) :
    ((1 : combA_Mat Ω) + combQA_tanh b • combA_flip Ω b).map (combAN_degMk d) =
      (combQA_sech b • combA_expTrunc ((MvPowerSeries.X b : BondSeries) • combA_flip Ω b) d).map
        (combAN_degMk d) := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X b : BondSeries) := PowerSeries.HasSubst.X b
  have h1 : (1 : PowerSeries (RatFunc ℚ)).subst (MvPowerSeries.X b : BondSeries) = 1 := by
    rw [← PowerSeries.coe_substAlgHom ha, map_one]
  have hcs : combQA_sech b * combQA_coshS.subst (MvPowerSeries.X b : BondSeries) = 1 := by
    rw [combQA_sech, ← PowerSeries.subst_mul ha, mul_comm, combQA_cosh_mul_sech, h1]
  have hss : combQA_sech b * combQA_sinhS.subst (MvPowerSeries.X b : BondSeries) =
      combQA_tanh b := by
    rw [combQA_sech, combQA_tanh, ← PowerSeries.subst_mul ha, mul_comm, combQA_tanhS]
  have hE : (1 : combA_Mat Ω) + combQA_tanh b • combA_flip Ω b = combQA_sech b •
      (combQA_coshS.subst (MvPowerSeries.X b : BondSeries) • (1 : combA_Mat Ω) +
        combQA_sinhS.subst (MvPowerSeries.X b : BondSeries) • combA_flip Ω b) := by
    rw [smul_add, smul_smul, smul_smul, hcs, hss, one_smul]
  rw [hE, combQA_expTrunc_flip hb d]
  refine combQA_map_smul_congr d _ ?_
  ext S' S
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
    map_mul, combQA_degMk_subst d]

/-! ### The identity `T = C_G D exp W₀` -/

/-- Modulo degree `> d`, `∏_b (I + tanh(c_b) X_b) ≡ (∏_b sech c_b) exp(Σ_b c_b X_b)`. -/
theorem combQA_map_kernel_tanh {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) (d : ℕ) :
    (combQA_kernel combQA_tanh Ω 𝔅).map (combAN_degMk d) =
      (combQA_CGc 𝔅 • combA_expTrunc (combA_W0 Ω 𝔅) d).map (combAN_degMk d) := by
  classical
  induction 𝔅 using Finset.induction_on with
  | empty =>
    have h0 : combA_W0 Ω ∅ = 0 := Finset.sum_empty
    have hC : combQA_CGc ∅ = 1 := Finset.prod_empty
    rw [combQA_kernel_empty, hC, one_smul, h0, combAN_map_expTrunc le_rfl (combAN_ord_zero 1),
      Matrix.map_zero _ (map_zero _), IsNilpotent.exp_zero,
      Matrix.map_one _ (map_zero _) (map_one _)]
  | insert b 𝔅 hb ih =>
    have hbΩ : b ∈ bonds Ω := h𝔅 (Finset.mem_insert_self b 𝔅)
    have h𝔅s : 𝔅 ⊆ bonds Ω := (Finset.subset_insert b 𝔅).trans h𝔅
    have hW : combA_W0 Ω (insert b 𝔅) =
        (MvPowerSeries.X b : BondSeries) • combA_flip Ω b + combA_W0 Ω 𝔅 :=
      Finset.sum_insert hb
    have hCG : combQA_CGc (insert b 𝔅) = combQA_sech b * combQA_CGc 𝔅 :=
      Finset.prod_insert hb
    have hc : Commute ((MvPowerSeries.X b : BondSeries) • combA_flip Ω b) (combA_W0 Ω 𝔅) :=
      Commute.sum_right _ _ _ fun c hc ↦
        ((combQA_flip_commute hbΩ (h𝔅s hc)).smul_right _).smul_left _
    have hcm : Commute (((MvPowerSeries.X b : BondSeries) • combA_flip Ω b).map
        (combAN_degMk d)) ((combA_W0 Ω 𝔅).map (combAN_degMk d)) := by
      show _ * _ = _ * _
      rw [← Matrix.map_mul, ← Matrix.map_mul, hc.eq]
    have h1 := combQA_ord_X_smul_flip Ω b
    have h2 : combAN_Ord 1 (combA_W0 Ω 𝔅) := combAN_ord_one_of_noConst (combAN_noConst_W0 Ω 𝔅)
    have hexp : (combA_expTrunc ((MvPowerSeries.X b : BondSeries) • combA_flip Ω b) d *
        combA_expTrunc (combA_W0 Ω 𝔅) d).map (combAN_degMk d) =
        (combA_expTrunc (combA_W0 Ω (insert b 𝔅)) d).map (combAN_degMk d) := by
      rw [Matrix.map_mul, combAN_map_expTrunc le_rfl h1, combAN_map_expTrunc le_rfl h2,
        combAN_map_expTrunc le_rfl (hW ▸ combAN_ord_add h1 h2), hW,
        Matrix.map_add _ (map_add _), IsNilpotent.exp_add_of_commute hcm
          (combAN_isNilpotent_map h1) (combAN_isNilpotent_map h2)]
    rw [← combQA_kernel_insert combQA_tanh hbΩ hb, Matrix.map_mul, ih h𝔅s,
      combQA_map_one_add_tanh hbΩ d, ← Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hCG]
    exact combQA_map_smul_congr d _ hexp

/-- **NF0** (l.565-575), variables `c_b = artanh w_b`: `T = C_G D exp W₀`, i.e.
`D ∏_b (I + tanh(c_b) X_b) = (∏_b sech c_b) · D exp(Σ_b c_b X_b)`, an exact identity of matrices
of power series. -/
theorem combQA_transfer_eq_c {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) :
    combQA_Tc Ω 𝔅 = combQA_CGc 𝔅 • (combA_diagD Ω * combQA_exp (combA_W0 Ω 𝔅)) := by
  have key : combQA_kernel combQA_tanh Ω 𝔅 = combQA_CGc 𝔅 • combQA_exp (combA_W0 Ω 𝔅) := by
    refine Matrix.ext fun S' S ↦ MvPowerSeries.ext fun μ ↦ ?_
    have h1 := (combQA_map_kernel_tanh h𝔅 μ.degree).trans
      (combQA_map_smul_congr μ.degree (combQA_CGc 𝔅) (combAN_eqModDeg_iff.mp
        (combQA_exp_eqModDeg (combAN_noConst_W0 Ω 𝔅) μ.degree)).symm)
    exact combAN_eqModDeg_iff.mpr h1 S' S μ le_rfl
  rw [combQA_Tc, combQA_PiC, key, Matrix.mul_smul]

/-- **Lemma `aniso:normal` for `T`.** Every resonant normal form `(A, B, W')` of `D exp W₀`
(`combA_IsNormalForm`) is a normal form of the transfer matrix itself:
`A T A⁻¹ ≡ C_G D exp W'` modulo degree `> 2m`, `m = 2r - 1`. -/
theorem combQA_normal_form_T {ζ : ℂ} {r : ℕ} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    {A B W : combA_Mat Ω} (hW : combA_IsNormalForm ζ r Ω 𝔅 A B W) :
    combA_EqModDeg (2 * (2 * r - 1)) (A * combQA_Tc Ω 𝔅 * B)
      (combQA_CGc 𝔅 • (combA_diagD Ω * combA_expTrunc W (2 * (2 * r - 1)))) := by
  have h := combAN_eqModDeg_iff.mp hW.2.2.2.2.2
  have he := combAN_eqModDeg_iff.mp
    (combQA_exp_eqModDeg (combAN_noConst_W0 Ω 𝔅) (2 * (2 * r - 1)))
  have e1 : (A * (combA_diagD Ω * combQA_exp (combA_W0 Ω 𝔅)) * B).map
      (combAN_degMk (2 * (2 * r - 1))) = (A * (combA_diagD Ω *
        combA_expTrunc (combA_W0 Ω 𝔅) (2 * (2 * r - 1))) * B).map
          (combAN_degMk (2 * (2 * r - 1))) := by
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, he, ← Matrix.map_mul,
      ← Matrix.map_mul, ← Matrix.map_mul]
  rw [combAN_eqModDeg_iff, combQA_transfer_eq_c h𝔅, Matrix.mul_smul, Matrix.smul_mul]
  exact combQA_map_smul_congr _ _ (e1.trans h)

/-- The resonant normal form of `D exp W₀` of the library, with the additional information
that the conjugating matrix `A` is local (`combAN_Loc`): it is a product of exponentials of
local generators. -/
theorem combQA_normal_form_loc {ζ : ℂ} {r : ℕ} (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (h𝔅 : 𝔅 ⊆ bonds Ω) :
    ∃ A B W : combA_Mat Ω, combA_IsNormalForm ζ r Ω 𝔅 A B W ∧ combAN_Loc 𝔅 A := by
  classical
  set N := 2 * (2 * r - 1) with hN
  obtain ⟨gs, W, hgs, hWg, hWr, hWres, hEq⟩ := combAN_stage_exists (by omega) hζ h𝔅 N N le_rfl
  set A := combAN_prodExp N gs with hA
  set Ainv := combAN_prodExp N (gs.reverse.map Neg.neg) with hAinv
  have hAc : ∀ S' S, MvPowerSeries.constantCoeff (A S' S) = if S' = S then 1 else 0 := by
    intro S' S
    have := combAN_ord_prodExp_sub_one N (L := gs) (fun X hX ↦ (hgs X hX).1.2.2) S' S 0
      (by rw [map_zero]; omega)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, Matrix.one_apply] at this
    rw [this]
    split_ifs <;> simp
  have hdet : IsUnit A.det := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have h1 : (MvPowerSeries.constantCoeff).mapMatrix A = 1 := by
      ext S' S
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, hAc, Matrix.one_apply]
    rw [h1, Matrix.det_one]
    exact isUnit_one
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  refine ⟨A, A⁻¹, W, ⟨hAB, hBA, hAc, combAN_reg_prodExp N fun X hX ↦ (hgs X hX).2,
    ⟨hWr, fun S' S ↦ ?_, hWg.1.grading, hWres, hWg.2.1, hWg.1.localized⟩, ?_⟩,
    combAN_loc_prodExp h𝔅 N fun X hX ↦ (hgs X hX).1.1⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hWg.2.2 S' S 0 (by rw [map_zero]; omega)
  · rw [combAN_eqModDeg_iff]
    have hinv : (A * Ainv).map (combAN_degMk N) = 1 :=
      combAN_prodExp_mul_inv le_rfl fun X hX ↦ (hgs X hX).1.2.2
    have hB : A⁻¹.map (combAN_degMk N) = Ainv.map (combAN_degMk N) := by
      calc A⁻¹.map (combAN_degMk N) = (A⁻¹ * (A * Ainv)).map (combAN_degMk N) := by
            rw [Matrix.map_mul, hinv, Matrix.mul_one]
        _ = Ainv.map (combAN_degMk N) := by rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
    have hU := (combAN_eqModDeg_iff.mp hEq)
    rw [Matrix.map_mul, hB, ← Matrix.map_mul, ← combAN_D_mul_U, Matrix.map_mul, hU,
      ← Matrix.map_mul]

/-- **Lemma `aniso:normal` for `T`, existence** (l.585-594). For a primitive `r`-th root of
unity `ζ` (`r ≥ 2`) there are an invertible `A = I + O(c)` regular at `ζ` and an exponent `W'`
(regular, connected support, boundary multigrading, resonant entries only) with
`A T A⁻¹ ≡ C_G D exp W'` modulo degree `> 2m`; moreover `A` respects the boundary multigrading,
is supported in `𝔅` and acts as the identity on the remaining sites (`combAN_Loc`). -/
theorem combQA_resonant_normal_form_T {ζ : ℂ} {r : ℕ} (hr : 2 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (h𝔅 : 𝔅 ⊆ bonds Ω) :
    ∃ A B W : combA_Mat Ω, combA_IsNormalForm ζ r Ω 𝔅 A B W ∧ combAN_Loc 𝔅 A ∧
      combA_EqModDeg (2 * (2 * r - 1)) (A * combQA_Tc Ω 𝔅 * B)
        (combQA_CGc 𝔅 • (combA_diagD Ω * combA_expTrunc W (2 * (2 * r - 1)))) := by
  obtain ⟨A, B, W, hW, hA⟩ := combQA_normal_form_loc hr hζ Ω 𝔅 h𝔅
  exact ⟨A, B, W, hW, hA, combQA_normal_form_T h𝔅 hW⟩

end Ising3D
