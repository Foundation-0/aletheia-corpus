import Ising.Shared.Strips.Slices.StripLimit
import Ising.Shared.Strips.Slices.RatSlices

/-!
# The slices of the limiting strip ratio and of its logarithm are rational
-/

namespace Ising3D

/-- Multiplying by a power of `X₀` shifts every slice by the same power of `X`. -/
theorem slice_mul_X_zero_pow (G : MvPowerSeries (Fin 3) ℚ) (c j k : ℕ) :
    slice (G * MvPowerSeries.X 0 ^ c) j k = PowerSeries.X ^ c * slice G j k := by
  ext a
  rw [slice, PowerSeries.coeff_mk, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial,
    mul_one, PowerSeries.coeff_X_pow_mul', slice, PowerSeries.coeff_mk]
  have h0 : (Finsupp.single 0 c ≤ expo a j k) ↔ c ≤ a := Finsupp.single_le_iff
  split_ifs with h h' h'
  · congr 2
    ext i
    fin_cases i <;> simp [expo]
  · exact absurd (h0.mp h) h'
  · exact absurd (h0.mpr h') h
  · rfl

/-- The slice `(0, 0)` of the constant `1` is `1`. -/
theorem slice_toSeries_one_zero_zero : slice (toSeries 1) 0 0 = 1 := by
  ext a
  rw [slice, PowerSeries.coeff_mk, toSeries, map_one, MvPolynomial.coe_one,
    MvPowerSeries.coeff_one, PowerSeries.coeff_one]
  congr 1
  apply propext
  constructor
  · intro h
    simpa [expo] using DFunLike.congr_fun h 0
  · rintro rfl
    ext i
    fin_cases i <;> rfl

/-- A transverse variable has vanishing slice `(0, 0)` after multiplication. -/
theorem slice_X_mul_zero_zero {i : Fin 3} (hi : i ≠ 0) (G : MvPowerSeries (Fin 3) ℚ) :
    slice (MvPowerSeries.X i * G) 0 0 = 0 := by
  have hX : slice (MvPowerSeries.X i) 0 0 = 0 := by
    ext a
    rw [slice, PowerSeries.coeff_mk, MvPowerSeries.coeff_X, map_zero, ite_eq_right_iff]
    intro h
    have := DFunLike.congr_fun h i
    fin_cases i
    · exact absurd rfl hi
    · simp [expo] at this
    · simp [expo] at this
  rw [slice_mul]
  simp [hX]

/-- `toSeries` is the composite of two ring homomorphisms. -/
theorem toSeries_eq_comp_apply (p : MvPolynomial (Fin 3) ℤ) :
    toSeries p = (MvPolynomial.coeToMvPowerSeries.ringHom.comp
      (MvPolynomial.map (Int.castRingHom ℚ))) p := rfl

/-- The bonds of a cross-section are transverse: none points in direction `0`. -/
theorem dir_ne_zero_of_mem_bonds_crossSection {W W' : ℕ} {b : Site × Fin 3}
    (hb : b ∈ bonds (crossSection W W')) : b.2 ≠ 0 := by
  intro h
  simp only [bonds, crossSection, box, Finset.mem_filter, Finset.mem_product,
    Fintype.mem_piFinset, Finset.mem_Ico] at hb
  have h1 := hb.1.1 0
  have h2 := hb.2 0
  rw [h] at h2
  simp [unitVec] at h1 h2
  omega

/-- The slice `(0, 0)` of a monomial in the transverse variables is `1` for the empty
monomial and `0` otherwise. -/
theorem slice_toSeries_prod_X_zero_zero (B : Finset (Site × Fin 3))
    (hB : ∀ b ∈ B, b.2 ≠ 0) :
    slice (toSeries (∏ b ∈ B, MvPolynomial.X b.2)) 0 0 = if B = ∅ then 1 else 0 := by
  classical
  split_ifs with h
  · subst h
    rw [Finset.prod_empty, slice_toSeries_one_zero_zero]
  · obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp h
    rw [← Finset.mul_prod_erase B _ hb, toSeries_eq_comp_apply, map_mul,
      RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_X]
    exact slice_X_mul_zero_zero (hB b hb) _

/-- The slice `(0, 0)` of the source polynomial of a cross-section: only the empty bond set
contributes. -/
theorem slice_toSeries_sourcePoly_zero_zero (W W' : ℕ) (D : Finset Site) :
    slice (toSeries (sourcePoly W W' D)) 0 0 = if D = ∅ then 1 else 0 := by
  classical
  rw [sourcePoly, toSeries_eq_comp_apply, map_sum, slice_sum]
  refine (Finset.sum_congr rfl fun B hB ↦ slice_toSeries_prod_X_zero_zero B fun b hb ↦
    dir_ne_zero_of_mem_bonds_crossSection
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1 hb)).trans ?_
  rw [Finset.sum_ite_eq']
  simp [oddSites, sitesOf, eq_comm]

/-- The slice `(0, 0)` of the transfer kernel is diagonal: `T(S, S')_{0,0} = X ^ |S|` if
`S' = S`, and `0` otherwise. -/
theorem slice_toSeries_transferKernel_zero_zero (W W' : ℕ) (S S' : Finset Site) :
    slice (toSeries (transferKernel W W' S S')) 0 0 =
      if S = S' then PowerSeries.X ^ S'.card else 0 := by
  rw [transferKernel, toSeries_eq_comp_apply, map_mul, map_pow, RingHom.comp_apply
    (MvPolynomial.coeToMvPowerSeries.ringHom) _ (MvPolynomial.X 0), MvPolynomial.map_X,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply (MvPolynomial.X 0), MvPolynomial.coe_X,
    slice_mul_X_zero_pow, ← toSeries_eq_comp_apply, slice_toSeries_sourcePoly_zero_zero]
  by_cases h : S = S'
  · subst h
    simp
  · have h' : symmDiff S' S ≠ ∅ := by
      rw [← Finset.bot_eq_empty, Ne, symmDiff_eq_bot]
      exact Ne.symm h
    simp [h, h']

/-- In the slice `(j, k)` of a product `F G`, everything except the term
`F_{0,0} G_{j,k}` is rational, provided the slices of `F` of positive transverse degree and
the slices of `G` of smaller transverse degree are rational. -/
theorem isRatSeries_slice_mul_sub_mul (F G : MvPowerSeries (Fin 3) ℚ) (j k : ℕ)
    (hF : ∀ j₁ k₁, j₁ ≤ j → k₁ ≤ k → j₁ + k₁ ≠ 0 → IsRatSeries (slice F j₁ k₁))
    (hG : ∀ j₂ k₂, j₂ ≤ j → k₂ ≤ k → j₂ + k₂ < j + k → IsRatSeries (slice G j₂ k₂)) :
    IsRatSeries (slice (F * G) j k - slice F 0 0 * slice G j k) := by
  rw [slice_mul, ← Finset.sum_product' (f := fun j₁ k₁ ↦ slice F j₁ k₁ * slice G (j - j₁) (k - k₁)),
    ← Finset.add_sum_erase _ _ (show ((0, 0) : ℕ × ℕ) ∈ Finset.range (j + 1) ×ˢ
      Finset.range (k + 1) by simp), Nat.sub_zero, Nat.sub_zero, add_sub_cancel_left]
  refine isRatSeries_sum _ _ fun x hx ↦ ?_
  simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_range] at hx
  have hx0 : x.1 + x.2 ≠ 0 := fun h ↦ hx.1 (Prod.ext (by omega) (by omega))
  exact isRatSeries_mul (hF _ _ (by omega) (by omega) hx0)
    (hG _ _ (by omega) (by omega) (by omega))

/-- All slices of `x_∅ = 1` are rational. -/
theorem isRatSeries_slice_stripEig_empty (W W' j k : ℕ) :
    IsRatSeries (slice (stripEig W W' ∅) j k) := by
  have h : stripEig W W' ∅ = toSeries 1 := by
    rw [stripEig_empty, toSeries_eq_comp_apply, map_one]
  rw [h]
  exact isRatSeries_slice_toSeries 1 j k

/-- The slices of the limiting ratio and of the limiting vector of transverse degree `n` are
rational (strong induction on `n`). -/
theorem isRatSeries_slice_strip_of_add_eq (W W' n : ℕ) :
    ∀ j k : ℕ, j + k = n → IsRatSeries (slice (stripRatio W W') j k) ∧
      ∀ S ∈ (crossSection W W').powerset, IsRatSeries (slice (stripEig W W' S) j k) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j k hjk
  have hx : ∀ j₂ k₂, j₂ + k₂ < n → ∀ S ∈ (crossSection W W').powerset,
      IsRatSeries (slice (stripEig W W' S) j₂ k₂) := fun j₂ k₂ h ↦ (ih _ h j₂ k₂ rfl).2
  have hT : ∀ S S' j₁ k₁, IsRatSeries (slice (toSeries (transferKernel W W' S S')) j₁ k₁) :=
    fun S S' j₁ k₁ ↦ isRatSeries_slice_toSeries _ j₁ k₁
  have h0 : IsRatSeries (0 : PowerSeries ℚ) := by simpa using isRatSeries_coe 0
  have hlam : IsRatSeries (slice (stripRatio W W') j k) := by
    have e := stripRatio_mul_stripEig W W' ∅
    rw [stripEig_empty, mul_one] at e
    rw [e, slice_sum]
    refine isRatSeries_sum _ _ fun S' hS' ↦ ?_
    rw [← sub_add_cancel (slice (_ * _) j k)
      (slice (toSeries (transferKernel W W' ∅ S')) 0 0 * slice (stripEig W W' S') j k)]
    refine isRatSeries_add (isRatSeries_slice_mul_sub_mul _ _ j k (fun j₁ k₁ _ _ _ ↦ hT _ _ j₁ k₁)
      fun j₂ k₂ _ _ h ↦ hx j₂ k₂ (hjk ▸ h) S' hS') ?_
    rw [slice_toSeries_transferKernel_zero_zero]
    split_ifs with hS'0
    · subst hS'0
      have h1 : IsRatSeries (PowerSeries.X ^ (∅ : Finset Site).card : PowerSeries ℚ) := by
        simpa using isRatSeries_coe 1
      exact isRatSeries_mul h1 (isRatSeries_slice_stripEig_empty W W' j k)
    · rw [zero_mul]
      exact h0
  refine ⟨hlam, fun S hS ↦ ?_⟩
  by_cases hS0 : S = ∅
  · subst hS0
    exact isRatSeries_slice_stripEig_empty W W' j k
  have hlam' : ∀ j₁ k₁, j₁ ≤ j → k₁ ≤ k → j₁ + k₁ ≠ 0 →
      IsRatSeries (slice (stripRatio W W') j₁ k₁) := by
    intro j₁ k₁ h1 h2 _
    by_cases h : j₁ + k₁ < n
    · exact (ih _ h j₁ k₁ rfl).1
    · obtain rfl : j₁ = j := by omega
      obtain rfl : k₁ = k := by omega
      exact hlam
  have hL := isRatSeries_slice_mul_sub_mul (stripRatio W W') (stripEig W W' S) j k hlam'
    fun j₂ k₂ _ _ h ↦ hx j₂ k₂ (hjk ▸ h) S hS
  have hR := isRatSeries_sum (crossSection W W').powerset (fun S' ↦
    slice (toSeries (transferKernel W W' S S') * stripEig W W' S') j k -
      slice (toSeries (transferKernel W W' S S')) 0 0 * slice (stripEig W W' S') j k)
    fun S' hS' ↦ isRatSeries_slice_mul_sub_mul _ _ j k (fun j₁ k₁ _ _ _ ↦ hT _ _ j₁ k₁)
      fun j₂ k₂ _ _ h ↦ hx j₂ k₂ (hjk ▸ h) S' hS'
  have key : (1 - PowerSeries.X ^ S.card) * slice (stripEig W W' S) j k =
      (∑ S' ∈ (crossSection W W').powerset,
        (slice (toSeries (transferKernel W W' S S') * stripEig W W' S') j k -
          slice (toSeries (transferKernel W W' S S')) 0 0 * slice (stripEig W W' S') j k)) +
      PowerSeries.C (-1) * (slice (stripRatio W W' * stripEig W W' S) j k -
        slice (stripRatio W W') 0 0 * slice (stripEig W W' S) j k) := by
    rw [Finset.sum_sub_distrib, ← slice_sum, ← stripRatio_mul_stripEig,
      slice_stripRatio_zero_zero, one_mul]
    simp_rw [slice_toSeries_transferKernel_zero_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [hS, ↓reduceIte, map_neg, map_one]
    ring
  exact isRatSeries_of_one_sub_X_pow_mul S.card (Finset.card_ne_zero.mpr
    (Finset.ne_empty_iff_nonempty.mp hS0))
    (key ▸ isRatSeries_add hR (isRatSeries_const_mul (-1) hL))

/-- Every slice of the limiting ratio of a strip is a rational series. -/
theorem isRatSeries_slice_stripRatio (W W' j k : ℕ) :
    IsRatSeries (slice (stripRatio W W') j k) :=
  (isRatSeries_slice_strip_of_add_eq W W' (j + k) j k rfl).1

/-- If all slices of `Y` are rational, so are all slices of its powers. -/
theorem isRatSeries_slice_pow_of_forall {Y : MvPowerSeries (Fin 3) ℚ}
    (hY : ∀ j k, IsRatSeries (slice Y j k)) (r j k : ℕ) : IsRatSeries (slice (Y ^ r) j k) := by
  induction r generalizing j k with
  | zero =>
    have h : (Y ^ 0 : MvPowerSeries (Fin 3) ℚ) = toSeries 1 := by
      rw [pow_zero, toSeries_eq_comp_apply, map_one]
    rw [h]
    exact isRatSeries_slice_toSeries 1 j k
  | succ r ih =>
    rw [pow_succ, slice_mul]
    exact isRatSeries_sum _ _ fun j₁ _ ↦ isRatSeries_sum _ _ fun k₁ _ ↦
      isRatSeries_mul (ih j₁ k₁) (hY _ _)

/-- If `Y` has vanishing slice `(0, 0)`, the slices of `Y ^ r` of transverse degree below `r`
vanish. -/
theorem slice_pow_eq_zero_of_lt {Y : MvPowerSeries (Fin 3) ℚ} (hY : slice Y 0 0 = 0)
    (r j k : ℕ) (h : j + k < r) : slice (Y ^ r) j k = 0 := by
  induction r generalizing j k with
  | zero => omega
  | succ r ih =>
    rw [pow_succ', slice_mul]
    refine Finset.sum_eq_zero fun j₁ hj₁ ↦ Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    rw [Finset.mem_range] at hj₁ hk₁
    by_cases h0 : j₁ = 0 ∧ k₁ = 0
    · rw [h0.1, h0.2, hY, zero_mul]
    · rw [ih _ _ (by omega), mul_zero]

/-- The slices of `log (1 + Y)` are finite combinations of the slices of the powers of `Y`
when `Y` has vanishing slice `(0, 0)`. -/
theorem slice_log_subst_eq_sum {Y : MvPowerSeries (Fin 3) ℚ}
    (hY0 : MvPowerSeries.constantCoeff Y = 0) (hY : slice Y 0 0 = 0) (j k : ℕ) :
    slice ((PowerSeries.log ℚ).subst Y) j k = ∑ r ∈ Finset.range (j + k + 1),
      PowerSeries.C (PowerSeries.coeff r (PowerSeries.log ℚ)) * slice (Y ^ r) j k := by
  ext a
  rw [slice, PowerSeries.coeff_mk, PowerSeries.coeff_subst
    (PowerSeries.HasSubst.of_constantCoeff_zero hY0), finsum_eq_sum_of_support_subset
    (s := Finset.range (j + k + 1))]
  · simp only [map_sum, PowerSeries.coeff_C_mul, slice, PowerSeries.coeff_mk, smul_eq_mul]
  · intro r hr
    rw [Function.mem_support] at hr
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hr'
    apply hr
    have h := congrArg (PowerSeries.coeff a) (slice_pow_eq_zero_of_lt hY r j k (by omega))
    rw [slice, PowerSeries.coeff_mk, map_zero] at h
    rw [h, smul_zero]

/-- Every slice of the logarithm of the limiting ratio of a strip is a rational series. -/
theorem isRatSeries_slice_log_stripRatio (W W' j k : ℕ) :
    IsRatSeries (slice ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) j k) := by
  have hsub : ∀ j₁ k₁, slice (stripRatio W W' - 1) j₁ k₁ =
      slice (stripRatio W W') j₁ k₁ + PowerSeries.C (-1) * slice (toSeries 1) j₁ k₁ := by
    intro j₁ k₁
    ext a
    simp [slice, toSeries_eq_comp_apply, sub_eq_add_neg]
  have hY : ∀ j₁ k₁, IsRatSeries (slice (stripRatio W W' - 1) j₁ k₁) := fun j₁ k₁ ↦ by
    rw [hsub]
    exact isRatSeries_add (isRatSeries_slice_stripRatio W W' j₁ k₁)
      (isRatSeries_const_mul (-1) (isRatSeries_slice_toSeries 1 j₁ k₁))
  have hY0 : MvPowerSeries.constantCoeff (stripRatio W W' - 1) = 0 := by
    rw [map_sub, constantCoeff_stripRatio, map_one, sub_self]
  have hY00 : slice (stripRatio W W' - 1) 0 0 = 0 := by
    rw [hsub, slice_stripRatio_zero_zero, slice_toSeries_one_zero_zero]
    simp
  rw [slice_log_subst_eq_sum hY0 hY00]
  exact isRatSeries_sum _ _ fun r _ ↦
    isRatSeries_const_mul _ (isRatSeries_slice_pow_of_forall hY r j k)

end Ising3D
