import Ising.Shared.Strips.Slices.StripStable
import Ising.Shared.Strips.Slices.RatSlices

/-!
# The limiting ratio and eigenvector of the strip recursion
-/

namespace Ising3D

/-! ### `toSeries` is a ring homomorphism -/

/-- `toSeries` is the composite of two ring homomorphisms. -/
theorem toSeries_eq_ringHom (p : MvPolynomial (Fin 3) ℤ) :
    toSeries p = (MvPolynomial.coeToMvPowerSeries.ringHom.comp
      (MvPolynomial.map (Int.castRingHom ℚ))) p := rfl

/-- `toSeries` of a product. -/
theorem toSeries_mul (p q : MvPolynomial (Fin 3) ℤ) :
    toSeries (p * q) = toSeries p * toSeries q := by
  simp only [toSeries_eq_ringHom, map_mul]

/-- `toSeries` of a difference. -/
theorem toSeries_sub (p q : MvPolynomial (Fin 3) ℤ) :
    toSeries (p - q) = toSeries p - toSeries q := by
  simp only [toSeries_eq_ringHom, map_sub]

/-- `toSeries` of a power. -/
theorem toSeries_pow (p : MvPolynomial (Fin 3) ℤ) (k : ℕ) :
    toSeries (p ^ k) = toSeries p ^ k := by
  simp only [toSeries_eq_ringHom, map_pow]

/-- `toSeries` of a finite sum. -/
theorem toSeries_sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin 3) ℤ) :
    toSeries (∑ i ∈ s, p i) = ∑ i ∈ s, toSeries (p i) := by
  simp only [toSeries_eq_ringHom, map_sum]

/-- `toSeries` of a finite product. -/
theorem toSeries_prod {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial (Fin 3) ℤ) :
    toSeries (∏ i ∈ s, p i) = ∏ i ∈ s, toSeries (p i) := by
  simp only [toSeries_eq_ringHom, map_prod]

/-- `toSeries` of `1`. -/
theorem toSeries_one : toSeries 1 = 1 := by
  simp only [toSeries_eq_ringHom, map_one]

/-- `toSeries` of `0`. -/
theorem toSeries_zero : toSeries 0 = 0 := by
  simp only [toSeries_eq_ringHom, map_zero]

/-- `toSeries` of a variable. -/
theorem toSeries_X (i : Fin 3) : toSeries (MvPolynomial.X i) = MvPowerSeries.X i := by
  simp [toSeries]

/-- `toSeries` transports divisibility by powers of `X₀`. -/
theorem toSeries_X_pow_dvd {N : ℕ} {p : MvPolynomial (Fin 3) ℤ}
    (h : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℤ) ^ N ∣ p) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ N ∣ toSeries p := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨toSeries q, by rw [toSeries_mul, toSeries_pow, toSeries_X]⟩

/-- The partition function `Z_L = v_L(∅)` has constant coefficient `1`. -/
theorem constantCoeff_toSeries_stripVec_empty (W W' L : ℕ) :
    MvPowerSeries.constantCoeff (toSeries (stripVec W W' L ∅)) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [toSeries, ← MvPolynomial.constantCoeff_eq, constantCoeff_stripVec_empty]

/-- `Z_L * Z_L⁻¹ = 1`. -/
theorem toSeries_stripVec_empty_mul_inv (W W' L : ℕ) :
    toSeries (stripVec W W' L ∅) * (toSeries (stripVec W W' L ∅))⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel _ (by rw [constantCoeff_toSeries_stripVec_empty]; exact one_ne_zero)

/-! ### Congruences modulo powers of `X₀` -/

/-- Coefficients of `X₀`-degree below `N` agree for series congruent modulo `X₀ ^ N`. -/
theorem coeff_eq_of_X_zero_pow_dvd_sub {F G : MvPowerSeries (Fin 3) ℚ} {N : ℕ}
    (h : (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ N ∣ F - G) {n : Fin 3 →₀ ℕ}
    (hn : n 0 < N) : MvPowerSeries.coeff n F = MvPowerSeries.coeff n G := by
  rw [← sub_eq_zero, ← map_sub]
  exact MvPowerSeries.X_pow_dvd_iff.mp h n hn

/-- Two series congruent modulo every power of `X₀` are equal. -/
theorem eq_of_forall_X_zero_pow_dvd_sub {F G : MvPowerSeries (Fin 3) ℚ}
    (h : ∀ L : ℕ, (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ (L + 1) ∣ F - G) :
    F = G := by
  ext n
  exact coeff_eq_of_X_zero_pow_dvd_sub (h (n 0)) (Nat.lt_succ_self _)

/-! ### Stability of the normalised vectors and of the ratios -/

/-- One step: `v_{L+1}(S)/Z_{L+1} ≡ v_L(S)/Z_L mod X₀ ^ L`. -/
theorem X_pow_dvd_normStripVec_succ_sub (W W' L : ℕ) (S : Finset Site) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ L ∣
      toSeries (stripVec W W' (L + 1) S) * (toSeries (stripVec W W' (L + 1) ∅))⁻¹ -
        toSeries (stripVec W W' L S) * (toSeries (stripVec W W' L ∅))⁻¹ := by
  obtain ⟨Q, hQ⟩ := toSeries_X_pow_dvd (X_pow_dvd_stripVec_cross W W' L S ∅)
  rw [toSeries_sub, toSeries_mul, toSeries_mul] at hQ
  have hA := toSeries_stripVec_empty_mul_inv W W' (L + 1)
  have hB := toSeries_stripVec_empty_mul_inv W W' L
  refine ⟨Q * (toSeries (stripVec W W' (L + 1) ∅))⁻¹ * (toSeries (stripVec W W' L ∅))⁻¹, ?_⟩
  generalize toSeries (stripVec W W' (L + 1) ∅) = A at hQ hA ⊢
  generalize toSeries (stripVec W W' L ∅) = B at hQ hB ⊢
  generalize A⁻¹ = A' at hA ⊢
  generalize B⁻¹ = B' at hB ⊢
  linear_combination (A' * B') * hQ - toSeries (stripVec W W' (L + 1) S) * A' * hB +
    toSeries (stripVec W W' L S) * B' * hA

/-- `v_{L'}(S)/Z_{L'} ≡ v_L(S)/Z_L mod X₀ ^ L` for `L ≤ L'`. -/
theorem X_pow_dvd_normStripVec_sub (W W' : ℕ) (S : Finset Site) {L L' : ℕ} (hL : L ≤ L') :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ L ∣
      toSeries (stripVec W W' L' S) * (toSeries (stripVec W W' L' ∅))⁻¹ -
        toSeries (stripVec W W' L S) * (toSeries (stripVec W W' L ∅))⁻¹ := by
  induction L', hL using Nat.le_induction with
  | base => simp
  | succ L' hLL' ih =>
    have h := dvd_add ((pow_dvd_pow _ hLL').trans (X_pow_dvd_normStripVec_succ_sub W W' L' S)) ih
    rwa [sub_add_sub_cancel] at h

/-- One step: `Z_{L+2}/Z_{L+1} ≡ Z_{L+1}/Z_L mod X₀ ^ (L + 1)`. -/
theorem X_pow_dvd_ratioStripVec_succ_sub (W W' L : ℕ) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ (L + 1) ∣
      toSeries (stripVec W W' (L + 2) ∅) * (toSeries (stripVec W W' (L + 1) ∅))⁻¹ -
        toSeries (stripVec W W' (L + 1) ∅) * (toSeries (stripVec W W' L ∅))⁻¹ := by
  obtain ⟨Q, hQ⟩ := toSeries_X_pow_dvd (X_pow_succ_dvd_stripVec_sq W W' L)
  rw [toSeries_sub, toSeries_mul, toSeries_pow] at hQ
  have hA := toSeries_stripVec_empty_mul_inv W W' (L + 1)
  have hB := toSeries_stripVec_empty_mul_inv W W' L
  refine ⟨Q * (toSeries (stripVec W W' (L + 1) ∅))⁻¹ * (toSeries (stripVec W W' L ∅))⁻¹, ?_⟩
  generalize toSeries (stripVec W W' (L + 2) ∅) = C at hQ ⊢
  generalize toSeries (stripVec W W' (L + 1) ∅) = A at hQ hA ⊢
  generalize toSeries (stripVec W W' L ∅) = B at hQ hB ⊢
  generalize A⁻¹ = A' at hA ⊢
  generalize B⁻¹ = B' at hB ⊢
  linear_combination (A' * B') * hQ - C * A' * hB + A * B' * hA

/-- `Z_{L'+1}/Z_{L'} ≡ Z_{L+1}/Z_L mod X₀ ^ (L + 1)` for `L ≤ L'`. -/
theorem X_pow_dvd_ratioStripVec_sub (W W' : ℕ) {L L' : ℕ} (hL : L ≤ L') :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ (L + 1) ∣
      toSeries (stripVec W W' (L' + 1) ∅) * (toSeries (stripVec W W' L' ∅))⁻¹ -
        toSeries (stripVec W W' (L + 1) ∅) * (toSeries (stripVec W W' L ∅))⁻¹ := by
  induction L', hL using Nat.le_induction with
  | base => simp
  | succ L' hLL' ih =>
    have h := dvd_add ((pow_dvd_pow _ (Nat.succ_le_succ hLL')).trans
      (X_pow_dvd_ratioStripVec_succ_sub W W' L')) ih
    rwa [sub_add_sub_cancel] at h

/-- The coefficients of the limiting vector. -/
theorem coeff_stripEig (W W' : ℕ) (S : Finset Site) (n : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff n (stripEig W W' S) = MvPowerSeries.coeff n
      (toSeries (stripVec W W' (n 0 + 1) S) * (toSeries (stripVec W W' (n 0 + 1) ∅))⁻¹) := by
  rw [MvPowerSeries.coeff_apply (stripEig W W' S)]
  rfl

/-- The coefficients of the limiting ratio. -/
theorem coeff_stripRatio (W W' : ℕ) (n : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff n (stripRatio W W') = MvPowerSeries.coeff n
      (toSeries (stripVec W W' (n 0 + 1) ∅) * (toSeries (stripVec W W' (n 0) ∅))⁻¹) := by
  rw [MvPowerSeries.coeff_apply (stripRatio W W')]
  rfl

/-- The limiting vector is congruent to `v_L(S)/Z_L` modulo `X₀ ^ L`. -/
theorem X_pow_dvd_stripEig_sub (W W' L : ℕ) (S : Finset Site) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ L ∣
      stripEig W W' S - toSeries (stripVec W W' L S) * (toSeries (stripVec W W' L ∅))⁻¹ := by
  rw [MvPowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero, coeff_stripEig]
  exact (coeff_eq_of_X_zero_pow_dvd_sub (X_pow_dvd_normStripVec_sub W W' S hm)
    (Nat.lt_succ_self _)).symm

/-- The limiting ratio is congruent to `Z_{L+1}/Z_L` modulo `X₀ ^ (L + 1)`. -/
theorem X_pow_dvd_stripRatio_sub (W W' L : ℕ) :
    (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ (L + 1) ∣
      stripRatio W W' - toSeries (stripVec W W' (L + 1) ∅) * (toSeries (stripVec W W' L ∅))⁻¹ := by
  rw [MvPowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero, coeff_stripRatio]
  exact (coeff_eq_of_X_zero_pow_dvd_sub (X_pow_dvd_ratioStripVec_sub W W' (Nat.le_of_lt_succ hm))
    (Nat.lt_succ_self _)).symm

/-- The limiting normalised vector is `1` at `∅`. -/
theorem stripEig_empty (W W' : ℕ) : stripEig W W' ∅ = 1 := by
  ext n
  rw [coeff_stripEig, toSeries_stripVec_empty_mul_inv]

/-- The eigenvector equation of the limit: `λ x_S = Σ_{S'} T(S, S') x_{S'}`. -/
theorem stripRatio_mul_stripEig (W W' : ℕ) (S : Finset Site) :
    stripRatio W W' * stripEig W W' S =
      ∑ S' ∈ (crossSection W W').powerset,
        toSeries (transferKernel W W' S S') * stripEig W W' S' := by
  refine eq_of_forall_X_zero_pow_dvd_sub fun L ↦ ?_
  have e1 := dvd_mul_sub_mul (X_pow_dvd_stripRatio_sub W W' L)
    (X_pow_dvd_stripEig_sub W W' (L + 1) S)
  have e2 : toSeries (stripVec W W' (L + 1) ∅) * (toSeries (stripVec W W' L ∅))⁻¹ *
      (toSeries (stripVec W W' (L + 1) S) * (toSeries (stripVec W W' (L + 1) ∅))⁻¹) =
      ∑ S' ∈ (crossSection W W').powerset, toSeries (transferKernel W W' S S') *
        (toSeries (stripVec W W' L S') * (toSeries (stripVec W W' L ∅))⁻¹) := by
    have hA := toSeries_stripVec_empty_mul_inv W W' (L + 1)
    calc _ = toSeries (stripVec W W' (L + 1) S) * (toSeries (stripVec W W' L ∅))⁻¹ *
          (toSeries (stripVec W W' (L + 1) ∅) * (toSeries (stripVec W W' (L + 1) ∅))⁻¹) := by
          ring
      _ = _ := by
          rw [hA, mul_one, stripVec_succ_eq_sum, toSeries_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S' _ ↦ ?_
          rw [toSeries_mul, mul_assoc]
  have e3 : (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ (L + 1) ∣
      ∑ S' ∈ (crossSection W W').powerset, toSeries (transferKernel W W' S S') *
        (toSeries (stripVec W W' L S') * (toSeries (stripVec W W' L ∅))⁻¹) -
      ∑ S' ∈ (crossSection W W').powerset,
        toSeries (transferKernel W W' S S') * stripEig W W' S' := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun S' _ ↦ ?_
    rw [← mul_sub]
    by_cases hS' : S' = ∅
    · subst hS'
      rw [stripEig_empty, toSeries_stripVec_empty_mul_inv, sub_self, mul_zero]
      exact dvd_zero _
    · have hX : (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ 1 ∣
          toSeries (transferKernel W W' S S') :=
        toSeries_X_pow_dvd (by rw [pow_one]; exact X_dvd_transferKernel W W' S S' hS')
      rw [pow_succ']
      exact mul_dvd_mul (by rwa [pow_one] at hX)
        (dvd_sub_comm.mp (X_pow_dvd_stripEig_sub W W' L S'))
  rw [e2] at e1
  have h := dvd_add e1 e3
  rwa [sub_add_sub_cancel] at h

/-- The limiting ratio has constant coefficient `1`. -/
theorem constantCoeff_stripRatio (W W' : ℕ) :
    MvPowerSeries.constantCoeff (stripRatio W W') = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stripRatio,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, MvPowerSeries.constantCoeff_inv,
    constantCoeff_toSeries_stripVec_empty, constantCoeff_toSeries_stripVec_empty, inv_one,
    mul_one]

/-- If `F ≡ G mod X₀ ^ N` have constant coefficient `1`, their logarithms agree in
`X₀`-degree below `N`. -/
theorem coeff_log_subst_eq_of_X_zero_pow_dvd_sub {F G : MvPowerSeries (Fin 3) ℚ} {N : ℕ}
    (hF : MvPowerSeries.constantCoeff F = 1) (hG : MvPowerSeries.constantCoeff G = 1)
    (h : (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ N ∣ F - G) {n : Fin 3 →₀ ℕ}
    (hn : n 0 < N) :
    MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst (F - 1)) =
      MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst (G - 1)) := by
  have hG0 : MvPowerSeries.constantCoeff G ≠ 0 := by rw [hG]; exact one_ne_zero
  have hGG := MvPowerSeries.mul_inv_cancel G hG0
  have hE : MvPowerSeries.constantCoeff (F * G⁻¹) = 1 := by
    rw [map_mul, MvPowerSeries.constantCoeff_inv, hF, hG, inv_one, mul_one]
  have hFG : F = G * (F * G⁻¹) := by
    rw [mul_comm F, ← mul_assoc, hGG, one_mul]
  have hdvd : (MvPowerSeries.X 0 : MvPowerSeries (Fin 3) ℚ) ^ N ∣ F * G⁻¹ - 1 := by
    have h1 : F * G⁻¹ - 1 = (F - G) * G⁻¹ := by rw [sub_mul, hGG]
    rw [h1]
    exact h.mul_right _
  have h0 := coeff_log_subst_eq_zero_of_X_pow_dvd 0 (Nat.zero_lt_of_lt hn) hdvd n hn
  rw [hFG, log_subst_mul G _ hG hE, map_add, h0, add_zero]

/-- The logarithm of the limiting ratio collects the stable increments of `log Z`. -/
theorem coeff_log_stripRatio (W W' : ℕ) (n : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff n ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) =
      MvPowerSeries.coeff n (htLog (box ![n 0 + 1, W, W'])) -
        MvPowerSeries.coeff n (htLog (box ![n 0, W, W'])) := by
  have hZ : ∀ i, htLog (box ![i, W, W']) =
      (PowerSeries.log ℚ).subst (toSeries (stripVec W W' i ∅) - 1) := by
    intro i
    rw [htLog, htPolynomial_box_eq_stripVec]
    rfl
  have hμ : MvPowerSeries.constantCoeff
      (toSeries (stripVec W W' (n 0 + 1) ∅) * (toSeries (stripVec W W' (n 0) ∅))⁻¹) = 1 := by
    rw [map_mul, MvPowerSeries.constantCoeff_inv, constantCoeff_toSeries_stripVec_empty,
      constantCoeff_toSeries_stripVec_empty, inv_one, mul_one]
  have hmul : toSeries (stripVec W W' (n 0 + 1) ∅) =
      toSeries (stripVec W W' (n 0 + 1) ∅) * (toSeries (stripVec W W' (n 0) ∅))⁻¹ *
        toSeries (stripVec W W' (n 0) ∅) := by
    rw [mul_assoc, MvPowerSeries.inv_mul_cancel _ (by
      rw [constantCoeff_toSeries_stripVec_empty]; exact one_ne_zero), mul_one]
  rw [hZ, hZ, hmul, log_subst_mul _ _ hμ (constantCoeff_toSeries_stripVec_empty W W' _),
    map_add, add_sub_cancel_right]
  exact coeff_log_subst_eq_of_X_zero_pow_dvd_sub (constantCoeff_stripRatio W W') hμ
    (X_pow_dvd_stripRatio_sub W W' (n 0)) (Nat.lt_succ_self _)

/-! ### The `(0, 0)`-slice -/

/-- The `(0, 0)`-slice is multiplicative. -/
theorem slice_mul_zero_zero (F G : MvPowerSeries (Fin 3) ℚ) :
    slice (F * G) 0 0 = slice F 0 0 * slice G 0 0 := by
  rw [slice_mul]
  simp

/-- The coefficients of a slice. -/
theorem coeff_slice (F : MvPowerSeries (Fin 3) ℚ) (a j k : ℕ) :
    PowerSeries.coeff a (slice F j k) = MvPowerSeries.coeff (expo a j k) F := by
  rw [slice, PowerSeries.coeff_mk]

/-- The `(0, 0)`-slice of `0`. -/
theorem slice_zero_zero_zero : slice 0 0 0 = 0 := by
  ext a
  rw [coeff_slice, map_zero, map_zero]

/-- The `(0, 0)`-slice of `1`. -/
theorem slice_one_zero_zero : slice 1 0 0 = 1 := by
  ext a
  have h : expo a 0 0 = 0 ↔ a = 0 := by
    constructor
    · intro h
      exact DFunLike.congr_fun h 0
    · rintro rfl
      ext i
      fin_cases i <;> rfl
  rw [coeff_slice, MvPowerSeries.coeff_one, PowerSeries.coeff_one]
  simp only [h]

/-- The `(0, 0)`-slice of a finite product. -/
theorem slice_prod_zero_zero {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries (Fin 3) ℚ) :
    slice (∏ i ∈ s, F i) 0 0 = ∏ i ∈ s, slice (F i) 0 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slice_one_zero_zero]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, slice_mul_zero_zero, ih]

/-- The `(0, 0)`-slice of a transverse variable vanishes. -/
theorem slice_X_zero_zero {d : Fin 3} (hd : d ≠ 0) :
    slice (MvPowerSeries.X d) 0 0 = 0 := by
  ext a
  rw [coeff_slice, MvPowerSeries.coeff_X, map_zero]
  have h : expo a 0 0 ≠ Finsupp.single d 1 := by
    intro h
    have h' := DFunLike.congr_fun h d
    fin_cases d
    · exact hd rfl
    · simp [expo] at h'
    · simp [expo] at h'
  simp [h]

/-- The bonds of the cross-section are transverse. -/
theorem snd_ne_zero_of_mem_bonds_crossSection {W W' : ℕ} {b : Site × Fin 3}
    (hb : b ∈ bonds (crossSection W W')) : b.2 ≠ 0 := by
  intro h
  simp only [bonds, crossSection, box, Finset.mem_filter, Finset.mem_product,
    Fintype.mem_piFinset, Finset.mem_Ico, Finset.mem_univ, and_true] at hb
  have h1 := hb.1 0
  have h2 := hb.2 0
  simp [h, unitVec] at h1 h2
  omega

/-- The `(0, 0)`-slice of the source polynomial of the cross-section. -/
theorem slice_toSeries_sourcePoly (W W' : ℕ) (D : Finset Site) :
    slice (toSeries (sourcePoly W W' D)) 0 0 = if D = ∅ then 1 else 0 := by
  classical
  rw [sourcePoly, toSeries_sum, slice_sum]
  have hterm : ∀ B ∈ (bonds (crossSection W W')).powerset.filter (fun B ↦ oddSites B = D),
      slice (toSeries (∏ b ∈ B, MvPolynomial.X b.2)) 0 0 = if B = ∅ then 1 else 0 := by
    intro B hB
    rw [Finset.mem_filter, Finset.mem_powerset] at hB
    rw [toSeries_prod, slice_prod_zero_zero]
    by_cases h : B = ∅
    · subst h
      simp
    · obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp h
      rw [Finset.prod_eq_zero hb (by rw [toSeries_X, slice_X_zero_zero
        (snd_ne_zero_of_mem_bonds_crossSection (hB.1 hb))])]
      simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have h0 : oddSites (∅ : Finset Bond) = ∅ := by simp [oddSites, sitesOf]
  by_cases hD : D = ∅
  · simp [hD, h0]
  · simp [hD, h0, Ne.symm hD]

/-- The `(0, 0)`-slice of the strip vector. -/
theorem slice_toSeries_stripVec (W W' L : ℕ) (S : Finset Site) :
    slice (toSeries (stripVec W W' L S)) 0 0 = if S = ∅ then 1 else 0 := by
  induction L generalizing S with
  | zero =>
    by_cases hS : S = ∅
    · simp [stripVec, hS, toSeries_one, slice_one_zero_zero]
    · simp [stripVec, hS, toSeries_zero, slice_zero_zero_zero]
  | succ L ih =>
    rw [stripVec_succ_eq_sum, toSeries_sum, slice_sum, Finset.sum_eq_single ∅]
    · rw [toSeries_mul, slice_mul_zero_zero, ih, transferKernel, toSeries_mul,
        slice_mul_zero_zero, slice_toSeries_sourcePoly]
      by_cases hS : S = ∅
      · simp [hS, toSeries_one, slice_one_zero_zero]
      · simp [hS]
    · intro S' _ hS'
      rw [toSeries_mul, slice_mul_zero_zero, ih]
      simp [hS']
    · intro h
      exact absurd (Finset.empty_mem_powerset _) h

/-- The `(0, 0)`-slice of `Z_L⁻¹` is `1`. -/
theorem slice_inv_toSeries_stripVec_empty (W W' L : ℕ) :
    slice (toSeries (stripVec W W' L ∅))⁻¹ 0 0 = 1 := by
  calc _ = slice (toSeries (stripVec W W' L ∅))⁻¹ 0 0 *
        slice (toSeries (stripVec W W' L ∅)) 0 0 := by
        rw [slice_toSeries_stripVec]
        simp
    _ = 1 := by
        rw [← slice_mul_zero_zero, MvPowerSeries.inv_mul_cancel _ (by
          rw [constantCoeff_toSeries_stripVec_empty]; exact one_ne_zero), slice_one_zero_zero]

/-- At transverse degree `0` the limiting ratio is `1`. -/
theorem slice_stripRatio_zero_zero (W W' : ℕ) : slice (stripRatio W W') 0 0 = 1 := by
  ext a
  have h : slice (toSeries (stripVec W W' (a + 1) ∅) * (toSeries (stripVec W W' a ∅))⁻¹) 0 0 =
      1 := by
    rw [slice_mul_zero_zero, slice_toSeries_stripVec, slice_inv_toSeries_stripVec_empty]
    simp
  rw [← h, coeff_slice, coeff_slice]
  exact coeff_eq_of_X_zero_pow_dvd_sub (X_pow_dvd_stripRatio_sub W W' a) (Nat.lt_succ_self a)

/-- At transverse degree `0` the limiting vector vanishes off `∅`. -/
theorem slice_stripEig_zero_zero (W W' : ℕ) (S : Finset Site) (hS : S ≠ ∅) :
    slice (stripEig W W' S) 0 0 = 0 := by
  ext a
  have h : slice (toSeries (stripVec W W' (a + 1) S) * (toSeries (stripVec W W' (a + 1) ∅))⁻¹)
      0 0 = 0 := by
    rw [slice_mul_zero_zero, slice_toSeries_stripVec, slice_inv_toSeries_stripVec_empty]
    simp [hS]
  rw [← h, coeff_slice, coeff_slice]
  exact coeff_eq_of_X_zero_pow_dvd_sub (X_pow_dvd_stripEig_sub W W' (a + 1) S)
    (Nat.lt_succ_self a)

end Ising3D
