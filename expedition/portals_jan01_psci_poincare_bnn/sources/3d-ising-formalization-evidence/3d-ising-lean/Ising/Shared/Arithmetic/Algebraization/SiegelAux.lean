import Ising.Shared.Arithmetic.Algebraization.Definitions
import Ising.Shared.Arithmetic.MeromorphicFunctions.Poles

/-!
# Proposition 9.3, Stage J (part 2): auxiliary lemmas for the Siegel step

Helpers for `artAlg_siegel` (`ArtAlgSiegel.lean`), Step 5 of Route P.

* Integrality: if `d fₙ ∈ ℤ` for `n ≤ L`, then `dᵐ [zˡ] zⁱ fʲ ∈ ℤ` for `l ≤ L`, `j ≤ m`
  (`artAlgG_int_coeff_term`), hence `dᵐ [zˡ] G ∈ ℤ` for `G = Σ q_{ij} zⁱ fʲ`
  (`artAlgG_int_coeff_series`), and a nonzero such coefficient is at least `D^{-em}`
  (`artAlgG_one_le_of_int`).
* Bounds: the powers `fʲ`, `j ≤ m`, of a geometrically bounded series have a common bound
  `C Bˡ` (`artAlgG_geom_pow_unif`).
* Sums near `0`: `artMerSum` turns finite sums and products into sums and products of values
  (`artAlgG_sum_double`), and a series vanishing below order `t` is `zᵗ g(z)` with `g`
  analytic at `0`, `g(0) = [zᵗ]` (`artAlgG_factor`).
* Siegel's lemma in the shape used here (`artAlgG_siegel_box`), and the passage from a nonzero
  relation `Σ q_{ij} zⁱ fʲ = 0` to algebraicity over `ℂ[X]` (`artAlgG_isAlgebraic_of_series`).
-/

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial

attribute [local instance] Matrix.seminormedAddCommGroup

namespace Ising3D

/-! ## The auxiliary series and integrality -/

/-- The series `G = Σ_{i ≤ N} Σ_{j ≤ m} q_{ij} zⁱ fʲ` attached to integers `q_{ij}`. -/
def artAlgG_series (f : ℚ⟦X⟧) (N m : ℕ) (q : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1), C (q i j : ℚ) * X ^ i * f ^ j

/-- The coefficients of `G = Σ q_{ij} zⁱ fʲ`: `[zˡ] G = Σ q_{ij} [zˡ] zⁱ fʲ`. -/
theorem artAlgG_coeff_series (f : ℚ⟦X⟧) (N m : ℕ) (q : ℕ → ℕ → ℤ) (l : ℕ) :
    coeff l (artAlgG_series f N m q) = ∑ i ∈ Finset.range (N + 1),
      ∑ j ∈ Finset.range (m + 1), (q i j : ℚ) * coeff l (X ^ i * f ^ j) := by
  simp only [artAlgG_series, map_sum, mul_assoc, coeff_C_mul]

/-- If `d fₙ ∈ ℤ` for `n ≤ L`, then `dʲ [zˡ] fʲ ∈ ℤ` for every `l ≤ L`. -/
theorem artAlgG_int_coeff_pow (f : ℚ⟦X⟧) (d L : ℕ)
    (h : ∀ n ≤ L, ∃ a : ℤ, (d : ℚ) * coeff n f = a) (j : ℕ) :
    ∀ l ≤ L, (d : ℚ) ^ j * coeff l (f ^ j) ∈ (Int.castRingHom ℚ).range := by
  induction j with
  | zero =>
    intro l _
    rw [pow_zero, pow_zero, one_mul, coeff_one]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  | succ j ih =>
    intro l hl
    rw [pow_succ, pow_succ, coeff_mul, Finset.mul_sum]
    refine Subring.sum_mem _ fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨a, ha⟩ := h p.2 (by omega)
    have e : (d : ℚ) ^ j * (d : ℚ) * (coeff p.1 (f ^ j) * coeff p.2 f) =
        ((d : ℚ) ^ j * coeff p.1 (f ^ j)) * ((d : ℚ) * coeff p.2 f) := by ring
    rw [e]
    refine Subring.mul_mem _ (ih p.1 (by omega)) (RingHom.mem_range.mpr ⟨a, ?_⟩)
    rw [ha, eq_intCast]

/-- If `d fₙ ∈ ℤ` for `n ≤ L`, then `dᵐ [zˡ] zⁱ fʲ ∈ ℤ` for `l ≤ L` and `j ≤ m`. -/
theorem artAlgG_int_coeff_term (f : ℚ⟦X⟧) (d L : ℕ)
    (h : ∀ n ≤ L, ∃ a : ℤ, (d : ℚ) * coeff n f = a) {m j : ℕ} (hj : j ≤ m) (i : ℕ) {l : ℕ}
    (hl : l ≤ L) : (d : ℚ) ^ m * coeff l (X ^ i * f ^ j) ∈ (Int.castRingHom ℚ).range := by
  rw [coeff_X_pow_mul']
  split_ifs with hi
  · rw [← Nat.sub_add_cancel hj, pow_add, mul_assoc]
    refine Subring.mul_mem _ (Subring.pow_mem _ (RingHom.mem_range.mpr ⟨(d : ℤ), by simp⟩) _)
      (artAlgG_int_coeff_pow f d L h j (l - i) (by omega))
  · rw [mul_zero]
    exact Subring.zero_mem _

/-- If `d fₙ ∈ ℤ` for `n ≤ L`, then `dᵐ [zˡ] G ∈ ℤ` for `G = Σ q_{ij} zⁱ fʲ` and `l ≤ L`. -/
theorem artAlgG_int_coeff_series (f : ℚ⟦X⟧) (d L : ℕ)
    (h : ∀ n ≤ L, ∃ a : ℤ, (d : ℚ) * coeff n f = a) (N m : ℕ) (q : ℕ → ℕ → ℤ) {l : ℕ}
    (hl : l ≤ L) : ∃ a : ℤ, (d : ℚ) ^ m * coeff l (artAlgG_series f N m q) = a := by
  have hmem : (d : ℚ) ^ m * coeff l (artAlgG_series f N m q) ∈ (Int.castRingHom ℚ).range := by
    rw [artAlgG_coeff_series, Finset.mul_sum]
    refine Subring.sum_mem _ fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Subring.sum_mem _ fun j hj ↦ ?_
    rw [mul_left_comm]
    exact Subring.mul_mem _ (RingHom.mem_range.mpr ⟨q i j, eq_intCast _ _⟩)
      (artAlgG_int_coeff_term f d L h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) i hl)
  obtain ⟨a, ha⟩ := RingHom.mem_range.mp hmem
  exact ⟨a, by rw [← ha, eq_intCast]⟩

/-- A nonzero rational `γ` with `dᵐ γ ∈ ℤ`, `0 < d ≤ Dᵉ`, satisfies `1 ≤ D^{em} |γ|`. -/
theorem artAlgG_one_le_of_int {γ : ℚ} (hγ : γ ≠ 0) {d D e : ℕ} (hd : 0 < d) (hdD : d ≤ D ^ e)
    {m : ℕ} (hint : ∃ a : ℤ, (d : ℚ) ^ m * γ = a) : (1 : ℝ) ≤ (D : ℝ) ^ (e * m) * |(γ : ℝ)| := by
  obtain ⟨a, ha⟩ := hint
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, mul_eq_zero] at ha
    rcases ha with h | h
    · exact (pow_ne_zero m (Nat.cast_ne_zero.mpr hd.ne')) h
    · exact hγ h
  have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha0
  have h2 : (a : ℝ) = (d : ℝ) ^ m * (γ : ℝ) := by
    have h := congrArg (fun x : ℚ ↦ (x : ℝ)) ha
    push_cast at h
    exact h.symm
  calc (1 : ℝ) ≤ |(a : ℝ)| := h1
    _ = (d : ℝ) ^ m * |(γ : ℝ)| := by rw [h2, abs_mul, abs_pow, Nat.abs_cast]
    _ ≤ (D : ℝ) ^ (e * m) * |(γ : ℝ)| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdD) m

/-! ## Geometric bounds -/

/-- A rational series with `Σ |fₙ| ρⁿ < ∞` (`ρ > 0`) has a geometrically bounded image in
`ℂ⟦X⟧`. -/
theorem artAlgG_geom_of_summable (f : ℚ⟦X⟧) {ρ : ℝ} (hρ : 0 < ρ)
    (hconv : Summable fun n ↦ |((coeff n f : ℚ) : ℝ)| * ρ ^ n) :
    artMerGeom (map (algebraMap ℚ ℂ) f) := by
  refine ⟨∑' n, |((coeff n f : ℚ) : ℝ)| * ρ ^ n, ρ⁻¹, inv_pos.mpr hρ, fun n ↦ ?_⟩
  have h₁ : |((coeff n f : ℚ) : ℝ)| * ρ ^ n ≤ ∑' n, |((coeff n f : ℚ) : ℝ)| * ρ ^ n :=
    hconv.le_tsum n fun j _ ↦ by positivity
  rw [coeff_map, eq_ratCast, Complex.norm_ratCast, inv_pow, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  exact h₁

/-- The powers `fʲ` (`j ≤ m`) of a geometrically bounded series have a common bound
`‖[zˡ] fʲ‖ ≤ C Bˡ` with `C ≥ 0` and `B ≥ 1`. -/
theorem artAlgG_geom_pow_unif {fc : ℂ⟦X⟧} (hf : artMerGeom fc) (m : ℕ) :
    ∃ C B : ℝ, 0 ≤ C ∧ 1 ≤ B ∧ ∀ j ≤ m, ∀ l, ‖coeff l (fc ^ j)‖ ≤ C * B ^ l := by
  induction m with
  | zero =>
    refine ⟨1, 1, zero_le_one, le_rfl, fun j hj l ↦ ?_⟩
    rw [Nat.le_zero.mp hj, pow_zero, coeff_one, one_pow, mul_one]
    split_ifs <;> simp
  | succ m ih =>
    obtain ⟨C, B, hC, hB, h⟩ := ih
    obtain ⟨C', B', hB', h'⟩ := artMer_geom_pow hf (m + 1)
    refine ⟨max C C', max B B', le_max_of_le_left hC, le_max_of_le_left hB, fun j hj l ↦ ?_⟩
    rcases Nat.lt_or_ge j (m + 1) with hjm | hjm
    · calc ‖coeff l (fc ^ j)‖ ≤ C * B ^ l := h j (by omega) l
        _ ≤ max C C' * max B B' ^ l :=
            mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by linarith) (le_max_left _ _) l)
              (by positivity) (le_max_of_le_left hC)
    · obtain rfl : j = m + 1 := by omega
      calc ‖coeff l (fc ^ (m + 1))‖ ≤ C' * B' ^ l := h' l
        _ ≤ max C C' * B' ^ l := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ max C C' * max B B' ^ l :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB'.le (le_max_right _ _) l)
              (le_max_of_le_left hC)

/-! ## Sums of series near `0` -/

/-- `artMerSum` of a finite sum of geometrically bounded series is the sum of the values near
`0`, and the sum is geometrically bounded. -/
theorem artAlgG_sum_finset {ι : Type*} (s : Finset ι) (g : ι → ℂ⟦X⟧)
    (hg : ∀ i ∈ s, artMerGeom (g i)) :
    artMerGeom (∑ i ∈ s, g i) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), artMerSum (∑ i ∈ s, g i) z = ∑ i ∈ s, artMerSum (g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨artMer_mem_conv.mp artMerConv.zero_mem, Filter.Eventually.of_forall fun z ↦ ?_⟩
    simp [artMerSum]
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha]
    refine ⟨artMer_geom_add hga h1, ?_⟩
    filter_upwards [artMerSum_add hga h1, h2] with z hz hz'
    rw [hz, hz', Finset.sum_insert ha]

/-- `artMerSum (fʲ) = (artMerSum f)ʲ` near `0`. -/
theorem artAlgG_sum_pow {fc : ℂ⟦X⟧} (hf : artMerGeom fc) (j : ℕ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), artMerSum (fc ^ j) z = artMerSum fc z ^ j := by
  induction j with
  | zero =>
    refine Filter.Eventually.of_forall fun z ↦ ?_
    have h1 : (1 : ℂ⟦X⟧) = C (1 : ℂ) := by simp
    rw [pow_zero, pow_zero, h1, artMerSum_C]
  | succ j ih =>
    filter_upwards [ih, artMerSum_mul (artMer_geom_pow hf j) hf] with z h1 h2
    rw [pow_succ, h2, h1, pow_succ]

/-- The sum of the monomial `a zⁱ` is `a zⁱ`. -/
theorem artAlgG_sum_monomial (a : ℂ) (i : ℕ) (z : ℂ) : artMerSum (C a * X ^ i) z = a * z ^ i := by
  rw [artMerSum, tsum_eq_single i fun n hn ↦ by simp [hn]]
  simp

/-- Near `0`, the sum of `Σ_{i ≤ N} Σ_{j ≤ m} a_{ij} zⁱ fʲ` is `Σ a_{ij} zⁱ F(z)ʲ` with
`F = artMerSum f`; the double sum is geometrically bounded. -/
theorem artAlgG_sum_double {fc : ℂ⟦X⟧} (hf : artMerGeom fc) (N m : ℕ) (a : ℕ → ℕ → ℂ) :
    artMerGeom (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1),
        C (a i j) * X ^ i * fc ^ j) ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), artMerSum (∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1),
        C (a i j) * X ^ i * fc ^ j) z =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1),
        a i j * z ^ i * artMerSum fc z ^ j := by
  have hmon : ∀ i j, artMerGeom (C (a i j) * X ^ i) := fun i j ↦
    artMer_geom_mul (artMer_geom_C _) (artMer_geom_pow artMer_geom_X i)
  have hterm : ∀ i j, artMerGeom (C (a i j) * X ^ i * fc ^ j) := fun i j ↦
    artMer_geom_mul (hmon i j) (artMer_geom_pow hf j)
  have hinner := fun i ↦ artAlgG_sum_finset (Finset.range (m + 1))
    (fun j ↦ C (a i j) * X ^ i * fc ^ j) fun j _ ↦ hterm i j
  obtain ⟨hG, hev⟩ := artAlgG_sum_finset (Finset.range (N + 1)) _ fun i _ ↦ (hinner i).1
  refine ⟨hG, ?_⟩
  have h2 := (Filter.eventually_all_finset (Finset.range (N + 1))).mpr fun i _ ↦ (hinner i).2
  have h3 := (Filter.eventually_all_finset (Finset.range (m + 1))).mpr
    fun j _ ↦ artAlgG_sum_pow hf j
  have h4 := (Filter.eventually_all_finset (Finset.range (N + 1))).mpr fun i _ ↦
    (Filter.eventually_all_finset (Finset.range (m + 1))).mpr fun j _ ↦
      artMerSum_mul (hmon i j) (artMer_geom_pow hf j)
  filter_upwards [hev, h2, h3, h4] with z hz1 hz2 hz3 hz4
  rw [hz1]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hz2 i hi]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hz4 i hi j hj, artAlgG_sum_monomial, hz3 j hj]

/-- A geometrically bounded series vanishing below order `t` sums to `zᵗ g(z)` near `0`, with
`g` analytic at `0` and `g(0) = [zᵗ]`. -/
theorem artAlgG_factor {Gc : ℂ⟦X⟧} (hG : artMerGeom Gc) {t : ℕ}
    (ht : ∀ l < t, coeff l Gc = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = coeff t Gc ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), artMerSum Gc z = z ^ t * g z := by
  obtain ⟨H, hH⟩ := X_pow_dvd_iff.mpr ht
  have hcoeff : ∀ n, coeff n H = coeff (n + t) Gc := fun n ↦ by
    rw [hH, coeff_X_pow_mul']
    simp
  have hHg : artMerGeom H := by
    obtain ⟨C, B, hB, h⟩ := hG
    refine ⟨C * B ^ t, B, hB, fun n ↦ ?_⟩
    rw [hcoeff, mul_assoc, ← pow_add, add_comm t]
    exact h (n + t)
  refine ⟨artMerSum H, (artMer_hasFPowerSeriesAt H hHg).analyticAt, ?_, ?_⟩
  · rw [artMerSum, tsum_eq_single 0 fun n hn ↦ by simp [hn], pow_zero, mul_one, hcoeff,
      zero_add]
  · have hX : ∀ z : ℂ, artMerSum (X ^ t) z = z ^ t := fun z ↦ by
      have h1 : (X ^ t : ℂ⟦X⟧) = C 1 * X ^ t := by simp
      rw [h1, artAlgG_sum_monomial, one_mul]
    filter_upwards [artMerSum_mul (artMer_geom_pow artMer_geom_X t) hHg] with z hz
    rw [hH, hz, hX]

/-! ## Siegel's lemma and the relation -/

/-- **Siegel's lemma for `T` equations in `2T = (N + 1)(m + 1)` unknowns.** If the integers
`e l i j` (`l < T`, `i ≤ N`, `j ≤ m`) satisfy `|e l i j| ≤ E`, there are integers `q_{ij}`, not
all zero for `i ≤ N, j ≤ m`, with `|q_{ij}| ≤ 2T max(1, E)` and
`Σ_{i ≤ N} Σ_{j ≤ m} e l i j q_{ij} = 0` for every `l < T`. -/
theorem artAlgG_siegel_box (T N m : ℕ) (hcard : 2 * T = (N + 1) * (m + 1))
    (e : ℕ → ℕ → ℕ → ℤ) (E : ℝ) (he : ∀ l < T, ∀ i ≤ N, ∀ j ≤ m, |(e l i j : ℝ)| ≤ E) :
    ∃ q : ℕ → ℕ → ℤ, (∃ i ≤ N, ∃ j ≤ m, q i j ≠ 0) ∧
      (∀ i j, |(q i j : ℝ)| ≤ 2 * T * max 1 E) ∧
      ∀ l < T, ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1), e l i j * q i j = 0 := by
  classical
  set s : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (m + 1) with hs
  set A : Matrix (Fin T) s ℤ := Matrix.of fun l p ↦ e l p.1.1 p.1.2 with hA
  have hcs : Fintype.card s = 2 * T := by
    rw [Fintype.card_coe, hs, Finset.card_product, Finset.card_range, Finset.card_range, hcard]
  have hT : 0 < T := by
    have : 0 < (N + 1) * (m + 1) := Nat.mul_pos N.succ_pos m.succ_pos
    omega
  obtain ⟨t, ht0, htA, htn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
    (by rw [hcs, Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; exact hT)
  have hexp : ((Fintype.card (Fin T) : ℝ) / ((Fintype.card s : ℝ) - Fintype.card (Fin T))) =
      1 := by
    rw [hcs, Fintype.card_fin]
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    push_cast
    rw [div_eq_one_iff_eq (by linarith)]
    ring
  rw [hexp, Real.rpow_one, hcs] at htn
  have hAn : ‖A‖ ≤ max 1 E := by
    refine (Matrix.norm_le_iff (by positivity)).mpr fun l p ↦ ?_
    have hp := Finset.mem_product.mp p.2
    rw [hA, Matrix.of_apply, Int.norm_eq_abs]
    exact (he l l.2 _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.1)) _
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp.2))).trans (le_max_right _ _)
  have hbound : ((2 * T : ℕ) : ℝ) * max 1 ‖A‖ ≤ 2 * T * max 1 E := by
    push_cast
    exact mul_le_mul_of_nonneg_left (max_le (le_max_left _ _) hAn) (by positivity)
  set q : ℕ → ℕ → ℤ := fun i j ↦ if h : (i, j) ∈ s then t ⟨(i, j), h⟩ else 0 with hq
  refine ⟨q, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply ht0
    funext p
    obtain ⟨⟨i, j⟩, hp⟩ := p
    have hp' := Finset.mem_product.mp hp
    have h := hcon i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)) j
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.2))
    simp only [hq, hp, ↓reduceDIte] at h
    exact h
  · intro i j
    simp only [hq]
    split_ifs with h
    · have h1 := norm_le_pi_norm t ⟨(i, j), h⟩
      rw [Int.norm_eq_abs] at h1
      exact h1.trans (htn.trans hbound)
    · rw [Int.cast_zero, abs_zero]
      positivity
  · intro l hl
    have h := congrFun htA ⟨l, hl⟩
    simp only [Matrix.mulVec, dotProduct, hA, Matrix.of_apply, Pi.zero_apply] at h
    rw [← Finset.sum_product (f := fun p : ℕ × ℕ ↦ e l p.1 p.2 * q p.1 p.2), ← hs,
      ← Finset.sum_coe_sort s, ← h]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [hq, p.2]

/-- The polynomial algebra map `ℂ[X] → ℂ⟦X⟧` is the coercion. -/
theorem artAlgG_algebraMap_eq_coe (p : ℂ[X]) : algebraMap ℂ[X] ℂ⟦X⟧ p = (p : ℂ⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

/-- **A nonzero relation gives algebraicity.** If `Σ_{i ≤ N} Σ_{j ≤ m} q_{ij} zⁱ fʲ = 0` with
some `q_{ij} ≠ 0` (`i ≤ N`, `j ≤ m`), then `f` is algebraic over `ℂ[X]` in `ℂ⟦X⟧`. -/
theorem artAlgG_isAlgebraic_of_series (f : ℚ⟦X⟧) (N m : ℕ) (q : ℕ → ℕ → ℤ)
    (hq : ∃ i ≤ N, ∃ j ≤ m, q i j ≠ 0) (hG : artAlgG_series f N m q = 0) :
    IsAlgebraic ℂ[X] (map (algebraMap ℚ ℂ) f) := by
  classical
  set P : ℕ → ℂ[X] := fun j ↦
    ∑ i ∈ Finset.range (N + 1), Polynomial.C (q i j : ℂ) * Polynomial.X ^ i with hP
  set p : ℂ[X][X] :=
    ∑ j ∈ Finset.range (m + 1), Polynomial.C (P j) * Polynomial.X ^ j with hp
  refine ⟨p, ?_, ?_⟩
  · obtain ⟨i, hi, j, hj, hij⟩ := hq
    intro hp0
    apply hij
    have h1 : p.coeff j = P j := by
      rw [hp, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      simp [Nat.lt_succ_iff.mpr hj]
    have h2 : (P j).coeff i = (q i j : ℂ) := by
      rw [hP, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_ite_eq]
      simp [Nat.lt_succ_iff.mpr hi]
    rw [hp0, Polynomial.coeff_zero] at h1
    rw [← h1, Polynomial.coeff_zero] at h2
    exact_mod_cast h2.symm
  · have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hG
    rw [map_zero] at hmap
    rw [← hmap, hp, artAlgG_series]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      artAlgG_algebraMap_eq_coe, hP, map_X, map_intCast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coe_X]

end Ising3D
