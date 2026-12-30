import AbcConjecture.NumberFields.AllDegrees.Vojta.FromProductFormula
import AbcConjecture.NumberFields.HeightInequalities.Uniformiser.BoundedHeight

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta
open NumberField Module AbcNumberFields.UniformInequality
open scoped nonZeroDivisors

namespace UniformiserOf

variable {F : Type} [Field F] [NumberField F]

theorem house_le_of_forall_le (x : F) (B : ℝ) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact h _

theorem logRootDisc_nonneg : 0 ≤ logRootDisc F :=
  div_nonneg AbcNumberFields.Free.UniformiserInFieldOf.log_abs_discr_nonneg (Nat.cast_nonneg _)

theorem log_coverRadius_le : Real.log (coverRadius F) ≤ 2 * fieldError F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hL := logRootDisc_nonneg (F := F)
  have hl := Real.log_nonneg hd
  have h2 := Real.log_two_lt_d9
  rw [coverRadius, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow, fieldError]
  push_cast
  nlinarith

theorem two_le_coverRadius : 2 ≤ coverRadius F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have he : 1 ≤ Real.exp (logRootDisc F) := Real.one_le_exp logRootDisc_nonneg
  have hd2 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  rw [coverRadius]
  nlinarith

end UniformiserOf

open AbcNumberFields.Free.UniformiserInFieldOf UniformiserOf in
theorem uniformiserOf : UniformiserOf := by
  intro hCov F _ _ n A hA hfin hn
  classical
  have hn0 : ∀ w, 0 ≤ n w := fun w => (hn w).elim (fun h => h.ge) (fun h => (log_absNorm_pos w).le.trans h)
  set T := hfin.toFinset with hT
  have hsum : ∑ᶠ w, n w = ∑ w ∈ T, n w := finsum_eq_sum _ hfin
  have hsum0 : 0 ≤ ∑ᶠ w, n w := finsum_nonneg hn0
  have hd1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
  have hd : (0 : ℝ) < finrank ℚ F := by linarith
  have hE : 0 ≤ fieldError F :=
    add_nonneg (by linarith [Real.log_nonneg hd1]) (logRootDisc_nonneg (F := F))
  have hrhs : 0 ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := div_nonneg (by linarith) hd.le
  by_cases hTe : T = ∅
  · refine ⟨1, ∅, one_ne_zero, ?_, by simp, ?_, ?_⟩
    · have h1 : lh (1 : 𝓞 F) = 0 := by
        rw [lh, max_eq_left (house_le_of_forall_le _ _ fun w => by simp), Real.log_one]
      rw [h1]
      linarith
    · intro w _
      left
      by_contra h
      have hw : w ∈ T := hfin.mem_toFinset.mpr h
      rw [hTe] at hw
      exact absurd hw (Finset.notMem_empty w)
    · rw [Finset.sum_empty]
      exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  set k : FinitePlace F → ℕ := fun w =>
    ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ with hk
  choose a ha ha' using fun w => exists_mem_pow_notMem w (k w)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun w => w.maximalIdeal.asIdeal)
    (fun w => k w + 1) (fun w _ => w.maximalIdeal.prime)
    (fun i _ j _ hij h => hij (FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext h)))
    (fun w => a w)
  set J : Ideal (𝓞 F) := ∏ w ∈ T, w.maximalIdeal.asIdeal ^ (k w + 1) with hJ
  have hJ0 : J ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun w _ => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.maximalIdeal.ne_bot)
  have hJle : ∀ w ∈ T, J ≤ w.maximalIdeal.asIdeal ^ (k w + 1) := fun w hw =>
    Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.maximalIdeal.asIdeal ^ (k v + 1)) hw)
  have hx1 : (1 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => hJ0 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  set N₀ : ℝ := (Ideal.absNorm J : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹) with hN₀
  have hN₀1 : 1 ≤ N₀ := Real.one_le_rpow hx1 (inv_nonneg.mpr hd.le)
  have hprod : ∏ w : InfinitePlace F, N₀ ^ w.mult = (Ideal.absNorm J : ℝ) := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq,
      Real.rpow_inv_natCast_pow (by linarith) finrank_pos.ne']
  have hJ0' : (J : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := (FractionalIdeal.coeIdeal_ne_zero).mpr hJ0
  obtain ⟨u', hu', hcl⟩ := hCov F (J : FractionalIdeal (𝓞 F)⁰ F) (fun _ => N₀) hJ0' (fun _ => by linarith)
    (by rw [FractionalIdeal.coeIdeal_absNorm, hprod, Rat.cast_natCast]) (mixedEmbedding F (y : F))
  obtain ⟨j, hj, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu'
  set z : 𝓞 F := y - j with hz
  have hzw : ∀ w ∈ T, z ∈ w.maximalIdeal.asIdeal ^ k w ∧ z ∉ w.maximalIdeal.asIdeal ^ (k w + 1) := by
    intro w hw
    have hy' := mem_pow_of_sub_mem _ _ (ha w) (ha' w) (hy w hw)
    apply mem_pow_of_sub_mem _ _ hy'.1 hy'.2
    have hzy : z - y = -j := by rw [hz]; ring
    rw [hzy]
    exact neg_mem (hJle w hw hj)
  have hzinf : ∀ w : InfinitePlace F, w (z : F) ≤ coverRadius F * N₀ := by
    intro w
    have h := hcl w
    have e : ((z : 𝓞 F) : F) = (y : F) - algebraMap (𝓞 F) F j := by rw [hz]; push_cast; rfl
    rwa [← map_sub, mixedEmbedding.normAtPlace_apply, ← e] at h
  obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
  have hz0 : z ≠ 0 := by
    intro h0
    exact (hzw w₀ hw₀).2 (h0 ▸ Ideal.zero_mem _)
  have hval : ∀ w ∈ T, w (z : F) = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k w)⁻¹ :=
    fun w hw => apply_eq_of_mem_pow w z _ (hzw w hw).1 (hzw w hw).2
  have hlog : ∀ w ∈ T, -Real.log (w (z : F)) = k w * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
    intro w hw
    rw [hval w hw, Real.log_inv, Real.log_pow, neg_neg]
  have hpos : ∀ w ∈ T, 0 < n w := fun w hw =>
    lt_of_le_of_ne (hn0 w) (Ne.symm (hfin.mem_toFinset.mp hw))
  have norms_le_uniformBound : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w := fun w hw =>
    (hn w).resolve_left (hpos w hw).ne'
  have hb := fun w (hw : w ∈ T) => ceil_bounds hA (hpos w hw) (log_absNorm_pos w)
  have hk1 : ∀ w ∈ T, 1 ≤ k w := fun w hw =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos (hpos w hw) (by
      have := log_absNorm_pos w
      have : (0 : ℝ) < A := by exact_mod_cast hA
      positivity))).ne'
  refine ⟨z, T.filter fun w => 2 ≤ k w, hz0, ?_, ?_, ?_, ?_⟩
  · have hlogJ : Real.log (Ideal.absNorm J : ℝ) ≤ 3 * ∑ᶠ w, n w := by
      rw [hJ, map_prod]
      simp_rw [map_pow]
      rw [Nat.cast_prod, Real.log_prod (fun w _ => by
        have := two_le_absNorm w
        exact_mod_cast pow_ne_zero _ (by omega : Ideal.absNorm w.maximalIdeal.asIdeal ≠ 0)), hsum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      exact (hb w hw).2.1 (norms_le_uniformBound w hw)
    have hμ := two_le_coverRadius (F := F)
    have hlh : lh z ≤ Real.log (coverRadius F) + Real.log N₀ := by
      rw [lh, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by positivity) (max_le (by nlinarith) (house_le_of_forall_le _ _ hzinf))
    have hN : Real.log N₀ ≤ 3 * (∑ᶠ w, n w) / finrank ℚ F := by
      rw [hN₀, Real.log_rpow (by linarith), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hlogJ hd.le
    linarith [log_coverRadius_le (F := F)]
  · intro w hw
    obtain ⟨hwT, hk2⟩ := Finset.mem_filter.mp hw
    refine ⟨?_, ?_⟩
    · rw [hval w hwT]
      apply inv_lt_one_of_one_lt₀
      apply one_lt_pow₀ _ (by omega)
      have := two_le_absNorm w
      exact_mod_cast (show 1 < Ideal.absNorm w.maximalIdeal.asIdeal by omega)
    · rw [hlog w hwT]
      exact (hb w hwT).1
  · intro w hw
    by_cases hwT : w ∈ T
    · right
      have hk2 : k w = 1 := by
        have := hk1 w hwT
        by_contra h
        exact hw (Finset.mem_filter.mpr ⟨hwT, by omega⟩)
      refine ⟨by rw [hval w hwT, hk2, pow_one], ?_⟩
      have := (hb w hwT).1
      rw [show ⌈n w / (A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))⌉₊ = 1 from hk2] at this
      simpa using this
    · left
      by_contra h
      exact hwT (hfin.mem_toFinset.mpr h)
  · calc ∑ w ∈ T.filter (fun w => 2 ≤ k w), -Real.log (w (z : F))
        ≤ ∑ w ∈ T.filter (fun w => 2 ≤ k w), 2 * n w / A := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨hwT, hk2⟩ := Finset.mem_filter.mp hw
          rw [hlog w hwT]
          exact (hb w hwT).2.2 hk2
      _ ≤ ∑ w ∈ T, 2 * n w / A :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => div_nonneg (by linarith [hn0 w]) (Nat.cast_nonneg _))
      _ = 2 * (∑ᶠ w, n w) / A := by
          rw [hsum, Finset.mul_sum, Finset.sum_div]

end AbcNumberFields.DegreeFree.Vojta
