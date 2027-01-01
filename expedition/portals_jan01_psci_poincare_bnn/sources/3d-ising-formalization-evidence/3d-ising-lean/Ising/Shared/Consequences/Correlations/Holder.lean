import Ising.Shared.Foundations.PressureSeries

/-!
# The Hölder remark: statement C46 of `Challenge_full.lean`
-/

namespace Ising3D

/-- A monomial in three variables maps to `t ^ n` under `x, y, z ↦ t` iff its degree is `n`. -/
theorem mapDomain_unit_eq_single_iff (m : Fin 3 →₀ ℕ) (n : ℕ) :
    Finsupp.mapDomain (fun _ : Fin 3 ↦ ()) m = Finsupp.single () n ↔ m.degree = n := by
  rw [Finsupp.unique_ext_iff, Finsupp.single_eq_same, ← Finsupp.degree_mapDomain (fun _ ↦ ()) m,
    Finsupp.degree_eq_sum, Fintype.sum_unique]

/-- The coefficients of a power series invariant under all permutations of the variables are
invariant under permuting the exponents. -/
theorem coeff_domCongr_of_symm (g : MvPowerSeries (Fin 3) ℂ)
    (hsymm : ∀ σ : Equiv.Perm (Fin 3), MvPowerSeries.rename σ g = g)
    (σ : Equiv.Perm (Fin 3)) (m : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.domCongr σ m) g = MvPowerSeries.coeff m g := by
  have h : MvPowerSeries.coeff (Finsupp.embDomain σ.toEmbedding m) (MvPowerSeries.rename σ g) =
      MvPowerSeries.coeff m g :=
    MvPowerSeries.coeff_embDomain_rename σ.toEmbedding g m
  have he : Finsupp.domCongr σ m = Finsupp.embDomain σ.toEmbedding m := by
    ext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [show σ i = σ.toEmbedding i from rfl, Finsupp.embDomain_apply_self]
    simp
  rw [he, ← h, hsymm σ]

/-- **C46** (Hölder remark, §2): absolute convergence of a symmetric Taylor series at a positive
point `(q₀, u₀, v₀)` forces convergence of its diagonal on the disc of radius the geometric mean
`(q₀ u₀ v₀)^{1/3}`. -/
theorem diagonal_summable_of_symm (g : MvPowerSeries (Fin 3) ℂ)
    (hsymm : ∀ σ : Equiv.Perm (Fin 3), MvPowerSeries.rename σ g = g)
    (r : Fin 3 → ℝ) (hr : ∀ i, 0 < r i)
    (hsum : Summable fun m : Fin 3 →₀ ℕ ↦ ‖MvPowerSeries.coeff m g‖ * ∏ i, r i ^ m i)
    (t : ℂ) (ht : ‖t‖ ≤ (r 0 * r 1 * r 2) ^ ((1 : ℝ) / 3)) :
    Summable fun n : ℕ ↦
      PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) g) * t ^ n := by
  set ρ : ℝ := (r 0 * r 1 * r 2) ^ ((1 : ℝ) / 3) with hρ
  have hP : 0 ≤ r 0 * r 1 * r 2 := by
    have := hr 0; have := hr 1; have := hr 2; positivity
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hP _
  have hρ3 : ρ ^ 3 = r 0 * r 1 * r 2 := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hP]
    norm_num
  have hperm : ∀ σ : Equiv.Perm (Fin 3), Summable fun m : Fin 3 →₀ ℕ ↦
      ‖MvPowerSeries.coeff m g‖ * ∏ i, r (σ i) ^ m i := by
    intro σ
    refine (hsum.comp_injective (Finsupp.domCongr σ).injective).congr fun m ↦ ?_
    rw [Function.comp_apply, coeff_domCongr_of_symm g hsymm]
    simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    congr 1
    rw [← Equiv.prod_comp σ]
    simp
  set c : Equiv.Perm (Fin 3) := finRotate 3 with hc
  have hbound : ∀ m : Fin 3 →₀ ℕ, ρ ^ m.degree ≤
      ∏ i, r i ^ m i + ∏ i, r (c i) ^ m i + ∏ i, r (c.symm i) ^ m i := by
    intro m
    have hx : 0 ≤ ∏ i, r i ^ m i := Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr i).le _
    have hy : 0 ≤ ∏ i, r (c i) ^ m i := Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr _).le _
    have hz : 0 ≤ ∏ i, r (c.symm i) ^ m i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr _).le _
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    calc (ρ ^ m.degree) ^ 3
        = (∏ i, r i ^ m i) * (∏ i, r (c i) ^ m i) * ∏ i, r (c.symm i) ^ m i := by
          rw [← pow_mul, mul_comm, pow_mul, hρ3, Finsupp.degree_eq_sum]
          have h0 : finRotate 3 0 = 1 := by decide
          have h1 : finRotate 3 1 = 2 := by decide
          have h2 : finRotate 3 2 = 0 := by decide
          have h0' : (finRotate 3).symm 0 = 2 := by decide
          have h1' : (finRotate 3).symm 1 = 0 := by decide
          have h2' : (finRotate 3).symm 2 = 1 := by decide
          simp only [Fin.prod_univ_three, Fin.sum_univ_three, hc, h0, h1, h2, h0', h1', h2']
          ring
      _ ≤ (∏ i, r i ^ m i + ∏ i, r (c i) ^ m i + ∏ i, r (c.symm i) ^ m i) *
          (∏ i, r i ^ m i + ∏ i, r (c i) ^ m i + ∏ i, r (c.symm i) ^ m i) *
          (∏ i, r i ^ m i + ∏ i, r (c i) ^ m i + ∏ i, r (c.symm i) ^ m i) :=
          mul_le_mul (mul_le_mul (by linarith) (by linarith) hy (by positivity)) (by linarith) hz
            (by positivity)
      _ = _ := by ring
  have hh : Summable fun m : Fin 3 →₀ ℕ ↦ ‖MvPowerSeries.coeff m g‖ * ρ ^ m.degree := by
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
      ((hsum.add (hperm c)).add (hperm c.symm))
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hbound m) (norm_nonneg _)
  have hF : Summable fun m : Fin 3 →₀ ℕ ↦ MvPowerSeries.coeff m g * t ^ m.degree := by
    refine Summable.of_norm_bounded hh fun m ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) ht _) (norm_nonneg _)
  refine (hF.hasSum.tsum_fiberwise Finsupp.degree).summable.congr fun n ↦ ?_
  rw [tsum_subtype (Finsupp.degree ⁻¹' {n}) fun m ↦ MvPowerSeries.coeff m g * t ^ m.degree,
    PowerSeries.coeff_def (s := Finsupp.single () n) (n := n) (by simp),
    MvPowerSeries.coeff_rename, Finset.sum_mul]
  refine (tsum_eq_sum ?_).trans (Finset.sum_congr rfl fun m hm ↦ ?_)
  · intro m hm
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      mapDomain_unit_eq_single_iff] at hm
    exact Set.indicator_of_notMem hm _
  · rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
      mapDomain_unit_eq_single_iff] at hm
    rw [Set.indicator_of_mem (show m ∈ Finsupp.degree ⁻¹' {n} from hm), hm]

end Ising3D
