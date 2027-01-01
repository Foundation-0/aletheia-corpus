import Ising.PaperII.Moments.Tori.FoldProduct
import Ising.PaperII.Moments.Tori.Pressure

/-!
# Stage ExAH: from the fold product to the pressure in a field (weak convergence suffices)

Tex 646-651 of `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`: "From
(ons:field-partition) and (ons:fold-product), with `u = tanh h` and `4s = sech² h = 1 - u²`, the
finite-volume pressure has the following limit: (ons:field-pressure). For `h > 0` the integrand
is continuous and bounded on `[0,1]`, so weak convergence suffices. The same surface-to-volume
argument identifies the periodic and open-boundary bulk pressures in a uniform field."

* `exAH_torus_pressure_fold`: for even `L`, `K ≥ 0` and `h ≠ 0`,
  `N_L^{-1} log Z_{T_L}(K, h) = 3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_{L,K}(λ)`
  (the finite-volume pressure, from the field partition and the fold product).
* `exAH_log_integral_tendsto`: for `h ≠ 0` the integrand `λ ↦ log(1 - λ sech² h)` is bounded
  and continuous on `[0, 1]`, so `∫ log(1 - λ sech² h) dν_{L,K} → ∫ log(1 - λ sech² h) dν_K`
  along every sequence of sides tending to infinity.
* `exAH_field_pressure` (ons:field-pressure): for `K ≥ 0` and `h ≠ 0`,
  `ψ₃(K, h) = 3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_K(λ)`, with
  `ψ₃(K, h) = pressure (fun _ ↦ K) h` the open-boundary bulk pressure of the library and `ν_K`
  the thermodynamic measure. This is the paper's own derivation (torus, fold product, weak
  convergence, torus pressure equal to the bulk pressure); `sech² h` is written
  `1 / cosh h ^ 2`.
-/

open Polynomial MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The logarithm of a product of positive reals is the sum of the logarithms. -/
theorem exAH_log_multiset_prod (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    0 < s.prod ∧ Real.log s.prod = (s.map Real.log).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨hp, hl⟩ := ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have ha := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, Real.log_mul ha.ne' hp.ne', hl]
    exact ⟨mul_pos ha hp, rfl⟩

/-- With `t = e^{-2h}`: `(1 + t)² - 4 λ t = (1 + t)² (1 - λ sech² h)`. -/
theorem exAH_fold_factor (h l : ℝ) :
    (1 + Real.exp (-2 * h)) ^ 2 - 4 * l * Real.exp (-2 * h) =
      (1 + Real.exp (-2 * h)) ^ 2 * (1 - l / Real.cosh h ^ 2) := by
  have hu : 0 < Real.exp (-h) := Real.exp_pos _
  have h1 : Real.exp (-2 * h) = Real.exp (-h) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have h2 : Real.cosh h = (1 + Real.exp (-h) ^ 2) / (2 * Real.exp (-h)) := by
    rw [Real.cosh_eq, Real.exp_neg]
    have := Real.exp_pos h
    field_simp
  have h3 : 0 < 1 + Real.exp (-h) ^ 2 := by positivity
  rw [h1, h2]
  field_simp
  ring

/-- `h + log(1 + e^{-2h}) = log(2 cosh h)`. -/
theorem exAH_log_two_cosh (h : ℝ) :
    h + Real.log (1 + Real.exp (-2 * h)) = Real.log (2 * Real.cosh h) := by
  have h1 : 2 * Real.cosh h = Real.exp h * (1 + Real.exp (-2 * h)) := by
    rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add]
    ring_nf
  have h2 : 0 < 1 + Real.exp (-2 * h) := by positivity
  rw [h1, Real.log_mul (Real.exp_pos h).ne' h2.ne', Real.log_exp]

/-- For `h ≠ 0` and `0 ≤ λ ≤ 1`, `1 - λ sech² h ≥ 1 - sech² h > 0`. -/
theorem exAH_one_sub_pos (h : ℝ) (hh : h ≠ 0) (l : ℝ) (hl1 : l ≤ 1) :
    0 < 1 - 1 / Real.cosh h ^ 2 ∧ 1 - 1 / Real.cosh h ^ 2 ≤ 1 - l / Real.cosh h ^ 2 := by
  have hc : 1 < Real.cosh h := Real.one_lt_cosh.2 hh
  have hc2 : 1 < Real.cosh h ^ 2 := by nlinarith
  have hpos : 0 < Real.cosh h ^ 2 := by positivity
  constructor
  · rw [sub_pos, div_lt_one hpos]
    exact hc2
  · have : l / Real.cosh h ^ 2 ≤ 1 / Real.cosh h ^ 2 := div_le_div_of_nonneg_right hl1 hpos.le
    linarith

/-- **The finite-volume pressure through the folded zeros.** For even `L`, `K ≥ 0` and `h ≠ 0`,
`N_L^{-1} log Z_{T_L}(K, h) = 3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_{L,K}(λ)`. -/
theorem exAH_torus_pressure_fold (L : ℕ) [NeZero L] (hL : Even L) (K : ℝ) (hK : 0 ≤ K)
    (h : ℝ) (hh : h ≠ 0) :
    Real.log (exAH_Z L K h) / (L : ℝ) ^ 3 = 3 * K + Real.log (2 * Real.cosh h) +
      (1 / 2) * ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAH_nuL L K) := by
  obtain ⟨Λ, hcard, hΛ, -, hQR, hfold⟩ := exAH_fold_product L hL K hK
  set t : ℝ := Real.exp (-2 * h) with ht
  have ht1 : 0 < 1 + t := by positivity
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hev : (exAH_QR L K).eval t =
      (Λ.map fun l ↦ (1 + t) ^ 2 * (1 - l / Real.cosh h ^ 2)).prod := by
    rw [hQR, eval_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun l _ ↦ ?_)
    simp only [Function.comp_apply, eval_sub, eval_pow, eval_add, eval_one, eval_X, eval_mul,
      eval_C]
    exact exAH_fold_factor h l
  have hpos : ∀ x ∈ Λ.map (fun l ↦ (1 + t) ^ 2 * (1 - l / Real.cosh h ^ 2)), 0 < x := by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.1 hx
    have h1 := exAH_one_sub_pos h hh l (hΛ l hl).2
    exact mul_pos (by positivity) (lt_of_lt_of_le h1.1 h1.2)
  obtain ⟨hprodpos, hlog⟩ := exAH_log_multiset_prod _ hpos
  have hlogterm : ∀ l ∈ Λ, Real.log ((1 + t) ^ 2 * (1 - l / Real.cosh h ^ 2)) =
      2 * Real.log (1 + t) + Real.log (1 - l / Real.cosh h ^ 2) := by
    intro l hl
    have h1 := exAH_one_sub_pos h hh l (hΛ l hl).2
    rw [Real.log_mul (by positivity) (lt_of_lt_of_le h1.1 h1.2).ne', Real.log_pow]
    push_cast
    ring
  have hsum : Real.log ((exAH_QR L K).eval t) =
      (L : ℝ) ^ 3 * Real.log (1 + t) +
        (Λ.map fun l ↦ Real.log (1 - l / Real.cosh h ^ 2)).sum := by
    have hmap : (Λ.map fun l ↦ (1 + t) ^ 2 * (1 - l / Real.cosh h ^ 2)).map Real.log =
        Λ.map fun l ↦ 2 * Real.log (1 + t) + Real.log (1 - l / Real.cosh h ^ 2) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun l hl ↦ hlogterm l hl
    rw [hev, hlog, hmap, Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate,
      hcard, nsmul_eq_mul]
    have heven : (2 : ℝ) * ((L ^ 3 / 2 : ℕ) : ℝ) = (L : ℝ) ^ 3 := by
      have h2 : 2 * (L ^ 3 / 2) = L ^ 3 :=
        Nat.mul_div_cancel' (even_iff_two_dvd.1 (hL.pow_of_ne_zero (by norm_num)))
      exact_mod_cast h2
    linear_combination Real.log (1 + t) * heven
  have hint : ∫ x, Real.log (1 - x / Real.cosh h ^ 2) ∂(exAH_nuL L K) =
      2 * (Λ.map fun l ↦ Real.log (1 - l / Real.cosh h ^ 2)).sum / (L : ℝ) ^ 3 := by
    rw [exAH_integral_nuL]
    congr 1
    have h3 : ((exAH_zeros L K).map fun ζ ↦ Real.log (1 - exAH_fold ζ / Real.cosh h ^ 2)) =
        ((exAH_zeros L K).map exAH_fold).map fun l ↦ Real.log (1 - l / Real.cosh h ^ 2) := by
      rw [Multiset.map_map]
      rfl
    rw [h3, hfold, Multiset.map_add, Multiset.sum_add]
    ring
  have hevpos : 0 < (exAH_QR L K).eval t := by
    rw [hev]
    exact hprodpos
  rw [exAH_field_partition, Real.log_mul (Real.exp_pos _).ne' hevpos.ne', Real.log_exp, hsum,
    hint, ← exAH_log_two_cosh]
  generalize (Λ.map fun l ↦ Real.log (1 - l / Real.cosh h ^ 2)).sum = S
  generalize Real.log (1 + t) = A
  have hL1 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  field_simp
  ring

/-- **Weak convergence suffices.** For `h ≠ 0` the integrand `λ ↦ log(1 - λ sech² h)` is bounded
and continuous on `[0, 1]`; hence, for `K ≥ 0` and every sequence of sides tending to infinity,
`∫ log(1 - λ sech² h) dν_{L,K} → ∫ log(1 - λ sech² h) dν_K`. -/
theorem exAH_log_integral_tendsto (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : h ≠ 0) (ℓ : ℕ → ℕ)
    [∀ j, NeZero (ℓ j)] (hℓ : Tendsto ℓ atTop atTop) :
    Tendsto (fun j ↦ ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAH_nuL (ℓ j) K)) atTop
      (𝓝 (∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAH_nu K))) := by
  set g : ℝ → ℝ := fun x ↦ 1 - max 0 (min x 1) / Real.cosh h ^ 2 with hg
  have hgb : ∀ x, 0 < 1 - 1 / Real.cosh h ^ 2 ∧ 1 - 1 / Real.cosh h ^ 2 ≤ g x ∧ g x ≤ 1 := by
    intro x
    have h1 := exAH_one_sub_pos h hh (max 0 (min x 1)) (max_le zero_le_one (min_le_right _ _))
    refine ⟨h1.1, h1.2, ?_⟩
    have : 0 ≤ max 0 (min x 1) / Real.cosh h ^ 2 :=
      div_nonneg (le_max_left _ _) (by positivity)
    simp only [hg]
    linarith
  have hgc : Continuous g := by
    simp only [hg]
    fun_prop
  have hcont : Continuous fun x ↦ Real.log (g x) :=
    hgc.log fun x ↦ (lt_of_lt_of_le (hgb x).1 (hgb x).2.1).ne'
  set f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ Real.log (g x))
    hcont (-Real.log (1 - 1 / Real.cosh h ^ 2)) (fun x ↦ by
      obtain ⟨h0, h1, h2⟩ := hgb x
      rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (h0.trans_le h1).le h2), neg_le_neg_iff]
      exact Real.log_le_log h0 h1) with hf
  have hcongr : ∀ ν : Measure ℝ, ν (Set.Icc 0 1)ᶜ = 0 →
      ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂ν = ∫ t, f t ∂ν := by
    intro ν hν
    refine integral_congr_ae ?_
    filter_upwards [exAB_ae_mem ν hν] with x hx
    simp only [hf, hg, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (exAH_nu_tendsto_seq K hK ℓ hℓ) f
  rw [hcongr _ (exAH_nu_support K)]
  refine hT.congr fun j ↦ ?_
  exact (hcongr _ (exAH_nuL_support (ℓ j) K hK)).symm

/-- **(ons:field-pressure), by the paper's torus route.** For `K ≥ 0` and `h ≠ 0`,
`ψ₃(K, h) = 3K + log(2 cosh h) + ½ ∫ log(1 - λ sech² h) dν_K(λ)`, where `ψ₃(K, h)` is the bulk
pressure in a field of the library (open boundary) and `ν_K` the thermodynamic measure. -/
theorem exAH_field_pressure (K : ℝ) (hK : 0 ≤ K) (h : ℝ) (hh : h ≠ 0) :
    pressure (fun _ ↦ K) h = 3 * K + Real.log (2 * Real.cosh h) +
      (1 / 2) * ∫ t, Real.log (1 - t / Real.cosh h ^ 2) ∂(exAH_nu K) := by
  have hseq : Tendsto (fun m : ℕ ↦ 2 * m + 4) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m + 4 by omega) tendsto_id
  have h1 := exAH_torus_field_pressure_even K h
  have h2 := ((exAH_log_integral_tendsto K hK h hh (fun m ↦ 2 * m + 4) hseq).const_mul
    (1 / 2)).const_add (3 * K + Real.log (2 * Real.cosh h))
  refine tendsto_nhds_unique h1 (h2.congr fun m ↦ ?_)
  exact (exAH_torus_pressure_fold (2 * m + 4) ⟨m + 2, by ring⟩ K hK h hh).symm

end

end Ising3D
