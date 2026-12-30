import AbcConjecture.NumberFields.AllDegrees.Vojta.RationalFunctions

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta
open NumberField Module UniformInequality

namespace CancelPlaceOf

theorem logRootDisc_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDisc F := by
  unfold logRootDisc
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)

theorem log_three_coverRadius_le (F : Type) [Field F] [NumberField F] :
    Real.log (3 * coverRadius F) ≤ 2 * fieldError F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL := logRootDisc_nonneg F
  have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h6 : Real.log 6 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]; nlinarith [Real.exp_one_gt_d9]
  have e : 3 * coverRadius F = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDisc F) := by
    unfold coverRadius; ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  unfold fieldError
  push_cast
  nlinarith [mul_nonneg hl hL]

theorem norm_bounds_of_near {z : ℂ} {c r : ℝ} (hc : 0 ≤ c) (h : ‖(c : ℂ) - z‖ ≤ r) :
    1 + c - r ≤ ‖1 + z‖ ∧ ‖z‖ ≤ c + r := by
  constructor
  · have h1 : c - z.re ≤ ‖(c : ℂ) - z‖ := by
      have := Complex.re_le_norm ((c : ℂ) - z)
      simpa using this
    have h2 : (1 + z).re ≤ ‖1 + z‖ := Complex.re_le_norm _
    simp at h2
    linarith
  · calc ‖z‖ = ‖(c : ℂ) - ((c : ℂ) - z)‖ := by ring_nf
      _ ≤ ‖(c : ℂ)‖ + ‖(c : ℂ) - z‖ := norm_sub_le _ _
      _ ≤ c + r := by rw [Complex.norm_real, Real.norm_of_nonneg hc]; linarith

theorem normAtPlace_sub {F : Type} [Field F] [NumberField F] (c : InfinitePlace F → ℝ) (b : F)
    (w : InfinitePlace F) :
    mixedEmbedding.normAtPlace w
        (((fun v => c v.1, fun v => (c v.1 : ℂ)) : mixedEmbedding.mixedSpace F) - mixedEmbedding F b) =
      ‖(c w : ℂ) - w.embedding b‖ := by
  by_cases hw : w.IsReal
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    simp only [Prod.fst_sub, Pi.sub_apply, mixedEmbedding.mixedEmbedding_apply_isReal]
    rw [← InfinitePlace.embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real]
  · rw [InfinitePlace.not_isReal_iff_isComplex] at hw
    rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    simp only [Prod.snd_sub, Pi.sub_apply, mixedEmbedding.mixedEmbedding_apply_isComplex]

theorem exists_near {F : Type} [Field F] [NumberField F] (hcov : IdealCovering) {g : 𝓞 F} (hg : g ≠ 0) (t : ℝ) :
    ∃ a : 𝓞 F, ∀ w : InfinitePlace F,
      ‖((t * w (g : F) : ℝ) : ℂ) - w.embedding ((a * g : 𝓞 F) : F)‖ ≤ coverRadius F * w (g : F) := by
  have hg' : (g : F) ≠ 0 := by exact_mod_cast hg
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F :=
    FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (g : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hg'
  have hN : ∀ w : InfinitePlace F, 0 < w (g : F) := fun w => w.pos_iff.mpr hg'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (g : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨u, hu, hclose⟩ := hcov F I (fun w => w (g : F)) hI0 hN hnorm
    (fun v => t * v.1 (g : F), fun v => ((t * v.1 (g : F) : ℝ) : ℂ))
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hu
  refine ⟨a, fun w => ?_⟩
  have h := hclose w
  rw [normAtPlace_sub (fun v => t * v (g : F))] at h
  simpa [Algebra.smul_def] using h

end CancelPlaceOf

open CancelPlaceOf in
theorem cancelPlaceOf : CancelPlaceOf := by
  intro hcov F _ _ g X hg hX
  have hg' : (g : F) ≠ 0 := by exact_mod_cast hg
  have hμ : 0 < coverRadius F := by
    unfold coverRadius
    have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    positivity
  have hfe : 0 ≤ fieldError F := by
    unfold fieldError
    have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have := Real.log_nonneg hd
    have := logRootDisc_nonneg F
    positivity
  have h3μ : 3 * coverRadius F ≤ Real.exp X := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * coverRadius F)]
    exact Real.exp_le_exp.mpr ((log_three_coverRadius_le F).trans hX)
  have hE := Real.exp_pos X
  obtain ⟨a, ha⟩ := exists_near hcov hg (Real.exp X)
  have hN : ∀ w : InfinitePlace F, 0 < w (g : F) := fun w => w.pos_iff.mpr hg'
  have hb : ∀ w : InfinitePlace F, Real.exp X / 2 * w (g : F) ≤ w ((1 + a * g : 𝓞 F) : F) ∧
      w (a : F) ≤ Real.exp (X + 1) := by
    intro w
    have hw := hN w
    obtain ⟨h1, h2⟩ := norm_bounds_of_near (by positivity) (ha w)
    have e1 : ((1 + a * g : 𝓞 F) : F) = 1 + ((a * g : 𝓞 F) : F) := by push_cast; ring
    have hm : ‖w.embedding ((a * g : 𝓞 F) : F)‖ = w (a : F) * w (g : F) := by
      rw [InfinitePlace.norm_embedding_eq]; push_cast; rw [map_mul]
    constructor
    · rw [← InfinitePlace.norm_embedding_eq w ((1 + a * g : 𝓞 F) : F), e1, map_add, map_one]
      nlinarith
    · rw [hm] at h2
      have h4 : w (a : F) ≤ Real.exp X + coverRadius F := by
        rw [← mul_le_mul_iff_of_pos_right hw]; linarith
      rw [Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨a, ?_, ?_⟩
  ·
    have hX1 : 0 ≤ X + 1 := by linarith
    show Real.log (max 1 (house ((a : 𝓞 F) : F))) ≤ X + 1
    rw [← Real.log_exp (X + 1)]
    refine Real.log_le_log (by positivity) (max_le (Real.one_le_exp hX1) ?_)
    show ‖canonicalEmbedding F (a : F)‖ ≤ _
    rw [canonicalEmbedding.norm_le_iff]
    intro φ
    rw [← InfinitePlace.apply]
    exact (hb _).2
  ·
    have key : ∀ x : 𝓞 F, ∏ w : InfinitePlace F, w (x : F) ^ w.mult = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
      intro x
      rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
      push_cast; rfl
    have hK : 0 < Real.exp X / 2 := by positivity
    have hprod : (Real.exp X / 2) ^ finrank ℚ F * |((Algebra.norm ℤ g : ℤ) : ℝ)| ≤
        |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)| := by
      rw [← key, ← key, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      simp_rw [← mul_pow]
      gcongr with w
      exact (hb w).1
    have hg1 : (1 : ℝ) ≤ |((Algebra.norm ℤ g : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hg)
    have hpow : 0 < (Real.exp X / 2) ^ finrank ℚ F := by positivity
    have hle : (Real.exp X / 2) ^ finrank ℚ F ≤ max 1 |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)| :=
      le_max_of_le_right (by nlinarith)
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have hlog := Real.log_le_log hpow hle
    rw [Real.log_pow, Real.log_div hE.ne' two_ne_zero, Real.log_exp] at hlog
    show X - 1 ≤ Real.log (max 1 |((Algebra.norm ℤ (1 + a * g) : ℤ) : ℝ)|) / finrank ℚ F
    rw [le_div_iff₀ hd]
    have h2 : (X - 1) * finrank ℚ F ≤ finrank ℚ F * (X - Real.log 2) := by nlinarith [Real.log_two_lt_d9]
    linarith

end AbcNumberFields.DegreeFree.Vojta
