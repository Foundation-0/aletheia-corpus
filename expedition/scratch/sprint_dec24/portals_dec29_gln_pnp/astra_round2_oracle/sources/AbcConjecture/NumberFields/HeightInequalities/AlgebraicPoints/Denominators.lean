import AbcConjecture.NumberFields.AllDegrees.Vojta.RationalFunctions
import AbcConjecture.NumberFields.Polarised.Hull.Minkowski.IdealOfExponents

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta
open NumberField Module AbcNumberFields.UniformInequality AbcNumberFields.Polarised AbcNumberFields.Polarised.Hull
open scoped nonZeroDivisors

namespace DenominatorsOf

variable {F : Type} {ζ : Type} [Fintype ζ]

def excess (f : F → ℝ) (z : ζ → F) : ℝ := ∏ i, max (f (z i)) 1

omit [Fintype ζ] in
theorem one_le_prod_max (s : Finset ζ) (f : F → ℝ) (z : ζ → F) : 1 ≤ ∏ i ∈ s, max (f (z i)) 1 := by
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb)
    le_rfl fun _ _ => le_max_right _ _

theorem one_le_excess (f : F → ℝ) (z : ζ → F) : 1 ≤ excess f z := one_le_prod_max _ f z

theorem excess_pos (f : F → ℝ) (z : ζ → F) : 0 < excess f z := one_pos.trans_le (one_le_excess f z)

theorem le_excess (f : F → ℝ) (z : ζ → F) (i : ζ) : f (z i) ≤ excess f z := by
  classical
  rw [excess, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc f (z i) ≤ max (f (z i)) 1 := le_max_left _ _
    _ ≤ max (f (z i)) 1 * ∏ j ∈ Finset.univ.erase i, max (f (z j)) 1 :=
      le_mul_of_one_le_right (zero_le_one.trans (le_max_right _ _)) (one_le_prod_max _ f z)

theorem excess_eq_one {f : F → ℝ} {z : ζ → F} (h : ∀ i, f (z i) ≤ 1) : excess f z = 1 :=
  Finset.prod_eq_one fun i _ => max_eq_right (h i)

theorem log_excess (f : F → ℝ) (z : ζ → F) : Real.log (excess f z) = ∑ i, Real.log (max (f (z i)) 1) :=
  Real.log_prod fun _ _ => (one_pos.trans_le (le_max_right _ _)).ne'

theorem posLog_eq {y : ℝ} (hy : 0 ≤ y) : y.posLog = Real.log (max y 1) := by
  rcases le_or_gt y 1 with h | h
  · rw [max_eq_right h, Real.log_one, Real.posLog_apply, max_eq_left (Real.log_nonpos hy h)]
  · rw [max_eq_left h.le, Real.posLog_apply, max_eq_right (Real.log_nonneg h.le)]

variable [Field F] [NumberField F]

def exponent (z : ζ → F) (v : FinitePlace F) : ℕ :=
  ∑ i, (-FractionalIdeal.count F v.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 F)⁰ (z i))).toNat

theorem pow_toNat {N : ℝ} (hN : 1 < N) (k : ℤ) : N ^ k.toNat = max (N ^ k) 1 := by
  rcases le_or_gt 0 k with hk | hk
  · rw [← zpow_natCast, Int.toNat_of_nonneg hk, max_eq_left (one_le_zpow₀ hN.le hk)]
  · rw [Int.toNat_of_nonpos hk.le, pow_zero, max_eq_right (zpow_lt_one_of_neg₀ hN hk).le]

theorem placeNorm_pow_exponent (z : ζ → F) (v : FinitePlace F) :
    placeNorm v ^ exponent z v = excess v z := by
  rw [exponent, ← Finset.prod_pow_eq_pow_sum, excess]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : z i = 0
  · simp [hz, FractionalIdeal.spanSingleton_zero, FractionalIdeal.count_zero]
  · rw [pow_toNat (IdealOfExponents.one_lt_placeNorm v), ← IdealOfExponents.apply_eq_zpow v hz]

theorem exponent_eq_zero {z : ζ → F} {v : FinitePlace F} (h : excess v z = 1) : exponent z v = 0 := by
  by_contra hne
  have := one_lt_pow₀ (IdealOfExponents.one_lt_placeNorm v) hne
  rw [placeNorm_pow_exponent, h] at this
  exact lt_irrefl _ this

theorem exists_finset (z : ζ → F) : ∃ T : Finset (FinitePlace F), ∀ v ∉ T, ∀ i, v (z i) ≤ 1 := by
  have hfin : ∀ i, {v : FinitePlace F | 1 < v (z i)}.Finite := by
    intro i
    by_cases hz : z i = 0
    · refine Set.finite_empty.subset fun v hv => ?_
      simp only [Set.mem_ofPred_eq, hz, map_zero] at hv
      linarith
    · exact (FinitePlace.hasFiniteMulSupport hz).subset fun v hv => ne_of_gt hv
  refine ⟨(Set.finite_iUnion hfin).toFinset, fun v hv i => ?_⟩
  by_contra h
  exact hv ((Set.finite_iUnion hfin).mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, lt_of_not_ge h⟩))

theorem exists_integer {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : ∃ y : 𝓞 F, (y : F) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by simp⟩
  have hmem : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [IdealOfExponents.mem_iff_count_le one_ne_zero hx]
    intro v
    rw [FractionalIdeal.count_one]
    have hv := h (FinitePlace.mk v)
    rw [IdealOfExponents.apply_eq_zpow _ hx, FinitePlace.maximalIdeal_mk] at hv
    by_contra hlt
    have := one_lt_zpow₀ (IdealOfExponents.one_lt_placeNorm (FinitePlace.mk v)) (neg_pos.2 (not_le.1 hlt))
    linarith
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff _).1 hmem
  exact ⟨y, hy⟩

theorem house_le {x : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  rw [house, pi_norm_le_iff_of_nonneg hB]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem logHouse_le_of_places_le_exp {x : 𝓞 F} {ν : ℝ} (hν : 0 ≤ ν) (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp ν) : lh x ≤ ν := by
  rw [lh, ← Real.log_exp ν]
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hν) (house_le (Real.exp_pos ν).le h))

theorem exists_multiples {I : FractionalIdeal (𝓞 F)⁰ F} {z : ζ → F}
    (hI : ∀ a ∈ I, ∀ v : FinitePlace F, v a * excess v z ≤ 1) {u : F} (hu : u ∈ I) (hu0 : u ≠ 0) {ν : ℝ}
    (hν : 0 ≤ ν) (hw : ∀ w : InfinitePlace F, w u * excess w z ≤ Real.exp ν) :
    ∃ (n : 𝓞 F) (m : ζ → 𝓞 F), n ≠ 0 ∧ (n : F) = u ∧ lh n ≤ ν ∧ ∀ i, (m i : F) = n * z i ∧ lh (m i) ≤ ν := by
  have hfin : ∀ v : FinitePlace F, v u ≤ 1 := fun v =>
    (le_mul_of_one_le_right (by positivity) (one_le_excess v z)).trans (hI u hu v)
  obtain ⟨n, hn⟩ := exists_integer hfin
  have hfin' : ∀ i, ∀ v : FinitePlace F, v (u * z i) ≤ 1 := fun i v => by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (le_excess v z i) (by positivity)).trans (hI u hu v)
  choose m hm using fun i => exists_integer (hfin' i)
  refine ⟨n, m, ?_, hn, logHouse_le_of_places_le_exp hν fun w => ?_, fun i => ⟨by rw [hm, hn], logHouse_le_of_places_le_exp hν fun w => ?_⟩⟩
  · rintro rfl
    exact hu0 (by simp [← hn])
  · rw [hn]
    exact (le_mul_of_one_le_right (by positivity) (one_le_excess w z)).trans (hw w)
  · rw [hm, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_excess w z i) (by positivity)).trans (hw w)

theorem exists_balanced (hB : BalancedElement) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (L : InfinitePlace F → ℝ)
    (h : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ Real.exp (∑ w, (w.mult : ℝ) * L w)) :
    ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w : InfinitePlace F,
      coverRadius F * Real.exp (L w) ≤ w u ∧ w u ≤ 3 * coverRadius F * Real.exp (L w) := by
  refine hB F I (fun w => Real.exp (L w)) (Units.ne_zero I) (fun w => Real.exp_pos _) ?_
  rw [Real.exp_sum] at h
  simpa only [← Real.exp_nat_mul] using h

theorem ne_zero_of_le {u : F} {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w) (h : ∀ w : InfinitePlace F, N w ≤ w u) :
    u ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have := h w
  rw [map_zero] at this
  linarith [hN w]

theorem sum_mult_sub (z : ζ → F) (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * (c - Real.log (excess w z)) =
      finrank ℚ F * c - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (excess w z) := by
  have hmult : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  rw [← hmult, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

omit [NumberField F] in
theorem mul_excess_le {z : ζ → F} {w : InfinitePlace F} {x c ν M : ℝ} (hM : 0 < M)
    (hx : x ≤ M * Real.exp (c - Real.log (excess w z))) (hc : c ≤ ν - Real.log M) : x * excess w z ≤ Real.exp ν := by
  have he := excess_pos w z
  calc x * excess w z ≤ M * Real.exp (c - Real.log (excess w z)) * excess w z :=
        mul_le_mul_of_nonneg_right hx he.le
    _ = Real.exp (Real.log M + c) := by
        rw [Real.exp_sub, Real.exp_log he, Real.exp_add, Real.exp_log hM]
        field_simp
    _ ≤ Real.exp ν := Real.exp_le_exp.2 (by linarith)

theorem logRootDisc_nonneg : 0 ≤ logRootDisc F := by
  rw [logRootDisc]
  refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
  have := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast this

theorem log_six_le : Real.log 6 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

theorem coverRadius_pos : 0 < coverRadius F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [coverRadius]
  positivity

theorem log_cover_le : Real.log (3 * coverRadius F) ≤ 2 * fieldError F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hl := Real.log_nonneg hd
  have hr := logRootDisc_nonneg (F := F)
  have hd0 : (finrank ℚ F : ℝ) ≠ 0 := by linarith
  have : Real.log (3 * coverRadius F) = Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDisc F := by
    rw [coverRadius, show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDisc F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDisc F) by ring,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (pow_ne_zero 2 hd0),
      Real.log_pow, Real.log_exp]
    push_cast
    ring
  rw [this, fieldError]
  nlinarith [log_six_le, mul_nonneg hl hr]

end DenominatorsOf

open DenominatorsOf in
theorem denominatorsOf : DenominatorsOf := by
  intro hB F _ _ ζ _ z ν hν
  classical
  obtain ⟨T, hT⟩ := exists_finset z
  have hexc : ∀ v ∉ T, excess (⇑v) z = 1 := fun v hv => excess_eq_one (hT v hv)
  have hsupp : (Function.support fun v : FinitePlace F => (exponent z v : ℤ)).Finite := by
    refine T.finite_toSet.subset fun v hv => ?_
    by_contra h
    exact hv (by simp [exponent_eq_zero (hexc v h)])
  obtain ⟨I, hImem, hInorm⟩ := idealOfExponents F (fun v => (exponent z v : ℤ)) hsupp
  have hmem : ∀ a ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ v : FinitePlace F, v a * excess v z ≤ 1 := by
    intro a ha v
    have h : v a ≤ placeNorm v ^ (-(exponent z v : ℤ)) := (hImem a).1 ha v
    rw [zpow_neg, zpow_natCast, placeNorm_pow_exponent] at h
    calc v a * excess v z ≤ (excess v z)⁻¹ * excess v z := mul_le_mul_of_nonneg_right h (excess_pos _ _).le
      _ = 1 := inv_mul_cancel₀ (excess_pos _ _).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA, hInorm]; exact Real.exp_pos _
  have hlogA : Real.log A = ∑ v ∈ T, Real.log (excess v z) := by
    rw [hA, hInorm, Real.log_exp, finsum_eq_sum_of_support_subset _ (s := T) ?_]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Int.cast_natCast, ← Real.log_pow, placeNorm_pow_exponent]
    · intro v hv
      by_contra h
      exact hv (by simp [exponent_eq_zero (hexc v h)])
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (excess w z) := ⟨_, rfl⟩
  have hheight : ∑ i, Height.logHeight₁ (z i) = P + Real.log A := by
    rw [hlogA, hP]
    have hfin : ∀ i, ∑ᶠ v : FinitePlace F, (v (z i)).posLog = ∑ v ∈ T, Real.log (max (v (z i)) 1) := by
      intro i
      rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · exact Finset.sum_congr rfl fun v _ => posLog_eq (by positivity)
      · intro v hv
        by_contra h
        exact hv (by
          show (v (z i)).posLog = 0
          rw [posLog_eq (by positivity), max_eq_right (hT v h i), Real.log_one])
    have hinf : ∀ i, ∑ w : InfinitePlace F, (w.mult : ℝ) * (w (z i)).posLog =
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (z i)) 1) := fun i =>
      Finset.sum_congr rfl fun w _ => by rw [posLog_eq (by positivity)]
    simp only [logHeight₁_eq, hinf, hfin, Finset.sum_add_distrib, log_excess, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_comm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ0 : 0 < coverRadius F := coverRadius_pos
  have h3μ : 0 < 3 * coverRadius F := by positivity
  have hcov := log_cover_le (F := F)
  have hPA : P + Real.log A ≤ finrank ℚ F * (ν - Real.log (3 * coverRadius F)) := by
    rw [← hheight]
    have hsum : ∑ i, AbcVojtaHyperbolicity.ht (z i) = (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F := by
      simp only [AbcVojtaHyperbolicity.ht, Finset.sum_div]
    rw [hsum] at hν
    have h2 : (∑ i, Height.logHeight₁ (z i)) / finrank ℚ F ≤ ν - Real.log (3 * coverRadius F) := by linarith
    rwa [div_le_iff₀ hd, mul_comm] at h2
  have hν0 : 0 ≤ ν := by
    have hfe : 0 ≤ fieldError F := by
      have hl := Real.log_nonneg (show (1 : ℝ) ≤ finrank ℚ F by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
      rw [fieldError]
      linarith [logRootDisc_nonneg (F := F)]
    have hht : 0 ≤ ∑ i, AbcVojtaHyperbolicity.ht (z i) :=
      Finset.sum_nonneg fun i _ => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = (Real.log A + P) / finrank ℚ F := ⟨_, rfl⟩
  have hc₀ν : c₀ ≤ ν - Real.log (3 * coverRadius F) := by rw [hc₀, div_le_iff₀ hd]; linarith
  have hsum₀ : ∑ w : InfinitePlace F, (w.mult : ℝ) * (c₀ - Real.log (excess w z)) = Real.log A := by
    rw [sum_mult_sub, ← hP, hc₀, mul_div_cancel₀ _ hd.ne', add_sub_cancel_right]
  obtain ⟨u₀, hu₀I, hu₀⟩ := exists_balanced hB I (fun w => c₀ - Real.log (excess w z))
    (by rw [← hA, hsum₀, Real.exp_log hA0])
  have hu₀0 : u₀ ≠ 0 := ne_zero_of_le (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hu₀ w).1
  obtain ⟨n₀, m₀, hn₀0, hn₀, hl₀, hm₀⟩ := exists_multiples hmem hu₀I hu₀0 hν0 fun w =>
    mul_excess_le h3μ (hu₀ w).2 hc₀ν
  obtain ⟨u₁, hu₁I, hu₁⟩ := exists_balanced hB I (fun w => ν - Real.log (3 * coverRadius F) - Real.log (excess w z))
    (by
      rw [← hA, sum_mult_sub, ← hP, ← Real.exp_log hA0]
      exact Real.exp_le_exp.2 (by linarith))
  have hu₁0 : u₁ ≠ 0 := ne_zero_of_le (fun w => mul_pos hμ0 (Real.exp_pos _)) fun w => (hu₁ w).1
  obtain ⟨n₁, m₁, hn₁0, hn₁, hl₁, hm₁⟩ := exists_multiples hmem hu₁I hu₁0 hν0 fun w =>
    mul_excess_le h3μ (hu₁ w).2 le_rfl
  refine ⟨fun s => bif s then n₁ else n₀, fun s => bif s then m₁ else m₀, ?_, ?_, ?_⟩
  · intro s
    cases s
    · exact ⟨hn₀0, hl₀, hm₀⟩
    · exact ⟨hn₁0, hl₁, hm₁⟩
  · intro v hv
    show ν - 2 ≤ Real.log (v (n₁ : F))
    rw [hn₁]
    have h := (hu₁ v).1
    rw [excess_eq_one hv, Real.log_one, sub_zero] at h
    have hpos : 0 < coverRadius F * Real.exp (ν - Real.log (3 * coverRadius F)) := mul_pos hμ0 (Real.exp_pos _)
    have hlog := Real.log_le_log hpos h
    rw [Real.log_mul hμ0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_mul (by norm_num) hμ0.ne'] at hlog
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_log (by norm_num) (by norm_num : (3 : ℝ) ≤ 6)).trans log_six_le
    linarith
  · intro S hS
    show ∑ v ∈ S, -Real.log (v (n₀ : F)) ≤ _
    rw [hn₀]
    have hpos : ∀ v : FinitePlace F, 0 < v u₀ := fun v => FinitePlace.pos_iff.mpr hu₀0
    obtain ⟨U, hU⟩ : ∃ U : Finset (FinitePlace F), U = T ∪ S ∪ (FinitePlace.hasFiniteMulSupport hu₀0).toFinset :=
      ⟨_, rfl⟩
    have hSU : S ⊆ U := by rw [hU]; intro v hv; simp [hv]
    have hTU : T ⊆ U := by rw [hU]; intro v hv; simp [hv]
    have hprod : ∑ v ∈ U, Real.log (v u₀) = -∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) := by
      have h := prod_abs_eq_one hu₀0
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := U) fun v hv => by
        rw [hU]; exact Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hv)] at h
      have hl := congrArg Real.log h
      rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ =>
          pow_ne_zero _ (InfinitePlace.pos_iff.mpr hu₀0).ne') (Finset.prod_ne_zero_iff.2 fun v _ => (hpos v).ne'),
        Real.log_prod fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hu₀0).ne',
        Real.log_prod fun v _ => (hpos v).ne'] at hl
      simp only [Real.log_pow] at hl
      linarith
    have hexcU : ∑ v ∈ U, Real.log (excess v z) = Real.log A := by
      rw [hlogA]
      refine (Finset.sum_subset hTU fun v _ hv => ?_).symm
      rw [hexc v hv, Real.log_one]
    have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀) ≤
        finrank ℚ F * Real.log (3 * coverRadius F) + Real.log A := by
      calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w u₀)
          ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * ((Real.log (3 * coverRadius F) + c₀) - Real.log (excess w z)) := by
            refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h := (hu₀ w).2
            have := Real.log_le_log (InfinitePlace.pos_iff.mpr hu₀0) h
            rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp] at this
            linarith
        _ = finrank ℚ F * Real.log (3 * coverRadius F) + Real.log A := by
            rw [sum_mult_sub, ← hP, hc₀, mul_add, mul_div_cancel₀ _ hd.ne']
            ring
    calc ∑ v ∈ S, -Real.log (v u₀) = ∑ v ∈ S, -Real.log (v u₀ * excess v z) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [excess_eq_one (hS v hv), mul_one]
      _ ≤ ∑ v ∈ U, -Real.log (v u₀ * excess v z) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hSU fun v _ _ => ?_
          exact neg_nonneg.2 (Real.log_nonpos (mul_pos (hpos v) (excess_pos _ _)).le (hmem u₀ hu₀I v))
      _ = -∑ v ∈ U, Real.log (v u₀) - ∑ v ∈ U, Real.log (excess v z) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Real.log_mul (hpos v).ne' (excess_pos _ _).ne']
          ring
      _ ≤ finrank ℚ F * (2 * fieldError F) := by
          rw [hprod, hexcU, neg_neg]
          nlinarith [mul_le_mul_of_nonneg_left hcov hd.le]

end AbcNumberFields.DegreeFree.Vojta
