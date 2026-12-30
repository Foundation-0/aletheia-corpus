module
public import AbcConjecture.NumberFields.Consequences.NumberFields.Statement

@[expose] public section

namespace AbcCons

open NumberField IsDedekindDomain AbcVojtaHyperbolicity

variable {F : Type} [Field F] [NumberField F]

private lemma finrank_pos_real : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem ht_nonneg (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

@[simp] theorem ht_zero : ht (0 : F) = 0 := by
  simp [ht]

@[simp] theorem ht_one : ht (1 : F) = 0 := by
  simp [ht]

@[simp] theorem ht_inv (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, Height.logHeight₁_inv]

@[simp] theorem ht_neg (x : F) : ht (-x) = ht x := by
  rw [ht, ht, Height.logHeight₁_neg]

theorem ht_pow (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem ht_mul_le (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem ht_div_le (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← ht_inv y]
  exact ht_mul_le x y⁻¹

theorem ht_add_le (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd := finrank_pos_real (F := F)
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem ht_sub_le (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← ht_neg y]
  exact ht_add_le x (-y)

private lemma finitePlace_intCast_le_one (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F _ n

theorem ht_intCast (n : ℤ) : ht (n : F) = Real.log (max |(n : ℝ)| 1) := by
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact finitePlace_intCast_le_one w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = Module.finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  simp only [hfin, finsum_zero, add_zero, InfinitePlace.map_intCast, Int.norm_eq_abs,
    Real.posLog_abs]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ finrank_pos_real.ne', ← Real.posLog_abs,
    Real.posLog_eq_log_max_one (abs_nonneg _), max_comm]

theorem logNormSum_nonneg (S : Finset (HeightOneSpectrum (𝓞 F))) : 0 ≤ logNormSum S :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem logNormSum_mono {S T : Finset (HeightOneSpectrum (𝓞 F))} (h : S ⊆ T) :
    logNormSum S ≤ logNormSum T :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

open Classical in
theorem logNormSum_union_le (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    logNormSum (S ∪ T) ≤ logNormSum S + logNormSum T := by
  rw [logNormSum, logNormSum, logNormSum, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _)

open Classical in
noncomputable def primeSupport (x : F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if h : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite then h.toFinset else ∅

private lemma mk_apply_eq (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = (WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation F x) : ℝ) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']

private lemma mk_eq_one_iff (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = 1 ↔ v.valuation F x = 1 := by
  rw [mk_apply_eq, NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne']

private lemma mk_injective :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) :=
  fun _ _ h ↦ FinitePlace.mk_eq_iff.mp h

private lemma finite_setOf_mk_ne_one {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | FinitePlace.mk v x ≠ 1}.Finite :=
  Set.Finite.preimage (f := FinitePlace.mk) mk_injective.injOn (FinitePlace.hasFiniteMulSupport hx)

private lemma finite_setOf_valuation_ne_one {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  simpa only [ne_eq, mk_eq_one_iff] using finite_setOf_mk_ne_one hx

theorem mem_primeSupport {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ primeSupport x ↔ v.valuation F x ≠ 1 := by
  simp only [primeSupport, finite_setOf_valuation_ne_one hx, ↓reduceDIte,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma exists_finitePlace_lt_one (p : ℕ) (hp : 2 ≤ p) :
    ∃ w : FinitePlace F, w (p : F) < 1 := by
  by_contra! h
  have h1 (w : FinitePlace F) : w (p : F) = 1 :=
    le_antisymm (by simpa using finitePlace_intCast_le_one w p) (h w)
  have hprod := prod_abs_eq_one (K := F) (x := (p : F)) (by exact_mod_cast (by omega : p ≠ 0))
  rw [finprod_eq_one_of_forall_eq_one h1, mul_one] at hprod
  simp only [InfinitePlace.map_natCast, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    at hprod
  have : (1 : ℝ) < (p : ℝ) ^ Module.finrank ℚ F :=
    one_lt_pow₀ (by exact_mod_cast hp) Module.finrank_pos.ne'
  linarith

private lemma infinite_heightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 F)) := by
  choose w hw using fun p : Nat.Primes ↦ exists_finitePlace_lt_one (F := F) p p.2.two_le
  refine Infinite.of_injective (fun p ↦ (w p).maximalIdeal) fun p q hpq ↦ ?_
  have hw' : w p = w q := FinitePlace.maximalIdeal_injective hpq
  by_contra hne
  obtain ⟨a, b, hab⟩ : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes p.2 q.2).mpr fun h ↦ hne (Subtype.ext h))
  have h1 : ((a * p + b * q : ℤ) : F) = 1 := by rw [hab, Int.cast_one]
  have key : w p ((a * p + b * q : ℤ) : F) < 1 := by
    push_cast
    refine lt_of_le_of_lt (FinitePlace.add_le _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (finitePlace_intCast_le_one _ a)).trans_lt
        (hw p)
    · rw [map_mul, hw']
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (finitePlace_intCast_le_one _ b)).trans_lt
        (hw q)
  rw [h1, map_one] at key
  exact lt_irrefl _ key

private lemma primeSupport_zero : primeSupport (0 : F) = ∅ := by
  have := infinite_heightOneSpectrum (F := F)
  have hinf : ¬ {v : HeightOneSpectrum (𝓞 F) | v.valuation F 0 ≠ 1}.Finite := by
    simpa using Set.infinite_univ (α := HeightOneSpectrum (𝓞 F))
  simp only [primeSupport, hinf, ↓reduceDIte]

private lemma le_exp_neg_one_of_lt_one {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

private lemma toNNReal_exp {e : NNReal} (he : e ≠ 0) (k : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp k) = e ^ k := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma mul_log_le_posLog {x : F} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (hv : v.valuation F x ≤ WithZero.exp (-(m : ℤ))) :
    m * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have ha : 0 < FinitePlace.mk v x := FinitePlace.pos_iff.mpr hx
  have hle : FinitePlace.mk v x ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ m)⁻¹ := by
    rw [mk_apply_eq]
    have := (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hv
    rw [toNNReal_exp] at this
    have := NNReal.coe_le_coe.mpr this
    simpa [zpow_neg, zpow_natCast] using this
  have hNm : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ m := by positivity
  have hge : (Ideal.absNorm v.asIdeal : ℝ) ^ m ≤ (FinitePlace.mk v x)⁻¹ :=
    (le_inv_comm₀ ha hNm).mp hle
  rw [map_inv₀, ← Real.log_pow]
  exact (Real.log_le_log hNm hge).trans (le_max_right _ _)

private lemma sum_posLog_le_logHeight₁ (y : F) (hy : y ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ T, Real.posLog (FinitePlace.mk v y) ≤ Height.logHeight₁ y := by
  classical
  have hfin := finite_setOf_mk_ne_one hy
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦ Real.posLog (FinitePlace.mk v y))
      ⊆ ↑(T ∪ hfin.toFinset) := by
    intro v hv
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    intro h1
    exact hv (by simp only [h1, Real.posLog_one])
  have hfs : ∑ᶠ w : FinitePlace F, Real.posLog (w y) =
      ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_eq_sum_of_support_subset _ hsupp
  rw [NumberField.logHeight₁_eq]
  calc ∑ v ∈ T, Real.posLog (FinitePlace.mk v y)
      ≤ ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ Real.posLog_nonneg
    _ = ∑ᶠ w : FinitePlace F, Real.posLog (w y) := hfs.symm
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

theorem mul_logNormSum_le_ht {x : F} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ)
    (hT : ∀ v ∈ T, v.valuation F x ≤ WithZero.exp (-(m : ℤ))) : m * logNormSum T ≤ ht x := by
  rw [logNormSum, ht, ← Height.logHeight₁_inv, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun v hv ↦ mul_log_le_posLog hx v m (hT v hv)).trans
    (sum_posLog_le_logHeight₁ x⁻¹ (inv_ne_zero hx) T)

theorem logNormSum_primeSupport_le (x : F) : logNormSum (primeSupport x) ≤ 2 * ht x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp [primeSupport_zero, logNormSum]
  set Z := (primeSupport x).filter (fun v ↦ v.valuation F x < 1)
  set P := (primeSupport x).filter (fun v ↦ ¬ v.valuation F x < 1)
  have hZ : (1 : ℕ) * logNormSum Z ≤ ht x := by
    refine mul_logNormSum_le_ht hx Z 1 fun v hv ↦ ?_
    exact le_exp_neg_one_of_lt_one (by simpa using hx) (Finset.mem_filter.mp hv).2
  have hP : (1 : ℕ) * logNormSum P ≤ ht x⁻¹ := by
    refine mul_logNormSum_le_ht (inv_ne_zero hx) P 1 fun v hv ↦ ?_
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hv
    have hne := (mem_primeSupport hx).mp hs
    have hgt : 1 < v.valuation F x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
    refine le_exp_neg_one_of_lt_one (by simpa using hx) ?_
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  rw [ht_inv] at hP
  have hu := logNormSum_union_le Z P
  rw [Finset.filter_union_filter_not_eq] at hu
  push_cast at hZ hP
  linarith

theorem IsSIntegral.of_pow {S : Finset (HeightOneSpectrum (𝓞 F))} {y : F} {n : ℕ} (hn : 0 < n)
    (h : IsSIntegral S (y ^ n)) : IsSIntegral S y := by
  intro v hv
  have := h v hv
  rw [map_pow] at this
  exact (pow_le_one_iff hn.ne').mp this

end AbcCons
