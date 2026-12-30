module

public import AbcConjecture.NumberFields.Consequences.NumberFields.Heights.AbsoluteHeight

@[expose] public section

namespace AbcCons

open NumberField Polynomial AbcVojtaHyperbolicity InfinitePlace

open scoped Classical in
private lemma prod_pow_mult_eq_prod_embeddings {K : Type} [Field K] [NumberField K] {M : Type}
    [CommMonoid M] (f : InfinitePlace K → M) :
    ∏ v : InfinitePlace K, f v ^ v.mult = ∏ φ : K →+* ℂ, f (mk φ) := by
  rw [← Finset.prod_fiberwise Finset.univ (fun φ => mk φ) (fun φ => f (mk φ))]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const,
    card_filter_mk_eq]

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open scoped Classical in
private lemma prod_embeddings_comp {M : Type} [CommMonoid M] (g : (F →+* ℂ) → M) :
    ∏ ψ : L →+* ℂ, g (ψ.comp (algebraMap F L)) = (∏ φ : F →+* ℂ, g φ) ^ Module.finrank F L := by
  rw [← Finset.prod_fiberwise Finset.univ (fun ψ : L →+* ℂ => ψ.comp (algebraMap F L)),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun φ _ => ?_
  rw [Finset.prod_congr rfl (fun ψ hψ => by rw [(Finset.mem_filter.mp hψ).2]), Finset.prod_const]
  congr 1
  let : Algebra F ℂ := φ.toAlgebra
  rw [← AlgHom.card F L ℂ, ← Finset.card_univ]
  refine (Finset.card_nbij AlgHom.toRingHom (fun σ _ => ?_) AlgHom.coe_ringHom_injective.injOn
    (fun ψ hψ => ?_)).symm
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    ext c
    simp [RingHom.algebraMap_toAlgebra]
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ
    exact ⟨⟨ψ, fun c => by simp [RingHom.algebraMap_toAlgebra, ← hψ]⟩, by simp, rfl⟩

private lemma prod_infinitePlace_comap {M : Type} [CommMonoid M] (f : InfinitePlace F → M) :
    ∏ w : InfinitePlace L, f (w.comap (algebraMap F L)) ^ w.mult =
      (∏ v : InfinitePlace F, f v ^ v.mult) ^ Module.finrank F L := by
  rw [prod_pow_mult_eq_prod_embeddings (fun w : InfinitePlace L => f (w.comap (algebraMap F L))),
    prod_pow_mult_eq_prod_embeddings f]
  simp_rw [comap_mk]
  exact prod_embeddings_comp (fun φ => f (mk φ))

private lemma mulHeight_mul_absNorm {K : Type} [Field K] [NumberField K] (z : Fin 2 → 𝓞 K)
    (hz : (fun i => (z i : K)) ≠ 0) :
    Height.mulHeight (fun i => (z i : K)) * (Ideal.span (Set.range z)).absNorm =
      ∏ v : InfinitePlace K, (⨆ i, v (z i)) ^ v.mult := by
  have hz' : z ≠ 0 := fun h => hz (by ext i; simp [h])
  rw [NumberField.mulHeight_eq hz, mul_assoc, mul_comm (∏ᶠ v : FinitePlace K, _),
    absNorm_mul_finprod_finitePlace_eq_one hz', mul_one]

private lemma mulHeight₁_algebraMap (x : F) :
    Height.mulHeight₁ (algebraMap F L x) = Height.mulHeight₁ x ^ Module.finrank F L := by
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set y : Fin 2 → 𝓞 F := ![a, (n : 𝓞 F)] with hy
  set y' : Fin 2 → 𝓞 L := fun i => algebraMap (𝓞 F) (𝓞 L) (y i) with hy'
  have hcoe : ∀ i, ((y' i : 𝓞 L) : L) = algebraMap F L (y i : F) := fun _ => rfl
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hF : Height.mulHeight₁ x = Height.mulHeight (fun i => (y i : F)) := by
    rw [Height.mulHeight₁_eq_mulHeight, ← Height.mulHeight_smul_eq_mulHeight _ hnF]
    congr 1
    ext i
    fin_cases i <;> simp [hy, ha]
  have hL : Height.mulHeight₁ (algebraMap F L x) = Height.mulHeight (fun i => (y' i : L)) := by
    rw [Height.mulHeight₁_eq_mulHeight, ← Height.mulHeight_smul_eq_mulHeight _ hnL]
    congr 1
    ext i
    fin_cases i <;> simp [hcoe, hy, ← ha]
  have hyF : (fun i => (y i : F)) ≠ 0 := fun h => hnF (by simpa [hy] using congrFun h 1)
  have hyL : (fun i => (y' i : L)) ≠ 0 := fun h => hnL (by simpa [hcoe, hy] using congrFun h 1)
  have hspan : Ideal.span (Set.range y') =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hnorm : (Ideal.span (Set.range y')).absNorm =
      (Ideal.span (Set.range y)).absNorm ^ Module.finrank F L := by
    rw [hspan, Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  have hprod : ∏ w : InfinitePlace L, (⨆ i, w (y' i)) ^ w.mult =
      (∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult) ^ Module.finrank F L := by
    rw [← prod_infinitePlace_comap (fun v : InfinitePlace F => ⨆ i, v (y i))]
    simp_rw [hcoe, comap_apply]
  have eF := mulHeight_mul_absNorm y hyF
  have eL := mulHeight_mul_absNorm y' hyL
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_eq_bot]
    intro h
    have h1 := h (y 1) (Set.mem_range_self 1)
    simp only [hy, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact hnF (by exact_mod_cast congrArg (fun c : 𝓞 F => (c : F)) h1)
  rw [hL, hF]
  rw [hprod, ← eF, hnorm, Nat.cast_pow, mul_pow] at eL
  exact mul_right_cancel₀ (pow_ne_zero _ hN) eL

theorem ht_algebraMap {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (x : F) : ht (algebraMap F L x) = ht x := by
  have hd : (Module.finrank F L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [ht, ht, Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁,
    mulHeight₁_algebraMap, Real.log_pow, ← Module.finrank_mul_finrank ℚ F L, Nat.cast_mul]
  field_simp

private lemma abv_root_le {K : Type} [Field K] (v : AbsoluteValue K ℝ) {n : ℕ} (c : ℕ → K)
    {ρ : K} (hρ : ρ ^ n = -∑ i ∈ Finset.range n, c i * ρ ^ i) :
    max (v ρ) 1 ≤ 2 * ∏ i ∈ Finset.range n, max (v (c i)) 1 := by
  set B := ∏ i ∈ Finset.range n, max (v (c i)) 1 with hB
  have hB1 : 1 ≤ B := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  have hcB : ∀ i ∈ Finset.range n, v (c i) ≤ B := fun i hi =>
    Finset.le_prod_max_one hi fun i => v (c i)
  refine max_le ?_ (by linarith)
  by_contra hlt
  rw [not_le] at hlt
  set r := v ρ with hr
  have hr0 : 0 < r := by linarith
  have hpow : r ^ n ≤ B * ∑ i ∈ Finset.range n, r ^ i := by
    rw [Finset.mul_sum]
    calc r ^ n = v (ρ ^ n) := (map_pow v ρ n).symm
      _ = v (∑ i ∈ Finset.range n, c i * ρ ^ i) := by rw [hρ, AbsoluteValue.map_neg]
      _ ≤ ∑ i ∈ Finset.range n, v (c i * ρ ^ i) := v.sum_le _ _
      _ ≤ ∑ i ∈ Finset.range n, B * r ^ i := Finset.sum_le_sum fun i hi => by
        rw [map_mul, map_pow]
        exact mul_le_mul_of_nonneg_right (hcB i hi) (by positivity)
  have hgeom : (∑ i ∈ Finset.range n, r ^ i) * (r - 1) = r ^ n - 1 := geom_sum_mul r n
  have hrn : 0 < r ^ n := by positivity
  have h1 : r ^ n * (r - 1) ≤ B * (r ^ n - 1) := by
    rw [← hgeom, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow (by linarith)
  have h2 : r ^ n * B ≤ r ^ n * (r - 1) := mul_le_mul_of_nonneg_left (by linarith) hrn.le
  linarith

private lemma abv_root_le_of_isNonarchimedean {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {n : ℕ} (c : ℕ → K) {ρ : K}
    (hρ : ρ ^ n = -∑ i ∈ Finset.range n, c i * ρ ^ i) :
    max (v ρ) 1 ≤ ∏ i ∈ Finset.range n, max (v (c i)) 1 := by
  set B := ∏ i ∈ Finset.range n, max (v (c i)) 1 with hB
  have hB1 : 1 ≤ B := Finset.one_le_prod₀ fun _ _ => le_max_right _ _
  have hcB : ∀ i ∈ Finset.range n, v (c i) ≤ B := fun i hi =>
    Finset.le_prod_max_one hi fun i => v (c i)
  refine max_le ?_ hB1
  by_contra hlt
  rw [not_le] at hlt
  set r := v ρ with hr
  have hr1 : 1 ≤ r := by linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp at hρ
  have hs : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  have hsum : v (∑ i ∈ Finset.range n, c i * ρ ^ i) ≤ B * r ^ (n - 1) := by
    refine (hv.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ fun i hi => ?_)
    rw [map_mul, map_pow]
    exact mul_le_mul (hcB i hi)
      (pow_le_pow_right₀ hr1 (by have := Finset.mem_range.mp hi; omega)) (by positivity)
      (by linarith)
  have hrn : r ^ n = r * r ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hvn : v (ρ ^ n) = r ^ n := map_pow v ρ n
  rw [hρ, AbsoluteValue.map_neg] at hvn
  have hpos : 0 < r ^ (n - 1) := by positivity
  have : B * r ^ (n - 1) < r * r ^ (n - 1) := mul_lt_mul_of_pos_right hlt hpos
  linarith

open Height AdmissibleAbsValues in
private lemma hasFiniteMulSupport_max_one {K : Type} [Field K] [AdmissibleAbsValues K] (x : K) :
    (fun v : nonarchAbsVal ↦ max (v.val x) 1).HasFiniteMulSupport := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  exact (hasFiniteMulSupport hx).max Function.hasFiniteMulSupport_one

open Height AdmissibleAbsValues in
private lemma mulHeight₁_root_le {K : Type} [Field K] [AdmissibleAbsValues K] {n : ℕ} (c : ℕ → K)
    {ρ : K} (hρ : ρ ^ n = -∑ i ∈ Finset.range n, c i * ρ ^ i) :
    mulHeight₁ ρ ≤ 2 ^ totalWeight K * ∏ i ∈ Finset.range n, mulHeight₁ (c i) := by
  simp only [Height.mulHeight₁_eq, totalWeight]
  rw [Finset.prod_mul_distrib, ← Multiset.prod_replicate, ← Multiset.map_const,
    ← finprod_prod_comm _ _ fun i _ => hasFiniteMulSupport_max_one (c i), ← Multiset.prod_map_prod,
    ← mul_assoc,
    ← Multiset.prod_map_mul]
  simp only [Function.const_apply]
  gcongr
  · exact finprod_nonneg fun _ => by positivity
  · exact Multiset.prod_map_nonneg fun _ _ => by positivity
  · exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity) fun v _ =>
      abv_root_le v c hρ
  · exact finprod_le_finprod₀ (hasFiniteMulSupport_max_one ρ) (fun _ => by positivity)
      (Function.HasFiniteMulSupport.prod (fun i => hasFiniteMulSupport_max_one (c i)) _) fun v =>
      abv_root_le_of_isNonarchimedean (isNonarchimedean _ v.prop) c hρ

theorem ht_le_of_aeval_eq_zero {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] {f : F[X]} (hf : f.Monic) {ρ : L} (hρ : aeval ρ f = 0) :
    ht ρ ≤ coeffHeightSum f + Real.log 2 := by
  set n := f.natDegree with hn
  set c : ℕ → L := fun i => algebraMap F L (f.coeff i) with hc
  have hρ' : ρ ^ n = -∑ i ∈ Finset.range n, c i * ρ ^ i := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, one_smul] at hρ
    simp only [Algebra.smul_def] at hρ
    linear_combination hρ
  have hlog : Height.logHeight₁ ρ ≤
      Module.finrank ℚ L * Real.log 2 + ∑ i ∈ Finset.range n, Height.logHeight₁ (c i) := by
    have hm := mulHeight₁_root_le c hρ'
    rw [NumberField.totalWeight_eq_finrank L] at hm
    simp only [Height.logHeight₁_eq_log_mulHeight₁]
    calc Real.log (Height.mulHeight₁ ρ)
        ≤ Real.log (2 ^ Module.finrank ℚ L * ∏ i ∈ Finset.range n, Height.mulHeight₁ (c i)) :=
          Real.log_le_log (Height.mulHeight₁_pos _) hm
      _ = _ := by
          rw [Real.log_mul (by positivity)
            (Finset.prod_ne_zero_iff.mpr fun i _ => Height.mulHeight₁_ne_zero (c i)),
            Real.log_pow, Real.log_prod fun i _ => Height.mulHeight₁_ne_zero (c i)]
  have hd : (0 : ℝ) < Module.finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : coeffHeightSum f = ∑ i ∈ Finset.range n, ht (c i) := by
    rw [coeffHeightSum, ← hn, Finset.sum_range_succ, hf.coeff_natDegree]
    simp only [hc, ht_algebraMap]
    rw [ht, Height.logHeight₁_one, zero_div, add_zero]
  rw [hsum]
  simp only [ht, ← Finset.sum_div]
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

end AbcCons
