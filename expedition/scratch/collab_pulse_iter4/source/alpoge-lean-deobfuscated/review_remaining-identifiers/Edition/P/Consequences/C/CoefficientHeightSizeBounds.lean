/- Reading edition
Shows that a joint bound on total degree, support size and coefficient log height is
preserved, with explicit constants, under addition, subtraction, multiplication, finite
sums, monomial shifts, partial derivatives, diagonal restriction and bihomogeneous
components.
-/

module
public import P.Consequences.B.BihomogeneousComponentDecomposition

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.AdditionLawIdentities
open MvPolynomial NumberField Module Height

variable {F τ : Type} [Field F] [NumberField F] {s : ℝ} {C C' : ℕ} {p q : MvPolynomial τ F}

theorem coeff_height_nonneg (p : MvPolynomial τ F) : 0 ≤ coeffHeight2 p :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

private theorem coeff_height_eq_sum_of_support_subset (p : MvPolynomial τ F) {S : Finset (τ →₀ ℕ)} (h : p.support ⊆ S) :
    coeffHeight2 p = ∑ α ∈ S, logHeight₁ (p.coeff α) :=
  Finset.sum_subset h fun α _ hα => by rw [notMem_support_iff.mp hα, logHeight₁_zero]

private theorem sum_log_height_coeff_le_coeff_height2 (p : MvPolynomial τ F) (S : Finset (τ →₀ ℕ)) :
    ∑ α ∈ S, logHeight₁ (p.coeff α) ≤ coeffHeight2 p := by
  classical
  rw [coeff_height_eq_sum_of_support_subset p (Finset.subset_union_right (s₁ := S))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => zero_le_logHeight₁ _

private theorem log_height_natCast_le (n : ℕ) : logHeight₁ (n : F) ≤ finrank ℚ F * Real.log n := by
  have h := logHeight₁_sum_le (K := F) (Finset.range n) fun _ => (1 : F)
  simpa [totalWeight_eq_finrank] using h

private theorem log_natCast_le_self (n : ℕ) : Real.log n ≤ n :=
  Real.log_le_self (Nat.cast_nonneg n)

private theorem coeff_height_monomial_le (a : τ →₀ ℕ) (c : F) : coeffHeight2 (monomial a c) ≤ logHeight₁ c :=
  (coeff_height_eq_sum_of_support_subset _ support_monomial_subset).le.trans
    (by classical simp [coeff_monomial])

private theorem coeff_height_sum_le {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ F) :
    coeffHeight2 (∑ j ∈ t, f j) ≤
      (∑ j ∈ t, ((f j).support.card : ℝ)) * (finrank ℚ F * Real.log t.card) + ∑ j ∈ t, coeffHeight2 (f j) := by
  classical
  have hcard : ((∑ j ∈ t, f j).support.card : ℝ) ≤ ∑ j ∈ t, ((f j).support.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card support_sum).trans Finset.card_biUnion_le
  have hw : 0 ≤ (finrank ℚ F : ℝ) * Real.log t.card := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  calc coeffHeight2 (∑ j ∈ t, f j)
        = ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ (∑ j ∈ t, (f j).coeff α) := by
          simp only [coeffHeight2, coeff_sum]
    _ ≤ ∑ α ∈ (∑ j ∈ t, f j).support,
          ((finrank ℚ F : ℝ) * Real.log t.card + ∑ j ∈ t, logHeight₁ ((f j).coeff α)) :=
        Finset.sum_le_sum fun α _ => by
          simpa [totalWeight_eq_finrank] using logHeight₁_sum_le t fun j => (f j).coeff α
    _ = ((∑ j ∈ t, f j).support.card : ℝ) * (finrank ℚ F * Real.log t.card) +
          ∑ j ∈ t, ∑ α ∈ (∑ j ∈ t, f j).support, logHeight₁ ((f j).coeff α) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hcard hw)
          (Finset.sum_le_sum fun j _ => sum_log_height_coeff_le_coeff_height2 _ _)

omit [NumberField F] in
private theorem card_support_le_of_total_degree_le3 [Fintype τ] {D : ℕ} (hD : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ Fintype.card τ := by
  classical
  have hsub : p.support.image (fun α : τ →₀ ℕ => (α : τ → ℕ)) ⊆
      Fintype.piFinset fun _ => Finset.range (D + 1) := by
    intro f hf
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hf
    refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (Finsupp.le_degree i α).trans ((le_totalDegree hα).trans hD)
  calc p.support.card = (p.support.image fun α : τ →₀ ℕ => (α : τ → ℕ)).card :=
        (Finset.card_image_of_injective _ DFunLike.coe_injective).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ = (D + 1) ^ Fintype.card τ := by simp [Fintype.card_piFinset]

theorem IsSizeBounded.mono (h : IsSizeBounded C s p) (hC : C ≤ C') (hs : 0 ≤ s) : IsSizeBounded C' s p :=
  ⟨h.1.trans hC, h.2.1.trans hC, h.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hs)⟩

theorem isSizeBounded_of_degree_height [Fintype τ] {D H : ℕ} (hD : p.totalDegree ≤ D) (hH : coeffHeight2 p ≤ H * s) (hs : 0 ≤ s) :
    IsSizeBounded (D + H + (D + 1) ^ Fintype.card τ) s p := by
  have hc := card_support_le_of_total_degree_le3 hD
  refine ⟨by omega, by omega, hH.trans (mul_le_mul_of_nonneg_right ?_ hs)⟩
  exact_mod_cast (by omega : H ≤ D + H + (D + 1) ^ Fintype.card τ)

private theorem isSizeBounded_of_coeffwise_le [DecidableEq τ] (hs : (finrank ℚ F : ℝ) ≤ s) (hp : IsSizeBounded C s p) (hq : IsSizeBounded C' s q)
    {r : MvPolynomial τ F} (hDegLe : r.totalDegree ≤ max p.totalDegree q.totalDegree)
    (hsupp : r.support ⊆ p.support ∪ q.support)
    (h : ∀ α, logHeight₁ (r.coeff α) ≤
      finrank ℚ F * Real.log 2 + logHeight₁ (p.coeff α) + logHeight₁ (q.coeff α)) :
    IsSizeBounded (2 * (C + C')) s r := by
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hqDeg, hqSupp, hq3⟩ := hq
  have hcard : r.support.card ≤ C + C' :=
    (Finset.card_le_card hsupp).trans ((Finset.card_union_le _ _).trans (add_le_add hp2 hqSupp))
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hl : (finrank ℚ F : ℝ) * Real.log 2 ≤ s :=
    (mul_le_of_le_one_right hw0 (Real.log_two_lt_d9.le.trans (by norm_num))).trans hs
  have hc : (r.support.card : ℝ) ≤ C + C' := by exact_mod_cast hcard
  refine ⟨hDegLe.trans (max_le (by omega) (by omega)), by omega, ?_⟩
  have hsum : coeffHeight2 r ≤ r.support.card * (finrank ℚ F * Real.log 2) + coeffHeight2 p + coeffHeight2 q := by
    calc coeffHeight2 r
          ≤ ∑ α ∈ r.support, ((finrank ℚ F : ℝ) * Real.log 2 + logHeight₁ (p.coeff α) + logHeight₁ (q.coeff α)) :=
          Finset.sum_le_sum fun α _ => h α
      _ = r.support.card * (finrank ℚ F * Real.log 2) + ∑ α ∈ r.support, logHeight₁ (p.coeff α) +
            ∑ α ∈ r.support, logHeight₁ (q.coeff α) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (add_le_add le_rfl (sum_log_height_coeff_le_coeff_height2 _ _)) (sum_log_height_coeff_le_coeff_height2 _ _)
  have hm : (r.support.card : ℝ) * (finrank ℚ F * Real.log 2) ≤ (C + C') * s :=
    mul_le_mul hc hl (mul_nonneg hw0 (Real.log_nonneg (by norm_num))) (by positivity)
  push_cast
  linarith

theorem IsSizeBounded.add (hs : (finrank ℚ F : ℝ) ≤ s) (hp : IsSizeBounded C s p) (hq : IsSizeBounded C' s q) :
    IsSizeBounded (2 * (C + C')) s (p + q) := by
  classical
  refine isSizeBounded_of_coeffwise_le hs hp hq (totalDegree_add p q) support_add fun α => ?_
  simpa [totalWeight_eq_finrank] using logHeight₁_add_le (p.coeff α) (q.coeff α)

theorem IsSizeBounded.sub2 (hs : (finrank ℚ F : ℝ) ≤ s) (hp : IsSizeBounded C s p) (hq : IsSizeBounded C' s q) :
    IsSizeBounded (2 * (C + C')) s (p - q) := by
  classical
  refine isSizeBounded_of_coeffwise_le hs hp hq (totalDegree_sub p q) (support_sub _ p q) fun α => ?_
  simpa [totalWeight_eq_finrank] using logHeight₁_sub_le (p.coeff α) (q.coeff α)

omit [NumberField F] in
private theorem mul_eq_sum_monomial_support_product (p q : MvPolynomial τ F) :
    p * q = ∑ x ∈ p.support ×ˢ q.support, monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2) := by
  conv_lhs => rw [p.as_sum, q.as_sum]
  rw [Finset.sum_mul_sum, Finset.sum_product]
  simp only [monomial_mul_monomial]

theorem IsSizeBounded.mul (hs : (finrank ℚ F : ℝ) ≤ s) (hp : IsSizeBounded C s p) (hq : IsSizeBounded C' s q) :
    IsSizeBounded ((C + C' + 1) ^ 4) s (p * q) := by
  classical
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hSupp9, hDeg25, hq3⟩ := hq
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  set t := p.support ×ˢ q.support with htDef
  have ht : t.card ≤ C * C' := by rw [Finset.card_product]; exact Nat.mul_le_mul hp2 hDeg25
  have hSupportCard : ∀ x : (τ →₀ ℕ) × (τ →₀ ℕ),
      (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card ≤ 1 := fun x =>
    (Finset.card_le_card support_monomial_subset).trans (by simp)
  have hcs : ∑ x ∈ t, (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card ≤ t.card :=
    (Finset.sum_le_sum fun x _ => hSupportCard x).trans (by simp)
  have hcard : (p * q).support.card ≤ C * C' := by
    rw [mul_eq_sum_monomial_support_product]
    exact ((Finset.card_le_card support_sum).trans Finset.card_biUnion_le).trans (hcs.trans ht)
  have hN : (t.card : ℝ) ≤ C * C' := by exact_mod_cast ht
  have hSupportCardSum : ∑ x ∈ t, ((monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card : ℝ) ≤ t.card := by
    exact_mod_cast hcs
  have hSumHeightLe : ∑ x ∈ t, coeffHeight2 (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)) ≤
      q.support.card * coeffHeight2 p + p.support.card * coeffHeight2 q := by
    calc ∑ x ∈ t, coeffHeight2 (monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2))
          ≤ ∑ x ∈ t, (logHeight₁ (p.coeff x.1) + logHeight₁ (q.coeff x.2)) :=
          Finset.sum_le_sum fun x _ => (coeff_height_monomial_le _ _).trans (logHeight₁_mul_le _ _)
      _ = q.support.card * coeffHeight2 p + p.support.card * coeffHeight2 q := by
          rw [htDef, Finset.sum_product, coeffHeight2, coeffHeight2, Finset.mul_sum, Finset.mul_sum]
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          simp [Finset.mul_sum]
  have hLogBound28 : (finrank ℚ F : ℝ) * Real.log t.card ≤ s * (C * C') :=
    mul_le_mul hs ((log_natCast_le_self _).trans hN) (Real.log_natCast_nonneg _) hs0
  have hH : coeffHeight2 (p * q) ≤ ((C * C') ^ 2 + 2 * (C * C') : ℕ) * s := by
    have h1 := coeff_height_sum_le t fun x => monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)
    rw [← mul_eq_sum_monomial_support_product] at h1
    have h2 : (∑ x ∈ t, ((monomial (x.1 + x.2) (p.coeff x.1 * q.coeff x.2)).support.card : ℝ)) *
        (finrank ℚ F * Real.log t.card) ≤ (C * C') * (s * (C * C')) :=
      mul_le_mul (hSupportCardSum.trans hN) hLogBound28 (mul_nonneg hw0 (Real.log_natCast_nonneg _)) (by positivity)
    have hp' : (q.support.card : ℝ) * coeffHeight2 p ≤ C' * (C * s) :=
      mul_le_mul (by exact_mod_cast hDeg25) hp3 (coeff_height_nonneg p) (by positivity)
    have hq' : (p.support.card : ℝ) * coeffHeight2 q ≤ C * (C' * s) :=
      mul_le_mul (by exact_mod_cast hp2) hq3 (coeff_height_nonneg q) (by positivity)
    push_cast
    nlinarith
  have hBound102 : (C * C') ^ 2 + 2 * (C * C') ≤ (C + C' + 1) ^ 4 := by
    have h1 : C * C' + 1 ≤ (C + C' + 1) ^ 2 := by nlinarith
    calc (C * C') ^ 2 + 2 * (C * C') ≤ (C * C' + 1) ^ 2 := by nlinarith
      _ ≤ ((C + C' + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (C + C' + 1) ^ 4 := by ring
  have hLeSelfPow : C + C' + 1 ≤ (C + C' + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  refine ⟨(totalDegree_mul p q).trans (by omega), hcard.trans (by nlinarith), hH.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBound102) hs0

theorem IsSizeBounded.sum2 {ι : Type} (hs : (finrank ℚ F : ℝ) ≤ s) (t : Finset ι) {f : ι → MvPolynomial τ F}
    (h : ∀ j ∈ t, IsSizeBounded C s (f j)) : IsSizeBounded (2 * (t.card + 1) ^ 2 * C) s (∑ j ∈ t, f j) := by
  classical
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  have hIndexWeightEq : (∑ j ∈ t, f j).totalDegree ≤ C :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => (h j hj).1)
  have hcs : ∑ j ∈ t, (f j).support.card ≤ t.card * C :=
    (Finset.sum_le_sum fun j hj => (h j hj).2.1).trans (by simp)
  have hcard : (∑ j ∈ t, f j).support.card ≤ t.card * C :=
    (Finset.card_le_card support_sum).trans (Finset.card_biUnion_le.trans hcs)
  have hSupportCardSum : ∑ j ∈ t, ((f j).support.card : ℝ) ≤ t.card * C := by exact_mod_cast hcs
  have hH : ∑ j ∈ t, coeffHeight2 (f j) ≤ t.card * (C * s) :=
    (Finset.sum_le_sum fun j hj => (h j hj).2.2).trans (by simp)
  have hLogBound28 : (finrank ℚ F : ℝ) * Real.log t.card ≤ s * t.card :=
    mul_le_mul hs (log_natCast_le_self _) (Real.log_natCast_nonneg _) hs0
  have h2 : (∑ j ∈ t, ((f j).support.card : ℝ)) * (finrank ℚ F * Real.log t.card) ≤ (t.card * C) * (s * t.card) :=
    mul_le_mul hSupportCardSum hLogBound28 (mul_nonneg hw0 (Real.log_natCast_nonneg _)) (by positivity)
  have hsq : t.card ≤ 2 * (t.card + 1) ^ 2 := by nlinarith
  refine ⟨hIndexWeightEq.trans (Nat.le_mul_of_pos_left _ (by positivity)), hcard.trans ?_, ?_⟩
  · exact Nat.mul_le_mul_right _ hsq
  · have h1 := coeff_height_sum_le t f
    have hn : ((t.card : ℝ) ^ 2 + t.card) * C ≤ (2 * ((t.card : ℝ) + 1) ^ 2) * C :=
      mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
    push_cast
    nlinarith

theorem IsSizeBounded.x_pow_mul (h : IsSizeBounded C s p) (b : τ) (N : ℕ) (hs : 0 ≤ s) : IsSizeBounded (C + N) s (X b ^ N * p) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  set e : τ →₀ ℕ := Finsupp.single b N
  have hX : (X b ^ N : MvPolynomial τ F) = monomial e 1 := X_pow_eq_monomial
  have hcoeff : ∀ α, (X b ^ N * p).coeff (α + e) = p.coeff α := fun α => by
    rw [hX, coeff_monomial_mul']
    simp
  have hsupp : (X b ^ N * p).support ⊆ p.support.image (· + e) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, hX, coeff_monomial_mul'] at hm
    split_ifs at hm with hle
    · refine Finset.mem_image.mpr ⟨m - e, MvPolynomial.mem_support_iff.mpr (by simpa using hm), tsub_add_cancel_of_le hle⟩
    · exact absurd rfl hm
  have hinj : Set.InjOn (· + e) (p.support : Set (τ →₀ ℕ)) := fun _ _ _ _ h => add_right_cancel h
  have hH : coeffHeight2 (X b ^ N * p) = coeffHeight2 p := by
    rw [coeff_height_eq_sum_of_support_subset _ hsupp, Finset.sum_image fun x hx y hy h => hinj hx hy h]
    simp only [hcoeff, coeffHeight2]
  refine ⟨(totalDegree_mul _ _).trans ?_, (Finset.card_le_card hsupp).trans (Finset.card_image_le.trans (by omega)),
    hH ▸ h3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right C N) hs)⟩
  have := totalDegree_X_pow (R := F) b N
  omega

theorem IsSizeBounded.pderiv2 (hs : (finrank ℚ F : ℝ) ≤ s) (h : IsSizeBounded C s p) (i : τ) :
    IsSizeBounded ((C + 1) ^ 2) s (pderiv i p) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  set e : τ →₀ ℕ := Finsupp.single i 1 with he
  set S := (MvPolynomial.pderiv i p).support with hS
  have hmem : ∀ m ∈ S, m + e ∈ p.support := fun m hm => by
    rw [hS, MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hinj : Set.InjOn (· + e) (S : Set (τ →₀ ℕ)) := fun _ _ _ _ h => add_right_cancel h
  have himage : S.image (· + e) ⊆ p.support := fun x hx => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    exact hmem m hm
  have hcard : S.card ≤ C :=
    ((Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card himage)).trans h2
  have hDegreeBound : ∀ m ∈ S, m.degree + 1 ≤ C := fun m hm => by
    have hle : (m + e).degree ≤ C := (le_totalDegree (hmem m hm)).trans h1
    rwa [map_add, he, Finsupp.degree_single] at hle
  have hDerivCoeffHeight : ∀ m ∈ S, logHeight₁ ((MvPolynomial.pderiv i p).coeff m) ≤
      logHeight₁ (p.coeff (m + e)) + finrank ℚ F * C := fun m hm => by
    rw [coeff_pderiv]
    refine (logHeight₁_mul_le _ _).trans (add_le_add le_rfl ?_)
    have hmi : m i + 1 ≤ C := (Nat.add_le_add_right (Finsupp.le_degree i m) 1).trans (hDegreeBound m hm)
    have hBound102 : logHeight₁ ((m i : F) + 1) ≤ finrank ℚ F * Real.log ((m i + 1 : ℕ) : ℝ) := by
      simpa using log_height_natCast_le (F := F) (m i + 1)
    refine hBound102.trans (mul_le_mul_of_nonneg_left ((log_natCast_le_self _).trans ?_) hw0)
    exact_mod_cast hmi
  have hshift : ∑ m ∈ S, logHeight₁ (p.coeff (m + e)) ≤ coeffHeight2 p := by
    rw [← Finset.sum_image (f := fun β => logHeight₁ (p.coeff β)) fun x hx y hy h => hinj hx hy h]
    exact sum_log_height_coeff_le_coeff_height2 _ _
  have hH : coeffHeight2 (MvPolynomial.pderiv i p) ≤ C * s + S.card * (finrank ℚ F * C) := by
    calc coeffHeight2 (MvPolynomial.pderiv i p)
          ≤ ∑ m ∈ S, (logHeight₁ (p.coeff (m + e)) + finrank ℚ F * C) := Finset.sum_le_sum hDerivCoeffHeight
      _ = ∑ m ∈ S, logHeight₁ (p.coeff (m + e)) + S.card * (finrank ℚ F * C) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (hshift.trans h3) le_rfl
  have hm : (S.card : ℝ) * (finrank ℚ F * C) ≤ C * (s * C) :=
    mul_le_mul (by exact_mod_cast hcard) (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
      (by positivity) (Nat.cast_nonneg _)
  refine ⟨?_, hcard.trans (by nlinarith), hH.trans ?_⟩
  · unfold totalDegree
    refine Finset.sup_le fun m hm => ?_
    have := hDegreeBound m hm
    change m.degree ≤ (C + 1) ^ 2
    nlinarith
  · push_cast
    nlinarith

omit [NumberField F] in
private theorem diagonal_eq_sum_monomial {r : ℕ} (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) :
    diagonal2 p = ∑ α ∈ p.support, monomial (Finsupp.mapDomain (Sum.elim id id) α) (p.coeff α) := by
  have hh : (aeval (Sum.elim X X) : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F →ₐ[F] _) =
      rename (Sum.elim id id) := MvPolynomial.algHom_ext fun s => by cases s <;> simp
  conv_lhs => rw [diagonal2, hh, p.as_sum]
  rw [map_sum]
  simp only [rename_monomial]

theorem IsSizeBounded.diagonal2 {r : ℕ} (hs : (finrank ℚ F : ℝ) ≤ s) {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F}
    (h : IsSizeBounded C s p) : IsSizeBounded ((C + 1) ^ 2) s (diagonal2 p) := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have hw0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := hw0.trans hs
  set f : (Fin (r + 1) ⊕ Fin (r + 1) →₀ ℕ) → MvPolynomial (Fin (r + 1)) F :=
    fun α => monomial (Finsupp.mapDomain (Sum.elim id id) α) (p.coeff α) with hf
  have hcs : ∑ α ∈ p.support, (f α).support.card ≤ p.support.card :=
    (Finset.sum_le_sum (g := fun _ => 1) fun α _ =>
      (Finset.card_le_card support_monomial_subset).trans (by simp)).trans (by simp)
  have hcard : (AdditionLawIdentities.diagonal2 p).support.card ≤ C := by
    rw [diagonal_eq_sum_monomial]
    exact ((Finset.card_le_card support_sum).trans Finset.card_biUnion_le).trans (hcs.trans h2)
  have hsum := coeff_height_sum_le p.support f
  rw [hf, ← diagonal_eq_sum_monomial, ← hf] at hsum
  have hSupportSumLe : ∑ α ∈ p.support, coeffHeight2 (f α) ≤ coeffHeight2 p :=
    Finset.sum_le_sum fun α _ => coeff_height_monomial_le _ _
  have hSupportCardSum : ∑ α ∈ p.support, ((f α).support.card : ℝ) ≤ C := by exact_mod_cast hcs.trans h2
  have hLogBound28 : (finrank ℚ F : ℝ) * Real.log p.support.card ≤ s * C :=
    mul_le_mul hs ((log_natCast_le_self _).trans (by exact_mod_cast h2)) (Real.log_natCast_nonneg _) hs0
  have hm : (∑ α ∈ p.support, ((f α).support.card : ℝ)) * (finrank ℚ F * Real.log p.support.card) ≤
      C * (s * C) :=
    mul_le_mul hSupportCardSum hLogBound28 (mul_nonneg hw0 (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨(totalDegree_diagonal_le p).trans (h1.trans (by nlinarith)), hcard.trans (by nlinarith), ?_⟩
  push_cast
  nlinarith

theorem IsSizeBounded.bihomComponent {r : ℕ} {p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F} (h : IsSizeBounded C s p)
    (d e : ℕ) : IsSizeBounded C s (bihomComponent d e p) := by
  have hsub := support_bihomComponent_subset d e p
  refine ⟨(totalDegree_le_of_support_subset hsub).trans h.1, (Finset.card_le_card hsub).trans h.2.1, le_trans ?_ h.2.2⟩
  calc coeffHeight2 (AdditionLawIdentities.bihomComponent d e p)
        = ∑ α ∈ (AdditionLawIdentities.bihomComponent d e p).support, logHeight₁ (p.coeff α) :=
        Finset.sum_congr rfl fun α hα => by rw [coeff_bihomComponent_of_mem hα]
    _ ≤ coeffHeight2 p := sum_log_height_coeff_le_coeff_height2 _ _

end ArithmeticResults.LogCotangent2.AdditionLawIdentities
