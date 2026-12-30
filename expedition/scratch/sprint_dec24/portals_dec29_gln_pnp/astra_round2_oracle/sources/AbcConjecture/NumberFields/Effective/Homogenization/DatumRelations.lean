import AbcConjecture.NumberFields.Effective.Homogenization.StatementDatum

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial

section Height

theorem lp_nonneg (a : ℤ) : 0 ≤ lp a := Real.log_nonneg (le_max_left _ _)

theorem lp_eq_zero_of_abs_le_one {a : ℤ} (h : |(a : ℝ)| ≤ 1) : lp a = 0 := by
  unfold lp
  rw [max_eq_left h, Real.log_one]

theorem lp_neg (a : ℤ) : lp (-a) = lp a := by
  unfold lp
  rw [Int.cast_neg, abs_neg]

theorem lp_add_le (a b : ℤ) : lp (a + b) ≤ lp a + lp b + Real.log 2 := by
  unfold lp
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' : |(a : ℝ)| ≤ max 1 |(a : ℝ)| := le_max_right _ _
  have hb' : |(b : ℝ)| ≤ max 1 |(b : ℝ)| := le_max_right _ _
  have key : max 1 |((a + b : ℤ) : ℝ)| ≤ max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2 := by
    rw [Int.cast_add]
    refine max_le (by nlinarith) ?_
    calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hpa : (0 : ℝ) < max 1 |(a : ℝ)| := lt_of_lt_of_le one_pos ha
  have hpb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_of_lt_of_le one_pos hb
  calc Real.log (max 1 |((a + b : ℤ) : ℝ)|) ≤ Real.log (max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) key
    _ = _ := by
        rw [Real.log_mul (mul_pos hpa hpb).ne' (by norm_num), Real.log_mul hpa.ne' hpb.ne']

theorem lp_sub_le (a b : ℤ) : lp (a - b) ≤ lp a + lp b + Real.log 2 := by
  rw [sub_eq_add_neg, ← lp_neg b]
  exact lp_add_le a (-b)

theorem lp_coeff_X_mul_X {σ : Type} (i j : σ) (m : σ →₀ ℕ) : lp ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply lp_eq_zero_of_abs_le_one
  rw [coeff_mul_X', coeff_X']
  split_ifs <;> simp

theorem lp_coeff_one {σ : Type} (m : σ →₀ ℕ) : lp ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply lp_eq_zero_of_abs_le_one
  rw [coeff_one]
  split_ifs <;> simp

theorem lp_coeff_sub_X_mul_X_le {σ : Type} (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    lp ((F - X i * X j).coeff m) ≤ lp (F.coeff m) + Real.log 2 := by
  rw [coeff_sub]
  have h := lp_sub_le (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [lp_coeff_X_mul_X] at h
  linarith

theorem lp_coeff_two_products_sub_one_le {σ : Type} (a b c d : σ) (m : σ →₀ ℕ) :
    lp ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  rw [coeff_sub, MvPolynomial.coeff_add]
  have h1 := lp_sub_le ((X a * X b : MvPolynomial σ ℤ).coeff m + (X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := lp_add_le ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d : MvPolynomial σ ℤ).coeff m)
  rw [lp_coeff_X_mul_X, lp_coeff_X_mul_X] at h2
  rw [lp_coeff_one] at h1
  linarith

theorem totalDegree_X_mul_X_le {σ : Type} (i j : σ) : (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Hom
variable {ι φ : Type} {s : ℕ}

theorem hom_eq_sum_rename (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    hom (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (tT : Tw' ι φ s) ^ (E - Finsupp.weight w a) := by
  unfold hom
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul, mul_one]

theorem hom_exponent_injective (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : Finsupp.mapDomain Sum.inl a + Finsupp.single (tT : Tw' ι φ s) (E - Finsupp.weight w a) =
      Finsupp.mapDomain Sum.inl b + Finsupp.single (tT : Tw' ι φ s) (E - Finsupp.weight w b)) : a = b := by
  ext i
  have := congrArg (fun m => m (Sum.inl i)) h
  simpa [Finsupp.mapDomain_apply, Sum.inl_injective, tT, Finsupp.single_apply] using this

theorem coeff_hom_eq (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (m : Tw' ι φ s →₀ ℕ) :
    (hom (φ := φ) (s := s) w E U).coeff m = 0 ∨ ∃ a, (hom (φ := φ) (s := s) w E U).coeff m = U.coeff a := by
  classical
  unfold hom
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support,
      Finsupp.mapDomain Sum.inl a + Finsupp.single (tT : Tw' ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, ?_⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [if_neg]
      intro h
      exact hba (hom_exponent_injective w E h)
    · intro h
      exact absurd ha h
  · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
    rw [if_neg]
    intro h
    exact hm ⟨a, ha, h⟩

theorem lp_coeff_hom_le {Q : ℕ} {J : ℝ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hJ : 0 ≤ J)
    (hU : ∀ a, (Q : ℝ) * lp (U.coeff a) ≤ J) (m : Tw' ι φ s →₀ ℕ) :
    (Q : ℝ) * lp ((hom (φ := φ) (s := s) w E U).coeff m) ≤ J := by
  rcases coeff_hom_eq w E U m with h | ⟨a, h⟩
  · rw [h, lp_eq_zero_of_abs_le_one (by simp), mul_zero]
    exact hJ
  · rw [h]
    exact hU a

theorem totalDegree_hom_le {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    (hom (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [hom_eq_sum_rename]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

theorem weight_le_mul {B : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ B * a.sum (fun _ e => e) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

theorem weight_le_maxSupportWeight (w : ι → ℕ) (U : MvPolynomial ι ℤ) {a : ι →₀ ℕ} (ha : a ∈ U.support) :
    Finsupp.weight w a ≤ MaxSupportWeight w U :=
  Finset.le_sup (f := fun a => Finsupp.weight w a) ha

theorem maxWeight_le_mul_of_totalDegree_le {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    MaxSupportWeight w U ≤ B * d := by
  unfold MaxSupportWeight
  refine Finset.sup_le fun a ha => (weight_le_mul w hw a).trans ?_
  exact Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU)

theorem aeval_monomial_scale {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ) (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem aeval_hom {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (x : Tw' ι φ s → R)
    (y : ι → R) (hx : ∀ i, x (Sum.inl i) = y i * x tT ^ w i) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (hom (φ := φ) (s := s) w E U) = x tT ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x tT ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [hom_eq_sum_rename, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, aeval_monomial_scale, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

theorem aeval_intCast {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on
  · simp
  · simp [*]
  · simp [*]

section Numbers

theorem kap_le {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, τ l ≤ 1 / 4) (l : ι) :
    kap n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold kap
  rw [Nat.ceil_le]
  unfold homogenizationDegree
  push_cast
  have h := hτ l
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem degree_bound_le_sizeBound {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ kH k := by
  unfold kH
  have h1 : k ≤ k ^ 8 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h3 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
  linarith

theorem two_le_sizeBound₂ {k : ℕ} (hk : 1 ≤ k) : 2 ≤ kH k := by
  unfold kH
  have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  linarith

end Numbers

section Values

theorem sig_value (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (uz : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (uz : ℚ) -
      (uz : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm, mul_comm (uz : ℚ) ((q : ℚ) ^ b),
    mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

theorem bezoutRelation_value_eq_zero (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (uz : ℤ) (hu : uz ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % uz : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      (((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) - ((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % uz) / uz : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((uz : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have hAq : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / uz = B
  push_cast
  rw [hAq]
  field_simp
  try ring

end Values

section Main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem slow_rho' {n s k Qc Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (hQJ : (Q' : ℝ) ≤ J) (hQ : Q' ≤ Qc)
    (hC : BlockC.CalcHyp s k Qc J z ρ u g τ γ) (i : Rl' κ φ s) :
    Slow (kH k) Q' (scH k * J) (rho' n k τ ρ u i) := by
  have hQ0 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hJ0 : 0 ≤ J := hQ0.trans hQJ
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3J : 3 * J ≤ (scH k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold scH
    push_cast
    nlinarith
  have hQpLogApprox : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left hlog hQ0).trans (by linarith)
  have hkap : ∀ l, kap n k τ l ≤ (n + 1) * k ^ 2 := kap_le n k τ (fun l => (hC.1 l).2)
  have hdeg := degree_bound_le_sizeBound hk hnk
  have h2 := two_le_sizeBound₂ hk
  have hcoef : ∀ P : MvPolynomial ι ℤ, Slow k Qc J P → ∀ a, (Q' : ℝ) * lp (P.coeff a) ≤ J := fun P hP a =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (lp_nonneg _)).trans (hP.2 a)
  have hhom : ∀ P : MvPolynomial ι ℤ, Slow k Qc J P →
      (hom (φ := φ) (s := s) (kap n k τ) (MaxSupportWeight (kap n k τ) P) P).totalDegree ≤ kH k ∧
      ∀ m, (Q' : ℝ) * lp ((hom (φ := φ) (s := s) (kap n k τ) (MaxSupportWeight (kap n k τ) P) P).coeff m) ≤ J :=
    fun P hP => ⟨(totalDegree_hom_le _ _ _ hP.1).trans ((Nat.add_le_add_left (maxWeight_le_mul_of_totalDegree_le _ hkap _ hP.1) k).trans hdeg),
      lp_coeff_hom_le _ _ _ hJ0 (hcoef P hP)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · show Slow (kH k) Q' (scH k * J)
        (hom (kap n k τ) (MaxSupportWeight (kap n k τ) (u j f)) (u j f) - X (qT j f 0) * X (qT j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((totalDegree_X_mul_X_le _ _).trans h2)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (lp_coeff_sub_X_mul_X_le
        (hom (φ := φ) (s := s) (kap n k τ) (MaxSupportWeight (kap n k τ) (u j f)) (u j f)) (qT j f 0) (qT j f 1) m) hQ0
      have h4 := hc m
      nlinarith
    · show Slow (kH k) Q' (scH k * J) (X (qT j f 2) * X tT + X (qT j f 3) * X (qT j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((totalDegree_X_mul_X_le _ _).trans h2) ((totalDegree_X_mul_X_le _ _).trans h2))) ?_), fun m => ?_⟩
      · rw [totalDegree_one]
        exact Nat.zero_le _
      · have h1 := mul_le_mul_of_nonneg_left (lp_coeff_two_products_sub_one_le
          (qT j f 2 : Tw' ι φ s) tT (qT j f 3) (qT j f 0) m) hQ0
        nlinarith

theorem aeval_rho'_eq_zero {n s k Qc : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (q : ℕ) (hq : q.Prime)
    (hC : BlockC.CalcHyp s k Qc J z ρ u g τ γ) (i : Rl' κ φ s) :
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (rho' n k τ ρ u i) = 0 := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  set x : Tw' ι φ s → ℚ := fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x tT ^ kap n k τ i := by
    intro i
    show (z i : ℚ) / (q : ℚ) ^ (iQ n k q J * kap n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ iQ n k q J) ^ kap n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show aeval x (hom (kap n k τ) (MaxSupportWeight (kap n k τ) (ρ i)) (ρ i)) = 0
    rw [aeval_hom _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => weight_le_maxSupportWeight _ _ ha), aeval_intCast,
      (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · have hu := ((hC.2.2 j j.isLt).1 f).2.2.1
    fin_cases a
    · show aeval x (hom (kap n k τ) (MaxSupportWeight (kap n k τ) (u j f)) (u j f) - X (qT j f 0) * X (qT j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X,
        aeval_hom _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => weight_le_maxSupportWeight _ _ ha), aeval_intCast]
      exact sig_value q (iQ n k q J) (ij q z u j f) (MaxSupportWeight (kap n k τ) (u j f)) hq0 _
    · show aeval x (X (qT j f 2) * X tT + X (qT j f 3) * X (qT j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact bezoutRelation_value_eq_zero q (iQ n k q J) (ij q z u j f) hq0 _ hu.ne'

theorem y'_pl' {n k q : ℕ} {J : ℝ} {s : ℕ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) {j : ℕ} (hj : j < s)
    (f : φ) : y' (s := s) n k q J z u (pl' s j f) = eval z (u j f) := by
  rw [pl', dif_pos hj]
  rfl

end Main

theorem relations_slow_and_vanish : HVb := by
  intro ι κ φ _ _ _ n s k _ _ _ hn hnk _ Qc Q' J z ρ u g τ γ q hJ hQc hC hq _
  have hk : 1 ≤ k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 := by
    have h1 : Q' + 1 ≤ 10 ^ 4 * k ^ 8 * (Q' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow two_ne_zero _))
  have hQJ : (Q' : ℝ) ≤ J := le_trans (by exact_mod_cast hN) hJ
  exact ⟨fun i => ⟨slow_rho' hk hnk hQJ (by omega) hC i, aeval_rho'_eq_zero q hq hC i⟩,
    fun j hj f => y'_pl' z u hj f⟩

end AbcNumberFields.E.Homog
