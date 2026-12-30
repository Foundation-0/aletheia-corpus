import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.OneConjugateParts

noncomputable section
namespace AbcNumberFields.D
open MvPolynomial AbcFoundations.WittJets.WittPolynomials

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem mem_dLe_of_le {ω : ι → ℝ} {x y : ℝ} {Q : O K dep} (h : Q ∈ weightedDegreeLE p dep K ω x) (hxy : x ≤ y) :
    Q ∈ weightedDegreeLE p dep K ω y :=
  mem_dLe.2 fun a ha => (mem_dLe.1 h a ha).trans hxy

theorem C_mem_dLe (ω : ι → ℝ) (c : K) : (C c : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
  classical
  refine mem_dLe.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simp [AbcFoundations.WittJets.WittPolynomials.deg]
  · exact absurd rfl ha

theorem X_pow_mem_dEq (v : Var dep) (e : ℕ) : (X v ^ e : O K dep) ∈ dEq p dep K 1 (e * AbcFoundations.WittJets.WittPolynomials.dv p v) := by
  classical
  refine mem_dEq.2 fun a ha => ?_
  simp only [X_pow_eq_monomial, support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  rw [AbcFoundations.WittJets.WittPolynomials.deg, Finsupp.weight_single, nsmul_eq_mul]
  simp

theorem X_mem_weightedDegreeLE (v : Var dep) : (X v : O K dep) ∈ weightedDegreeLE p dep K 1 (AbcFoundations.WittJets.WittPolynomials.dv p v) := by
  have h := X_pow_mem_dEq (p := p) (K := K) v 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  exact mem_dLe.2 fun a ha => (mem_dEq.1 h a ha).le

theorem prod_pow_mem_dLe {σ : Type} (f : σ → O K dep) {γ : ℝ} (hf : ∀ i, f i ∈ weightedDegreeLE p dep K 1 γ)
    (S : Finset σ) (e : σ → ℕ) : ∏ i ∈ S, f i ^ e i ∈ weightedDegreeLE p dep K 1 (∑ i ∈ S, (e i : ℝ) * γ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact C_mem_dLe 1 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact dLe_mul (dLe_pow (hf i) _) ih

theorem aeval_mem_dLe {σ : Type} (f : σ → O K dep) {γ : ℝ} (hf : ∀ i, f i ∈ weightedDegreeLE p dep K 1 γ)
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) : aeval f F ∈ weightedDegreeLE p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  exact prod_pow_mem_dLe f hf s.support s

end degrees


section towers
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem natCast_mul_one_div (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_mul, mul_comm, ← mul_assoc, one_div_mul_cancel hp0, one_mul]

theorem X_levelZero_coord_mem_degreeLe (l : Fin 5) : (X (depthTwoCoord l 0) : O K depthTwo) ∈ weightedDegreeLE p depthTwo K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := X_mem_weightedDegreeLE (p := p) (K := K) (depthTwoCoord l 0)
  have hv : AbcFoundations.WittJets.WittPolynomials.dv p (depthTwoCoord l 0) = 1 / p := by
    simp only [AbcFoundations.WittJets.WittPolynomials.dv, depthTwoCoord, depthTwo, Fin.val_zero, zero_add, pow_one]
    rw [div_eq_div_iff (pow_ne_zero 2 hp0) hp0]
    ring
  rwa [hv] at h

omit [Fact p.Prime] in
theorem bar_X_zero_eq_X_coord_pow : bar p depthTwo K (X 0) = X (depthTwoCoord 0 0) ^ p := by
  rw [bar, aeval_X]
  simp [uni, depthTwoCoord, WittVector.coeff_mk]

theorem coeff_pow_mem_null₀ (r : Fin 2 → WittVector p (O K depthTwo)) {k : ℕ} (hk : 1 ≤ k)
    (v : Var (fun _ : Fin 2 => 2)) (e : ℕ) (he : (e : ℝ) * AbcFoundations.WittJets.WittPolynomials.dv p v = 1) :
    (r v.1.1).coeff v.1.2 ^ e ∈ null₀ p K 2 k r := by
  have h := X_pow_mem_dEq (p := p) (K := K) v e
  rw [he] at h
  rw [null₀, Submodule.mem_map]
  refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨mem_dGe.2 fun a ha => (mem_dEq.1 h a ha).ge,
    mem_dLe.2 fun a ha => (mem_dEq.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
  simp [ev]

theorem rel_mem_null₀ (r : Fin 2 → WittVector p (O K depthTwo)) {k : ℕ} (hk : 1 ≤ k) (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ null₀ p K 2 k r ∧ (r q).coeff 1 ∈ null₀ p K 2 k r := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨coeff_pow_mem_null₀ r hk ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [AbcFoundations.WittJets.WittPolynomials.dv, zero_add, pow_one]
    rw [sq, mul_div_assoc', div_self (mul_ne_zero hp0 hp0)]
  · have := coeff_pow_mem_null₀ r hk ⟨(q, 1), by norm_num⟩ 1 (by
      simp only [AbcFoundations.WittJets.WittPolynomials.dv, Nat.cast_one, one_mul]
      exact div_self (pow_ne_zero _ hp0))
    simpa using this


theorem monomial_split (hS : CoprimeForms) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (h01 : MvPolynomial.eval ![0, 1] Δ ≠ 0) {i j : ℕ} (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : O K depthTwo, X (depthTwoCoord 0 0) ^ i * X (depthTwoCoord 2 0) ^ j =
      a * aeval ![X (depthTwoCoord 0 0), X (depthTwoCoord 2 0)] Δ ^ (p * T) + b * bar p depthTwo K (X 0) ^ (n + 1) ∧
      a ∈ weightedDegreeLE p depthTwo K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ weightedDegreeLE p depthTwo K 1 ((T * δ : ℕ) : ℝ) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos hp.pos n.succ_pos
  have hle : p * T * δ + (p * (n + 1) - 1) ≤ p * (T * δ + n + 1) :=
    calc p * T * δ + (p * (n + 1) - 1) ≤ p * T * δ + p * (n + 1) := Nat.add_le_add_left (Nat.sub_le _ _) _
      _ = p * (T * δ + n + 1) := by ring
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) := by
    rw [← hij]
    exact (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := hS K Δ δ (p * T) (p * (n + 1) - 1) (p * (T * δ + n + 1)) hΔ h01 hle _ hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (depthTwoCoord 0 0), X (depthTwoCoord 2 0)] : Fin 2 → O K depthTwo) l ∈ weightedDegreeLE p depthTwo K 1 (1 / p) := by
    intro l
    fin_cases l
    · simpa using X_levelZero_coord_mem_degreeLe (p := p) (K := K) 0
    · simpa using X_levelZero_coord_mem_degreeLe (p := p) (K := K) 2
  refine ⟨aeval ![X (depthTwoCoord 0 0), X (depthTwoCoord 2 0)] A, aeval ![X (depthTwoCoord 0 0), X (depthTwoCoord 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (depthTwoCoord 0 0), X (depthTwoCoord 2 0)] : MvPolynomial (Fin 2) K →ₐ[K] O K depthTwo) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, bar_X_zero_eq_X_coord_pow, ← pow_mul]
  · have := aeval_mem_dLe _ hf hA
    rwa [natCast_mul_one_div] at this
  · have := aeval_mem_dLe _ hf hB
    rwa [natCast_mul_one_div] at this


theorem eta_pow_split (hS : CoprimeForms) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (h01 : MvPolynomial.eval ![0, 1] Δ ≠ 0) :
    ∃ a b : O K depthTwo, (X (depthTwoCoord 3 0) * X (depthTwoCoord 0 0) + X (depthTwoCoord 4 0) * X (depthTwoCoord 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (depthTwoCoord 0 0), X (depthTwoCoord 2 0)] Δ ^ (p * T) + b * bar p depthTwo K (X 0) ^ (n + 1) ∧
      a ∈ weightedDegreeLE p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weightedDegreeLE p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : O K depthTwo,
      y = a * aeval ![X (depthTwoCoord 0 0), X (depthTwoCoord 2 0)] Δ ^ (p * T) + b * bar p depthTwo K (X 0) ^ (n + 1) ∧
      a ∈ weightedDegreeLE p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weightedDegreeLE p depthTwo K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := monomial_split (p := p) hS hΔ h01 (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : O K depthTwo) ∈ weightedDegreeLE p depthTwo K 1 0 := by
      rw [← map_natCast (C : K →+* O K depthTwo)]
      exact C_mem_dLe 1 _
    have hc := dLe_mul (dLe_mul hch (dLe_pow (X_levelZero_coord_mem_degreeLe (p := p) (K := K) 3) i))
      (dLe_pow (X_levelZero_coord_mem_degreeLe (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', natCast_mul_one_div] at hc
    refine ⟨_ * a, _ * b, ?_, dLe_mul hc ha, dLe_mul hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : O K depthTwo) * X (depthTwoCoord 3 0) ^ i *
      X (depthTwoCoord 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

theorem geom_mem_dLe (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : O K depthTwo) ^ p) ^ i *
      ((X (depthTwoCoord 3 0) * X (depthTwoCoord 0 0) + X (depthTwoCoord 4 0) * X (depthTwoCoord 2 0)) ^ p) ^ (L - 1 - i) ∈
      weightedDegreeLE p depthTwo K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (depthTwoCoord 3 0) * X (depthTwoCoord 0 0) + X (depthTwoCoord 4 0) * X (depthTwoCoord 2 0) : O K depthTwo) ∈
      weightedDegreeLE p depthTwo K 1 (1 / p + 1 / p) :=
    add_mem (dLe_mul (X_levelZero_coord_mem_degreeLe 3) (X_levelZero_coord_mem_degreeLe 0))
      (dLe_mul (X_levelZero_coord_mem_degreeLe 4) (X_levelZero_coord_mem_degreeLe 2))
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by
    rw [mul_add, mul_one_div_cancel hp0]
    norm_num
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : O K depthTwo) ^ p) ^ i ∈ weightedDegreeLE p depthTwo K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact C_mem_dLe 1 _
  have h := dLe_mul hm (dLe_pow (dLe_pow hη p) (L - 1 - i))
  rw [h2] at h
  refine mem_dLe_of_le h ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  linarith

theorem forms_identity {R : Type} [CommRing R] {M H P A E₀ E₁ D x w₀ w₁ e g a b : R} (hM : M = H + e * g)
    (hH : H = a * D + b * x) (hP : D * P = A * x + E₀ * w₀ + E₁ * w₁) :
    M * P = x * (a * A + b * P) + w₀ * (a * E₀) + w₁ * (a * E₁) + e * (g * P) := by
  linear_combination P * hM + P * hH + a * hP

end towers

theorem forms_step : FormsStep := by
  intro p hp K hK hKp r m Δ P A E0 E1 δ T n c k hS hm hr1 hΔ h01 hP hA hE0 hE1 hrel hk1 hk
  have hL := eta_pow_split (p := p) (K := K) hS hΔ h01 (T := T) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  have hg := geom_mem_dLe (p := p) m (T * δ + n + 1)
  have h1 : (C m : O K depthTwo) ^ p - (X (depthTwoCoord 3 0) * X (depthTwoCoord 0 0) + X (depthTwoCoord 4 0) * X (depthTwoCoord 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : O K depthTwo) ^ p)
    ((X (depthTwoCoord 3 0) * X (depthTwoCoord 0 0) + X (depthTwoCoord 4 0) * X (depthTwoCoord 2 0)) ^ p) (T * δ + n + 1)
  have hexp : (C m : O K depthTwo) ^ (p * (T * δ + n + 1)) =
      (X (depthTwoCoord 3 0) * X (depthTwoCoord 0 0) + X (depthTwoCoord 4 0) * X (depthTwoCoord 2 0)) ^ (p * (T * δ + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : O K depthTwo) ^ p) ^ i *
        ((X (depthTwoCoord 3 0) * X (depthTwoCoord 0 0) + X (depthTwoCoord 4 0) * X (depthTwoCoord 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : O K depthTwo) * h2 + (∑ i ∈ Finset.range (T * δ + n + 1), ((C m : O K depthTwo) ^ p) ^ i *
      ((X (depthTwoCoord 3 0) * X (depthTwoCoord 0 0) + X (depthTwoCoord 4 0) * X (depthTwoCoord 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i)) * h1
  have hid := forms_identity hexp hη hrel
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    have := hk
    rw [mul_assoc] at this
    exact_mod_cast this
  have hLr : ((T * δ + n + 1 : ℕ) : ℝ) = ((T * δ : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have hNr : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := rel_mem_null₀ r hk1 0
  have he := (rel_mem_null₀ r hk1 1).1
  have hmem : (C m : O K depthTwo) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {bar p depthTwo K (X 0) ^ (n + 1)} ⊔ null₀ p K 2 k r) * weightedDegreeLE p depthTwo K 1 k := by
    rw [hid]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (mem_dLe_of_le (dLe_mul ha hA) ?_) (mem_dLe_of_le (dLe_mul hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (mem_dLe_of_le (dLe_mul ha hE0) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (mem_dLe_of_le (dLe_mul ha hE1) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (mem_dLe_of_le (dLe_mul hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : O K depthTwo) ^ (p * (T * δ + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end AbcNumberFields.D
