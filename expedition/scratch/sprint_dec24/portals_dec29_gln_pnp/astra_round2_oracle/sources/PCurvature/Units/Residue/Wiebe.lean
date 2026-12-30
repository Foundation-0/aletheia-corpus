import PCurvature.Units.WeightedDegree

noncomputable section
namespace PCurvatureTheory.Diag.Residue
open MvPolynomial Finset Matrix
variable {K ι α : Type} [Field K] {w : ι → ℕ} {d e : ℤ} {f g : MvPolynomial ι K}

theorem low_mono (h : Low w d f) (he : d ≤ e) : Low w e f := fun m hm => (h m hm).trans he

theorem low_mul (hf : Low w d f) (hg : Low w e g) : Low w (d + e) (f * g) := fun m hm => by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 (support_mul f g hm)
  have := hf a ha; have := hg b hb
  rw [map_add]; omega

theorem low_sum {s : Finset α} {f : α → MvPolynomial ι K} (h : ∀ a ∈ s, Low w d (f a)) : Low w d (∑ a ∈ s, f a) := fun m hm => by
  classical
  obtain ⟨a, ha, hm⟩ := mem_biUnion.1 (support_sum hm)
  exact h a ha m hm

theorem low_smul {S : Type} [SMulZeroClass S K] (c : S) (h : Low w d f) : Low w d (c • f) := fun m hm => h m (support_smul hm)

theorem low_X_pow (i : ι) (n : ℕ) : Low w (2 * w i * n) (X i ^ n : MvPolynomial ι K) := by
  simp only [Low, support_X_pow, mem_singleton, forall_eq, Finsupp.weight_single, smul_eq_mul]
  push_cast; linarith

variable [Fintype ι]

abbrev ex (m : ι → ℕ) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm m

theorem prod_X (m : ι → ℕ) : ∏ i, (X i : MvPolynomial ι K) ^ m i = monomial (ex m) 1 := by simp [monomial_eq]

variable [DecidableEq ι]

theorem low_det {A : Matrix ι ι (MvPolynomial ι K)} (a b : ι → ℤ) (h : ∀ i ν, Low w (a i + b ν) (A i ν)) :
    Low w (∑ i, a i + ∑ i, b i) A.det := by
  rw [det_apply]
  refine low_sum fun σ _ => low_smul _ ?_
  rw [← Equiv.sum_comp σ a, ← sum_add_distrib]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp [Low, support_one]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi]; exact low_mul (h _ _) ih

theorem det_sum {R : Type} [CommRing R] (s : Finset ℕ) (c : ι → ℕ → R) (r : ι → ι → ℕ → R) :
    (of fun i ν => ∑ m ∈ s, c ν m * r i ν m).det =
      ∑ m ∈ Fintype.piFinset fun _ : ι => s, (∏ ν, c ν (m ν)) * (of fun i ν => r i ν (m ν)).det := by
  simp only [det_apply', of_apply, prod_univ_sum, mul_sum, prod_mul_distrib]
  rw [sum_comm]; simp only [mul_left_comm]

theorem wiebe {M : ℕ} {c : ℤ} (hf : Low w d f) (hM : d + Fintype.card ι * c < M) (J : Matrix ι ι (MvPolynomial ι K))
    (h1 : ∀ i ν, Low w (2 * w ν * M + c) (J i ν)) (h2 : ∀ ν, Low w (-M + (2 * w ν * M + c)) (∑ i, X i * J i ν - X ν ^ (M + 1))) (hc : 0 ≤ c) :
    (f * J.det).coeff (ex fun _ => M) = constantCoeff f := by
  have h3 : ∀ ν ∉ (univ : Finset ι), ∀ i, J i ν = diagonal (fun i => X i ^ M) i ν := by simp
  generalize hs : (univ : Finset ι) = s at h3
  clear hs
  induction s using Finset.induction_on generalizing J with
  | empty => simp [show J = _ from Matrix.ext fun i ν => h3 ν (by simp) i, prod_X, coeff_mul_monomial', constantCoeff_eq]
  | insert ν s hν ih =>
    rw [← ih (J.updateCol ν ((X ν ^ M : MvPolynomial ι K) • Pi.single ν 1))]
    · let E μ := ∑ i, X i * J i μ - X μ ^ (M + 1)
      have e : X ν * J.det = (J.updateRow ν E).det + ∑ μ, Jᵀ.adjugate ν μ * X μ ^ (M + 1) := by
        change _ = _ + (Jᵀ.adjugate *ᵥ fun μ => X μ ^ (M + 1)) ν
        rw [← cramer_eq_adjugate_mulVec, cramer_transpose_apply, ← det_updateRow_add, ← smul_eq_mul, ← det_updateRow_sum J ν X]
        congr 2; funext μ; simp [E]
      have small : (f * (J.updateRow ν E).det).coeff (.single ν 1 + ex fun _ => M) = 0 := notMem_support_iff.1 fun h => by
        have := low_mul hf (low_det (A := J.updateRow ν E) (Pi.single ν (-M)) (fun μ => 2 * w μ * M + c) fun i μ => by
          by_cases h : i = ν <;> simp [h, h1, h2, E]) _ h
        rw [map_add, Finsupp.weight_eq_sum w (ex _)] at this
        simp [sum_add_distrib, ← sum_mul, ← mul_sum] at this
        linarith [Int.natCast_nonneg (Finsupp.weight w (.single ν 1))]
      rw [← coeff_X_mul _ ν, mul_left_comm, e, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, small, zero_add, mul_sum, coeff_sum, Fintype.sum_eq_single ν]
      · rw [← coeff_X_mul (ex _) ν, adjugate_apply, updateRow_transpose, det_transpose, det_updateCol_smul]
        congr 1; ring_nf
      · intro μ h
        simp [← mul_assoc, X_pow_eq_monomial, coeff_mul_monomial', h, -Finsupp.single_add]
    · intro i μ
      rw [updateCol_apply]; split_ifs with h
      · by_cases hi : i = ν
        · simpa [hi, h] using low_mono (low_X_pow (K := K) (w := w) ν M) (le_add_of_nonneg_right hc)
        · simp [hi, Low]
      · exact h1 i μ
    · intro μ
      by_cases h : μ = ν
      · simp [h, Pi.single_apply, pow_succ', Low]
      · simpa [h] using h2 μ
    · intro μ hμ i
      by_cases h : μ = ν
      · by_cases hi : i = ν <;> simp [h, hi]
      · simp [h, h3, hμ]

theorem alternating {r : ι → ι → ℕ → MvPolynomial ι K} {z : ι → ℕ → MvPolynomial ι K} {c M : ℕ}
    (hr : ∀ i ν (m : ℕ), Low w ((2 * w ν - 1) * m + c) (r i ν m)) (hz : ∀ ν (m : ℕ), Low w ((2 * w ν - 1) * m + c) (z ν (m + 1)))
    (z0 : ∀ ν, z ν 0 = 1) (rel : ∀ ν m, ∑ i, X i * r i ν m = z ν (m + 1) + X ν * z ν m) (hf : Low w d f) (hM : d + Fintype.card ι * c < M) :
    constantCoeff f = ∑ m ∈ Fintype.piFinset fun _ : ι => range (M + 1), (∏ ν, (-1) ^ m ν) * (f * (of fun i ν => r i ν (m ν)).det).coeff (ex m) := by
  rw [← wiebe hf hM (of fun i ν => ∑ m ∈ range (M + 1), (-1 : K) ^ m • X ν ^ (M - m) * r i ν m) _ _ (by simp), det_sum, mul_sum, coeff_sum]
  · refine sum_congr rfl fun m hm => ?_
    have : ex (fun _ : ι => M) = ex (fun i => M - m i) + ex m := by ext i; have := Fintype.mem_piFinset.1 hm i; simp; grind
    rw [mul_left_comm, prod_smul, prod_X, smul_mul_assoc, coeff_smul, this, coeff_monomial_mul, one_mul, smul_eq_mul]
  · intro i ν
    rw [of_apply]
    refine low_sum fun m hm => low_mono (low_mul (low_smul _ (low_X_pow _ _)) (hr i ν m)) ?_
    rw [Nat.cast_sub (mem_range_succ_iff.1 hm)]; linarith [Int.natCast_nonneg m]
  · intro ν
    let T (m : ℕ) : MvPolynomial ι K := (-1) ^ m * X ν ^ (M + 1 - m) * z ν m
    simp only [of_apply, mul_sum, mul_left_comm (X _)]
    rw [sum_comm, sum_congr rfl (g := fun m => T m - T (m + 1)), sum_range_sub']
    · convert low_smul ((-1 : K) ^ M) (hz ν M) using 1
      · ring
      · simp [T, z0, smul_eq_C_mul, pow_succ]
    · intro m hm
      rw [← mul_sum, rel]
      simp [T, smul_eq_C_mul, Nat.succ_sub (mem_range_succ_iff.1 hm)]; ring

end PCurvatureTheory.Diag.Residue
