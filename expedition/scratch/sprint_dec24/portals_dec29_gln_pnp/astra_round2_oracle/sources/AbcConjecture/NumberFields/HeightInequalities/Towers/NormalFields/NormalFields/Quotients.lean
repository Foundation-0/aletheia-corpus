module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.NormalFields.Quotients
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open AbcNumberFields.V.Sharp (absAt)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}


variable {τ K : Type} [Field K] {w : τ → K}

theorem quotOfSize_mono {g g' : ℕ} {x : K} (h : g ≤ g') (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := hx
  exact ⟨a, b, BoundedLaws.bounded_mono h ha, BoundedLaws.bounded_mono h hb, hb0, hab⟩

theorem bounded_one' (g : ℕ) : Bounded g (1 : MvPolynomial τ ℤ) := by
  have := BoundedLaws.bounded_C (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  simpa using this

theorem quotOfSize_aeval {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded g P) : QuotOfSize g w (aeval w P) :=
  ⟨P, 1, hP, bounded_one' g, by simp, by simp⟩

theorem quotOfSize_var (i : τ) : QuotOfSize 1 w (w i) := by
  simpa using quotOfSize_aeval (w := w) (BoundedLaws.bounded_X i)

theorem quotOfSize_zero (g : ℕ) : QuotOfSize g w (0 : K) := by
  simpa using quotOfSize_aeval (w := w) (BoundedLaws.bounded_zero (σ := τ) g)

theorem quotOfSize_mul {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g') w (x * y) := by
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hb0', hab'⟩ := hy
  refine ⟨a * a', b * b', BoundedLaws.bounded_mul ha ha', BoundedLaws.bounded_mul hb hb', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hb0 hb0'
  · rw [map_mul, map_mul, ← hab, ← hab']; ring

theorem quotOfSize_add {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hb0', hab'⟩ := hy
  have h1 := BoundedLaws.bounded_mul ha hb'
  have h2 := BoundedLaws.bounded_mul ha' hb
  rw [add_comm g' g] at h2
  refine ⟨a * b' + a' * b, b * b', BoundedLaws.bounded_add h1 h2,
    BoundedLaws.bounded_mono (Nat.le_succ _) (BoundedLaws.bounded_mul hb hb'), ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hb0 hb0'
  · rw [map_mul, map_add, map_mul, map_mul, ← hab, ← hab']; ring

theorem quotOfSize_neg {g : ℕ} {x : K} (hx : QuotOfSize g w x) : QuotOfSize g w (-x) := by
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := hx
  exact ⟨-a, b, BoundedLaws.bounded_neg ha, hb, hb0, by rw [map_neg, ← hab]; ring⟩

theorem quotOfSize_sub {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g' + 1) w (x - y) := by
  simpa [sub_eq_add_neg] using quotOfSize_add hx (quotOfSize_neg hy)

theorem quotOfSize_div {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) (hy0 : y ≠ 0) :
    QuotOfSize (g + g') w (x / y) := by
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := hx
  obtain ⟨a', b', ha', hb', hb0', hab'⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero hb0' hy0
  refine ⟨a * b', b * a', BoundedLaws.bounded_mul ha hb', BoundedLaws.bounded_mul hb ha', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hb0 ha0
  · rw [map_mul, map_mul, ← hab, ← hab']; field_simp

theorem quotOfSize_pow {g : ℕ} {x : K} (hx : QuotOfSize g w x) (k : ℕ) : QuotOfSize (k * g) w (x ^ k) := by
  obtain ⟨a, b, ha, hb, hb0, hab⟩ := hx
  refine ⟨a ^ k, b ^ k, BoundedLaws.bounded_pow ha k, BoundedLaws.bounded_pow hb k, ?_, ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ hb0
  · rw [map_pow, map_pow, ← hab]; ring

theorem quotOfSize_sum {ι : Type} {g : ℕ} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, QuotOfSize g w (f i)) :
    QuotOfSize (S.card * (g + 1)) w (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using quotOfSize_zero (w := w) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine quotOfSize_mono (le_of_eq (by ring)) (quotOfSize_add (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem evalAt_eq_aeval_rename {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ)
    (hφ : w ∘ φ = Sum.elim c t) (Q : MvPolynomial (γ' ⊕ ι) ℤ) : AbcNumberFields.V.evalAt c t Q = aeval w (rename φ Q) := by
  rw [aeval_rename, hφ]
  simp [AbcNumberFields.V.evalAt, aeval_def, algebraMap_int_eq]

theorem quotOfSize_evalAt {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {Q : MvPolynomial (γ' ⊕ ι) ℤ} (hQ : Bounded m Q) : QuotOfSize m w (AbcNumberFields.V.evalAt c t Q) := by
  rw [evalAt_eq_aeval_rename c t φ hφ]
  exact quotOfSize_aeval (BoundedLaws.bounded_rename hQ φ)

theorem quotOfSize_evalRoot {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {ϑ : K} (hϑ : QuotOfSize m w ϑ) {P : Polynomial (MvPolynomial (γ' ⊕ ι) ℤ)} (hP : BoundedPoly m P) :
    QuotOfSize ((m + 1) ^ 3) w (AbcNumberFields.V.evalRoot c t ϑ P) := by
  unfold AbcNumberFields.V.evalRoot
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP.1)]
  refine quotOfSize_mono ?_ (quotOfSize_sum (g := m + m * m) _ _ fun i hi => ?_)
  · rw [Finset.card_range]
    have : m + m * m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    calc (m + 1) * (m + m * m + 1) ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (m + 1) ^ 3 := by ring
  · have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact quotOfSize_mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _)
      (quotOfSize_mul (quotOfSize_evalAt c t φ hφ (hP.2 i)) (quotOfSize_pow hϑ i))

theorem boundedPoly_derivative {ι : Type} {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)} (hP : BoundedPoly m P) :
    BoundedPoly (2 * m) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := hP.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hn : n + 1 ≤ m
  · have hC : ((n : MvPolynomial ι ℤ) + 1) = C ((n : ℤ) + 1) := by simp
    rw [hC, two_mul]
    refine BoundedLaws.bounded_mul (hP.2 _) (BoundedLaws.bounded_C ?_)
    have : n + 1 < 2 ^ m := lt_of_le_of_lt hn Nat.lt_two_pow_self
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), zero_mul]
    exact BoundedLaws.bounded_zero _

theorem coeff_sum_monomial_pderiv {ι : Type} (k : ι) (P : Polynomial (MvPolynomial ι ℤ)) (j : ℕ) :
    (P.sum fun n b => Polynomial.monomial n (pderiv k b)).coeff j = pderiv k (P.coeff j) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem boundedPoly_sum_monomial_pderiv {ι : Type} (k : ι) {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (hP : BoundedPoly m P) : BoundedPoly (2 * m) (P.sum fun n b => Polynomial.monomial n (pderiv k b)) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_sum_monomial_pderiv, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), map_zero]
  · rw [coeff_sum_monomial_pderiv]
    exact BoundedLaws.bounded_pderiv (hP.2 j) k

omit [Fintype σ] [DecidableEq σ] in
theorem quotOfSize_slope (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ ⊕ Fin s → K)
    (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t) {g₀ : ℕ} (hz : ∀ k, QuotOfSize 1 w (z k))
    (hϑ : QuotOfSize g₀ w ϑ) {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : BoundedPoly g₀ f)
    (hW : BoundedPoly g₀ 𝒮.W) (hW0 : AbcNumberFields.V.evalRoot c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) :
    QuotOfSize (2 * ((card γ + s) * ((2 * g₀ + 1) ^ 3 + 2)) + 2 * (2 * g₀ + 1) ^ 3 + 1) w
      (𝒮.slope c t ϑ z f) := by
  set H := (2 * g₀ + 1) ^ 3 with hH
  have hϑ' : QuotOfSize (2 * g₀) w ϑ := quotOfSize_mono (by omega) hϑ
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), BoundedPoly g₀ h →
      QuotOfSize ((card γ + s) * (H + 2)) w
        (∑ k, z k * AbcNumberFields.V.evalRoot c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))) := by
    intro h hh
    have := quotOfSize_sum (g := 1 + H) Finset.univ _ fun k _ =>
      quotOfSize_mul (hz k) (quotOfSize_evalRoot c t φ hφ hϑ' (boundedPoly_sum_monomial_pderiv k hh))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    exact quotOfSize_mono (le_of_eq (by ring)) this
  have hE : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), BoundedPoly g₀ h →
      QuotOfSize H w (AbcNumberFields.V.evalRoot c t ϑ (Polynomial.derivative h)) := fun h hh =>
    quotOfSize_evalRoot c t φ hφ hϑ' (boundedPoly_derivative hh)
  have key := quotOfSize_sub (hd f hf) (quotOfSize_div (quotOfSize_mul (hE f hf) (hd _ hW)) (hE _ hW) hW0)
  exact quotOfSize_mono (le_of_eq (by ring)) key

omit [Fintype σ] [DecidableEq σ] in
theorem quotOfSize_mul_logSlope {τ : Type} (𝒮 : Sheet γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ)
    (z : γ → ℚ) (l : σ ⊕ Fin r) (w : τ → ℚ) (g₀ : ℕ) (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t)
    (ζ : γ → τ) (hζ : w ∘ ζ = z) (i : τ) (hW : BoundedPoly g₀ 𝒮.W) (hB : BoundedPoly g₀ 𝒮.B)
    (hA : BoundedPoly g₀ (𝒮.A l)) (hϑ : QuotOfSize g₀ w ϑ) (hreg : 𝒮.Regular c t ϑ) :
    QuotOfSize (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.logSlope c t ϑ (Sum.elim z 0) l) := by
  have hz : ∀ k, QuotOfSize 1 w (Sum.elim z (0 : Fin s → ℚ) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using quotOfSize_var (w := w) (ζ k)
    · exact quotOfSize_zero 1
  have hcoord := hreg.2.2 l
  unfold Sheet.coord at hcoord
  have hA0 : AbcNumberFields.V.evalRoot c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at hcoord; exact hcoord rfl
  have hB0 : AbcNumberFields.V.evalRoot c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at hcoord; exact hcoord rfl
  have hEA := quotOfSize_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quotOfSize_evalRoot c t φ hφ hϑ hA)
  have hEB := quotOfSize_mono (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (quotOfSize_evalRoot c t φ hφ hϑ hB)
  have hsA := quotOfSize_slope 𝒮 c t ϑ _ φ hφ hz hϑ hA hW hreg.2.1
  have hsB := quotOfSize_slope 𝒮 c t ϑ _ φ hφ hz hϑ hB hW hreg.2.1
  have key := quotOfSize_mul (quotOfSize_var (w := w) i)
    (quotOfSize_sub (quotOfSize_div hsA hEA hA0) (quotOfSize_div hsB hEB hB0))
  refine quotOfSize_mono ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end AbcNumberFields.Extra.Towers.Normal.NormalFields.Quotients
