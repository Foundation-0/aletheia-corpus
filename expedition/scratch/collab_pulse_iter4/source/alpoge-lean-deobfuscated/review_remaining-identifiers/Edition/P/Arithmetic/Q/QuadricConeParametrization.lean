/- Reading edition
Works over an algebraically closed field of characteristic zero with δ² = −2 and
β⁸ = γ⁸ = 4. For a point on both quadrics with a transcendental coordinate ratio,
the homogeneous vanishing locus is the entire intersection of the quadrics.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace quadric_cone_closed

def A {k : Type} [Field k] (β κ : k) : Polynomial k :=
  Polynomial.C (β ^ 2) - Polynomial.C κ * Polynomial.X ^ 2

def B {k : Type} [Field k] (δ β κ : k) : Polynomial k :=
  Polynomial.C (δ / β ^ 2) * Polynomial.X ^ 2 + Polynomial.C κ

def conicParam {k L : Type} [Field k] [Field L] [Algebra k L] (σ β : k) (p q : L) : Fin 4 → L :=
  ![algebraMap k L (1 / 2) * (p * q + 1), algebraMap k L (1 / (2 * σ)) * (p * q - 1),
    algebraMap k L (1 / β) * p, q]

theorem reduce2 {k : Type} [Field k] (σ δ β κ : k) (G : MvPolynomial (Fin 4) k) :
    ∃ (m : ℕ) (e o : Polynomial k), ∀ (L : Type) [Field L] [Algebra k L] (p q : L),
      q ^ 2 * Polynomial.aeval p (A β κ) + Polynomial.aeval p (B δ β κ) = 0 →
      Polynomial.aeval p (A β κ) ^ m * MvPolynomial.aeval (conicParam σ β p q) G =
        Polynomial.aeval p e + q * Polynomial.aeval p o := by
  induction G using MvPolynomial.induction_on with
  | C c => exact ⟨0, Polynomial.C c, 0, fun L _ _ p q _ => by simp⟩
  | add hOneLe11 G2 h1 h2 =>
    obtain ⟨m1, e1, coefOne, h1⟩ := h1
    obtain ⟨hRootMult, e2, coefTwo, h2⟩ := h2
    refine ⟨m1 + hRootMult, A β κ ^ hRootMult * e1 + A β κ ^ m1 * e2, A β κ ^ hRootMult * coefOne + A β κ ^ m1 * coefTwo,
      fun L _ _ p q hr => ?_⟩
    have g1 := h1 L p q hr
    have g2 := h2 L p q hr
    simp only [map_add, map_mul, map_pow]
    linear_combination (Polynomial.aeval p (A β κ)) ^ hRootMult * g1 +
      (Polynomial.aeval p (A β κ)) ^ m1 * g2
  | mul_X G i h =>
    obtain ⟨m, e, o, h⟩ := h
    fin_cases i
    · refine ⟨m + 1, Polynomial.C (1 / 2) * (A β κ * e - B δ β κ * Polynomial.X * o),
        Polynomial.C (1 / 2) * (A β κ * (Polynomial.X * e + o)), fun L _ _ p q hr => ?_⟩
      have g := h L p q hr
      simp only [map_mul, map_sub, map_add, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.aeval_X]
      show _ * (_ * (algebraMap k L (1 / 2) * (p * q + 1))) = _
      linear_combination (Polynomial.aeval p (A β κ) * (algebraMap k L (1 / 2) * (p * q + 1))) * g
        + (algebraMap k L (1 / 2) * p * Polynomial.aeval p o) * hr
    · refine ⟨m + 1, Polynomial.C (1 / (2 * σ)) * (-(A β κ * e) - B δ β κ * Polynomial.X * o),
        Polynomial.C (1 / (2 * σ)) * (A β κ * (Polynomial.X * e - o)),
        fun L _ _ p q hr => ?_⟩
      have g := h L p q hr
      simp only [map_mul, map_sub, map_neg, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.aeval_X]
      show _ * (_ * (algebraMap k L (1 / (2 * σ)) * (p * q - 1))) = _
      linear_combination
        (Polynomial.aeval p (A β κ) * (algebraMap k L (1 / (2 * σ)) * (p * q - 1))) * g
        + (algebraMap k L (1 / (2 * σ)) * p * Polynomial.aeval p o) * hr
    · refine ⟨m + 1, Polynomial.C (1 / β) * (A β κ * Polynomial.X * e),
        Polynomial.C (1 / β) * (A β κ * Polynomial.X * o), fun L _ _ p q hr => ?_⟩
      have g := h L p q hr
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.aeval_X]
      show _ * (_ * (algebraMap k L (1 / β) * p)) = _
      linear_combination (Polynomial.aeval p (A β κ) * (algebraMap k L (1 / β) * p)) * g
    · refine ⟨m + 1, -(B δ β κ * o), A β κ * e, fun L _ _ p q hr => ?_⟩
      have g := h L p q hr
      simp only [map_mul, map_neg, MvPolynomial.aeval_X]
      show _ * (_ * q) = _
      linear_combination (Polynomial.aeval p (A β κ) * q) * g + Polynomial.aeval p o * hr


theorem aeval_smul_homogeneous {k L : Type} [Field k] [CommRing L] [Algebra k L]
    {G : MvPolynomial (Fin 4) k} {n : ℕ} (hG : G.IsHomogeneous n) (c : L) (y : Fin 4 → L) :
    MvPolynomial.aeval (c • y) G = c ^ n * MvPolynomial.aeval y G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d.degree = n := by
    have := hG (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.degree_eq_weight_one]
    exact this
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← hd']
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  ring

theorem algebraic_mem_range_algClosed {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {x : L}
    (hx : IsAlgebraic k x) : ∃ c : k, algebraMap k L c = x :=
  minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))

theorem sqrt_mem_range_algClosed {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {x : L} {d : k}
    (h : x ^ 2 = algebraMap k L d) : ∃ c : k, algebraMap k L c = x := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq d (n := 2) (by norm_num)
  have h2 : (x - algebraMap k L t) * (x + algebraMap k L t) = 0 := by
    rw [← ht, map_pow] at h
    linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact ⟨t, by linear_combination -h3⟩
  · exact ⟨-t, by rw [map_neg]; linear_combination -h3⟩

theorem not_nonconstant_of_scalar {k L : Type} [Field k] [Field L] [Algebra k L] (a : Fin 4 → L) (c : L)
    (v : Fin 4 → k) (h : ∀ i, a i = c * algebraMap k L (v i)) : ¬ HasTranscendentalRatio k a := by
  rintro ⟨i, j, ht⟩
  apply ht
  rw [h i, h j]
  by_cases hc : c = 0
  · simp only [hc, zero_mul, div_zero]
    exact isAlgebraic_zero
  · rw [mul_div_mul_left _ _ hc, ← map_div₀]
    exact isAlgebraic_algebraMap _

theorem quadric_smul {k L : Type} [Field k] [Field L] [Algebra k L] {δ β γ : k}
    {y : Fin 4 → L} (hy : SatisfiesOcticQuadrics δ β γ y) (c : L) : SatisfiesOcticQuadrics δ β γ (c • y) := by
  obtain ⟨h1, h2⟩ := hy
  simp only [Algebra.smul_def] at h1 h2
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
    linear_combination c ^ 2 * h1
  · simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
    linear_combination c ^ 2 * h2

theorem quadric_aux_ne_zero {k : Type} [Field k] [CharZero k] {δ β γ σ κ : k} (hδ : δ ^ 2 = -2) (hβ : β ≠ 0)
    (hσ : σ ≠ 0) (hs : δ * σ ^ 2 = γ ^ 2) (hκ : κ * (4 * σ) = δ * γ) (t : k)
    (ht : κ * t ^ 2 = β ^ 2) : δ / β ^ 2 * t ^ 2 + κ ≠ 0 := by
  intro H
  have hdb : δ / β ^ 2 * β ^ 2 = δ := div_mul_cancel₀ δ (pow_ne_zero 2 hβ)
  have e1 : δ + κ ^ 2 = 0 := by linear_combination κ * H - (δ / β ^ 2) * ht - hdb
  have e2 : (16 * κ ^ 2 - δ ^ 3) * σ ^ 2 = 0 := by
    linear_combination (κ * (4 * σ) + δ * γ) * hκ - δ ^ 2 * hs
  have hCubic : 16 * κ ^ 2 - δ ^ 3 = 0 :=
    (mul_eq_zero.mp e2).resolve_right (pow_ne_zero 2 hσ)
  have hDelta : δ * 14 = 0 := by linear_combination 16 * e1 - hCubic - δ * hδ
  have hDeltaNeZero : δ ≠ 0 := by
    rintro rfl
    norm_num at hδ
  exact hDeltaNeZero ((mul_eq_zero.mp hDelta).resolve_right (by norm_num))

theorem even_odd_eq_zero {k : Type} [Field k] (δ β κ r : k) (hr : κ * r ^ 2 = β ^ 2) (hTwoRNeZero : r + r ≠ 0)
    (hκ : κ ≠ 0) (hB : (B δ β κ).eval r ≠ 0) (e o : Polynomial k)
    (h : e ^ 2 * A β κ + B δ β κ * o ^ 2 = 0) : e = 0 ∧ o = 0 := by
  have hA : A β κ = Polynomial.C (-κ) *
      ((Polynomial.X - Polynomial.C r) * (Polynomial.X + Polynomial.C r)) := by
    simp only [A, ← hr, map_mul, map_pow, map_neg]
    ring
  have hX : (Polynomial.X - Polynomial.C r) * (Polynomial.X + Polynomial.C r) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero r) (Polynomial.X_add_C_ne_zero r)
  have hANeZero8 : A β κ ≠ 0 := by
    rw [hA]
    exact mul_ne_zero (by simpa using hκ) hX
  have hB0 : B δ β κ ≠ 0 := fun h0 => hB (by rw [h0, Polynomial.eval_zero])
  have hRootMultA : Polynomial.rootMultiplicity r (A β κ) = 1 := by
    rw [hA, Polynomial.rootMultiplicity_mul (hA ▸ hANeZero8), Polynomial.rootMultiplicity_C,
      Polynomial.rootMultiplicity_mul hX, Polynomial.rootMultiplicity_X_sub_C_self,
      Polynomial.rootMultiplicity_eq_zero]
    simpa [Polynomial.IsRoot] using hTwoRNeZero
  have hRootMultB : Polynomial.rootMultiplicity r (-B δ β κ) = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot] using hB)
  by_cases ho : o = 0
  · subst ho
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, mul_eq_zero, pow_eq_zero_iff, hANeZero8, or_false] at h
    exact ⟨h, rfl⟩
  · exfalso
    have h' : e * e * A β κ = -B δ β κ * (o * o) := by linear_combination h
    have hne2 : -B δ β κ * (o * o) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hB0) (mul_ne_zero ho ho)
    have he : e ≠ 0 := by
      rintro rfl
      exact hne2 (by rw [← h']; ring)
    have m1 := Polynomial.rootMultiplicity_mul (x := r) (h' ▸ hne2)
    have hRootMult := Polynomial.rootMultiplicity_mul (x := r) hne2
    have hRootMulE := Polynomial.rootMultiplicity_mul (x := r) (mul_ne_zero he he)
    have hRootMulO := Polynomial.rootMultiplicity_mul (x := r) (mul_ne_zero ho ho)
    rw [h'] at m1
    omega


theorem chart2 {k L : Type} [Field k] [Field L] [Algebra k L] {δ β γ σ κ : k} (hδ : δ ≠ 0)
    (hβ : β ≠ 0) (hσ : σ ≠ 0) (h2 : (2 : k) ≠ 0) (hs : δ * σ ^ 2 = γ ^ 2)
    (hκ : κ * (4 * σ) = δ * γ) {y : Fin 4 → L} (hy : SatisfiesOcticQuadrics δ β γ y)
    (h1 : y 0 - algebraMap k L σ * y 1 = 1) :
    conicParam σ β (algebraMap k L β * y 2) (y 3) = y ∧
      y 3 ^ 2 * Polynomial.aeval (algebraMap k L β * y 2) (A β κ) +
        Polynomial.aeval (algebraMap k L β * y 2) (B δ β κ) = 0 := by
  obtain ⟨e1, e2⟩ := hy
  simp only [Algebra.smul_def, map_mul, map_pow] at e1 e2
  have hs' := congrArg (algebraMap k L) hs
  have hκ' := congrArg (algebraMap k L) hκ
  simp only [map_mul, map_pow, map_ofNat] at hs' hκ'
  have hD : algebraMap k L δ ≠ 0 := (map_ne_zero _).mpr hδ
  have hsum : y 0 + algebraMap k L σ * y 1 = algebraMap k L β * y 2 * y 3 := by
    have h3 : algebraMap k L δ *
        (y 0 + algebraMap k L σ * y 1 - algebraMap k L β * y 2 * y 3) = 0 := by
      linear_combination e1 - y 1 ^ 2 * hs' -
        algebraMap k L δ * (y 0 + algebraMap k L σ * y 1) * h1
    linear_combination (mul_eq_zero.mp h3).resolve_left hD
  have hh : algebraMap k L (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap k L) 2, ← map_mul, one_div, inv_mul_cancel₀ h2, map_one]
  have ht : algebraMap k L (1 / (2 * σ)) * (2 * algebraMap k L σ) = 1 := by
    rw [← map_ofNat (algebraMap k L) 2, ← map_mul, ← map_mul, one_div,
      inv_mul_cancel₀ (mul_ne_zero h2 hσ), map_one]
  have hu : algebraMap k L (1 / β) * algebraMap k L β = 1 := by
    rw [← map_mul, one_div, inv_mul_cancel₀ hβ, map_one]
  have hdb : algebraMap k L (δ / β ^ 2) * algebraMap k L β ^ 2 = algebraMap k L δ := by
    rw [← map_pow, ← map_mul, div_mul_cancel₀ δ (pow_ne_zero 2 hβ)]
  refine ⟨?_, ?_⟩
  · funext i
    fin_cases i
    · show algebraMap k L (1 / 2) * (algebraMap k L β * y 2 * y 3 + 1) = y 0
      linear_combination (-algebraMap k L (1 / 2)) * hsum + (-algebraMap k L (1 / 2)) * h1 +
        y 0 * hh
    · show algebraMap k L (1 / (2 * σ)) * (algebraMap k L β * y 2 * y 3 - 1) = y 1
      linear_combination (-algebraMap k L (1 / (2 * σ))) * hsum +
        algebraMap k L (1 / (2 * σ)) * h1 + y 1 * ht
    · show algebraMap k L (1 / β) * (algebraMap k L β * y 2) = y 2
      linear_combination y 2 * hu
    · rfl
  · simp only [A, B, map_add, map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    linear_combination e2 - y 0 * y 1 * hκ' +
      algebraMap k L κ * (y 0 + algebraMap k L σ * y 1 + algebraMap k L β * y 2 * y 3) * hsum -
      algebraMap k L κ * (y 0 - algebraMap k L σ * y 1 + 1) * h1 + y 2 ^ 2 * hdb

theorem ratio_const_of_sq_eq {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {u w : k}
    (hu : u ≠ 0) {x y : L} (hy : y ≠ 0)
    (h : algebraMap k L u * x ^ 2 = algebraMap k L w * y ^ 2) :
    ∃ t : k, x = algebraMap k L t * y := by
  have hU : algebraMap k L u ≠ 0 := (map_ne_zero _).mpr hu
  obtain ⟨t, ht⟩ := sqrt_mem_range_algClosed (x := x / y) (d := w / u) (by
    rw [map_div₀, div_pow, div_eq_div_iff (pow_ne_zero 2 hy) hU]
    linear_combination h)
  exact ⟨t, by rw [ht, div_mul_cancel₀ x hy]⟩

theorem chart_ne_zero_of_nonconstant {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {δ β γ σ : k} (hδ : δ ≠ 0) (hβ : β ≠ 0) (hs : δ * σ ^ 2 = γ ^ 2) {a : Fin 4 → L}
    (hm : HasTranscendentalRatio k a) (ha : SatisfiesOcticQuadrics δ β γ a) : a 0 - algebraMap k L σ * a 1 ≠ 0 := by
  intro h0
  obtain ⟨e1, e2⟩ := ha
  simp only [Algebra.smul_def, map_mul, map_pow] at e1 e2
  have hs' := congrArg (algebraMap k L) hs
  simp only [map_mul, map_pow] at hs'
  have hD : algebraMap k L δ ≠ 0 := (map_ne_zero _).mpr hδ
  have hB : algebraMap k L β ≠ 0 := (map_ne_zero _).mpr hβ
  have ha0 : a 0 = algebraMap k L σ * a 1 := by linear_combination h0
  have h23 : algebraMap k L δ * algebraMap k L β * (a 2 * a 3) = 0 := by
    rw [← e1, ha0]
    linear_combination a 1 ^ 2 * hs'
  have hFactorZero := (mul_eq_zero.mp h23).resolve_left (mul_ne_zero hD hB)
  by_cases h1 : a 1 = 0
  · have ha0_2 : a 0 = 0 := by rw [ha0, h1, mul_zero]
    have hz : a 2 = 0 ∧ a 3 =     0 := by
      rw [ha0_2, h1] at e2
      rcases mul_eq_zero.mp hFactorZero with h2 | h3
      · refine ⟨h2, ?_⟩
        rw [h2] at e2
        have : algebraMap k L     β ^ 2 * a 3 ^ 2 = 0 := by linear_combination e2
        exact pow_eq_zero_iff     (n := 2) (by norm_num) |>.mp
          ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hB))
      · refine ⟨?_, h3⟩
        rw [h3] at e2
        have : algebraMap k L     δ * a 2 ^ 2 = 0 := by linear_combination e2
        exact pow_eq_zero_iff     (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp this).resolve_left hD)
    apply not_nonconstant_of_scalar a 0 0 _ hm
    intro i
    fin_cases i
    · simpa using ha0_2
    · simpa using h1
    · simpa using hz.1
    · simpa using hz.2
  rcases mul_eq_zero.mp hFactorZero with h2 | h3
  · obtain ⟨t, ht⟩ := ratio_const_of_sq_eq (u := β ^ 2) (w := δ * γ * σ) (pow_ne_zero 2 hβ) h1 (x := a 3) (by
      rw [h2, ha0] at e2
      simp only [map_mul, map_pow]
      linear_combination e2)
    apply not_nonconstant_of_scalar a (a 1) ![σ, 1, 0, t] _ hm
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination ha0
    · simp
    · simpa using h2
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      linear_combination ht
  · obtain ⟨t, ht⟩ := ratio_const_of_sq_eq (u := δ) (w := δ * γ * σ) hδ h1 (x := a 2) (by
      rw [h3, ha0] at e2
      simp only [map_mul]
      linear_combination e2)
    apply not_nonconstant_of_scalar a (a 1) ![σ, 1, t, 0] _ hm
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linear_combination ha0
    · simp
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
      linear_combination ht
    · simpa using h3

theorem param_algebraMap {k L : Type} [Field k] [Field L] [Algebra k L] (σ β p q : k) :
    conicParam σ β (algebraMap k L p) (algebraMap k L q) = fun i => algebraMap k L (conicParam σ β p q i) := by
  funext i
  fin_cases i <;> simp [conicParam]


theorem homogeneous_vanish_of_generic {k L : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L]
    {δ β γ σ : k} (hδ2 : δ ^ 2 = -2) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hs : δ * σ ^ 2 = γ ^ 2)
    {a : Fin 4 → L} (hm : HasTranscendentalRatio k a) (ha : SatisfiesOcticQuadrics δ β γ a) {n : ℕ}
    {G : MvPolynomial (Fin 4) k} (hG : G.IsHomogeneous n) (hVanish86 : MvPolynomial.aeval a G = 0)
    {x : Fin 4 → k} (hx : SatisfiesOcticQuadrics δ β γ x) (hx0 : x 0 - σ * x 1 ≠ 0) :
    MvPolynomial.eval x G = 0 := by
  have hδ : δ ≠ 0 := by
    rintro rfl
    norm_num at hδ2
  have hσ : σ ≠ 0 := by
    rintro rfl
    apply hγ
    have : γ ^ 2 = 0 := by linear_combination -hs
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have hFourSigmaNe : (4 : k) * σ ≠ 0 := mul_ne_zero (by norm_num) hσ
  obtain ⟨κ, hKappa⟩ : ∃ κ : k, κ = δ * γ / (4 * σ) := ⟨_, rfl⟩
  have hκ : κ * (4 * σ) = δ * γ := by rw [hKappa, div_mul_cancel₀ _ hFourSigmaNe]
  have hKappaNe : κ ≠ 0 := by
    rw [hKappa]
    exact div_ne_zero (mul_ne_zero hδ hγ) hFourSigmaNe
  obtain ⟨m, e, o, hDecomp⟩ := reduce2 σ δ β κ G
  have hA_ne : ∀ t : k, Polynomial.eval t (A β κ) = 0 → Polynomial.eval t (B δ β κ) ≠ 0 := by
    intro t ht
    simp only [A, B, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at ht ⊢
    exact quadric_aux_ne_zero hδ2 hβ hσ hs hκ t (by linear_combination -ht)
  have hc := chart_ne_zero_of_nonconstant hδ hβ hs hm ha
  have ha' := quadric_smul ha (a 0 - algebraMap k L σ * a 1)⁻¹
  have hComp : ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 0 -
      algebraMap k L σ * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 1 = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination inv_mul_cancel₀ hc
  obtain ⟨hya, hra⟩ := chart2 hδ hβ hσ h2 hs hκ ha' hComp
  have hGZero : MvPolynomial.aeval ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) G = 0 := by
    rw [aeval_smul_homogeneous hG, hVanish86, mul_zero]
  have hRoot := hDecomp L _ _ hra
  rw [hya, hGZero, mul_zero] at hRoot
  have hAevalA : Polynomial.aeval (algebraMap k L β * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 2)
      (e ^ 2 * A β κ + B δ β κ * o ^ 2) = 0 := by
    simp only [map_add, map_mul, map_pow]
    linear_combination
      -(Polynomial.aeval (algebraMap k L β * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 2) e -
        ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 3 *
        Polynomial.aeval (algebraMap k L β * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 2) o) *
        Polynomial.aeval (algebraMap k L β * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 2) (A β κ) *
        hRoot +
      Polynomial.aeval (algebraMap k L β * ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 2) o ^ 2 *
        hra
  by_cases hz : e ^ 2 * A β κ + B δ β κ * o ^ 2 = 0
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (β ^ 2 / κ) (n := 2) (by norm_num)
    have hr' : κ * r ^ 2 = β ^ 2 := by rw [hr, mul_div_cancel₀ _ hKappaNe]
    have hr0 : r ≠ 0 := by
      rintro rfl
      apply hβ
      have : β ^ 2 = 0 := by linear_combination -hr'
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    have hEvalA : Polynomial.eval r (A β κ) = 0 := by
      simp only [A, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      linear_combination -hr'
    have hTwoPos : r + r ≠ 0 := by
      rw [← two_mul]
      exact mul_ne_zero h2 hr0
    obtain ⟨he, ho⟩ := even_odd_eq_zero δ β κ r hr' hTwoPos hKappaNe (hA_ne r hEvalA) e o hz
    have hx' := quadric_smul hx (x 0 - σ * x 1)⁻¹
    have h1x : ((x 0 - σ * x 1)⁻¹ • x) 0 - algebraMap k k σ * ((x 0 - σ * x 1)⁻¹ • x) 1 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, Algebra.algebraMap_self_apply]
      linear_combination inv_mul_cancel₀ hx0
    obtain ⟨hyx, hrx⟩ := chart2 hδ hβ hσ h2 hs hκ hx' h1x
    have hx2 := hDecomp k _ _ hrx
    rw [hyx, he, ho, map_zero, mul_zero, add_zero] at hx2
    have hAx : Polynomial.aeval (algebraMap k k β * ((x 0 - σ * x 1)⁻¹ • x) 2) (A β κ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_add] at hrx
      rw [Polynomial.coe_aeval_eq_eval] at h0 hrx
      exact hA_ne _ h0 hrx
    have hx3 : MvPolynomial.aeval ((x 0 - σ * x 1)⁻¹ • x) G = 0 :=
      (mul_eq_zero.mp hx2).resolve_left (pow_ne_zero _ hAx)
    have hxx : x = (x 0 - σ * x 1) • ((x 0 - σ * x 1)⁻¹ • x) := by
      rw [smul_smul, mul_inv_cancel₀ hx0, one_smul]
    show MvPolynomial.aeval x G = 0
    rw [hxx, aeval_smul_homogeneous hG, hx3, mul_zero]
  · exfalso
    obtain ⟨c0, hc0⟩ := algebraic_mem_range_algClosed ⟨_, hz, hAevalA⟩
    have hAa := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := L) c0 (A β κ)
    have hAevalB := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := L) c0 (B δ β κ)
    rw [hc0] at hAa hAevalB
    rw [hAa, hAevalB] at hra
    have hANeZero8 : (A β κ).eval c0 ≠ 0 := by
      intro h0
      apply hA_ne c0 h0
      rw [h0, map_zero, mul_zero, zero_add] at hra
      exact (map_eq_zero_iff _ (algebraMap k L).injective).mp hra
    obtain ⟨d0, hd0⟩ := sqrt_mem_range_algClosed (x := ((a 0 - algebraMap k L σ * a 1)⁻¹ • a) 3)
      (d := -(B δ β κ).eval c0 / (A β κ).eval c0) (by
        rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero _).mpr hANeZero8)]
        linear_combination hra)
    apply not_nonconstant_of_scalar a (a 0 - algebraMap k L σ * a 1) (conicParam σ β c0 d0) _ hm
    intro i
    have hi := congrFun hya i
    rw [← hc0, ← hd0, param_algebraMap] at hi
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    rw [hi, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

theorem homogeneous_vanish_degenerate {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L] {δ β γ σ : k}
    (hδ : δ ≠ 0) (hβ : β ≠ 0) (hσ : σ ≠ 0) {x : Fin 4 → k} (hx : SatisfiesOcticQuadrics δ β γ x)
    (h0 : x 0 - σ * x 1 = 0) (hPermZero : x 0 - -σ * x 1 = 0) {a : Fin 4 → L} {n : ℕ}
    {G : MvPolynomial (Fin 4) k} (hG : G.IsHomogeneous n) (hVanish86 : MvPolynomial.aeval a G = 0) :
    MvPolynomial.eval x G = 0 := by
  have hx1 : x 1 = 0 := by
    have h3 : (2 * σ) * x 1 = 0 := by linear_combination hPermZero - h0
    exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero two_ne_zero hσ)
  have hx0 : x 0 = 0 := by linear_combination h0 + σ * hx1
  obtain ⟨e1, e2⟩ := hx
  simp only [smul_eq_mul] at e1 e2
  rw [hx0, hx1] at e1 e2
  have h23 : δ * β * (x 2 * x 3) = 0 := by linear_combination -e1
  have hz : x 2 = 0 ∧ x 3 = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h23).resolve_left (mul_ne_zero hδ hβ)) with h2 | h3
    · refine ⟨h2, ?_⟩
      have h4 : β ^ 2 * x 3 ^ 2 = 0 := by rw [h2] at e2; linear_combination e2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
        ((mul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 hβ))
    · refine ⟨?_, h3⟩
      have h4 : δ * x 2 ^ 2 = 0 := by rw [h3] at e2; linear_combination e2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h4).resolve_left hδ)
  have hxz : x = fun _ => 0 := by
    funext i
    fin_cases i
    exacts [hx0, hx1, hz.1, hz.2]
  have hGAt := aeval_smul_homogeneous hG (0 : L) a
  rw [hVanish86, mul_zero] at hGAt
  have hZeroSMul : (0 : L) • a = algebraMap k L ∘ (fun _ : Fin 4 => (0 : k)) := by
    funext i
    simp
  rw [hZeroSMul, MvPolynomial.aeval_algebraMap_apply] at hGAt
  rw [hxz]
  have hEvalZero := (map_eq_zero_iff _ (algebraMap k L).injective).mp hGAt
  exact hEvalZero

theorem cone_mem_quadric {k L : Type} [Field k] [Field L] [Algebra k L] {δ β γ : k} {a : Fin 4 → L}
    (ha : SatisfiesOcticQuadrics δ β γ a) {x : Fin 4 → k} (hx : x ∈ homogeneousVanishingLocus k a) : SatisfiesOcticQuadrics δ β γ x := by
  obtain ⟨e1, e2⟩ := ha
  simp only [Algebra.smul_def, map_mul, map_pow] at e1 e2
  simp only [homogeneousVanishingLocus, Set.mem_ofPred_eq] at hx
  have hEqFirst : (MvPolynomial.C δ * MvPolynomial.X 0 ^ 2 - MvPolynomial.C (γ ^ 2) *
      MvPolynomial.X 1 ^ 2 - MvPolynomial.C (δ * β) * (MvPolynomial.X 2 * MvPolynomial.X 3) :
      MvPolynomial (Fin 4) k).IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _).sub
      (MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _)).sub
      (((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).C_mul _)
  have hEqSecond : (MvPolynomial.C δ * MvPolynomial.X 2 ^ 2 + MvPolynomial.C (β ^ 2) *
      MvPolynomial.X 3 ^ 2 - MvPolynomial.C (δ * γ) * (MvPolynomial.X 0 * MvPolynomial.X 1) :
      MvPolynomial (Fin 4) k).IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _).add
      (MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _)).sub
      (((MvPolynomial.isHomogeneous_X _ _).mul (MvPolynomial.isHomogeneous_X _ _)).C_mul _)
  have f1 := hx 2 _ hEqFirst (by
    simp only [map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    linear_combination e1)
  have f2 := hx 2 _ hEqSecond (by
    simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    linear_combination e2)
  simp only [map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X] at f1 f2
  exact ⟨by simp only [smul_eq_mul]; linear_combination f1,
    by simp only [smul_eq_mul]; linear_combination f2⟩

end quadric_cone_closed

theorem quadric_cone_closed : QuadricConeEquality := by
  intro k L _ _ _ _ _ δ β γ a hδ2 hBeta18 hGamma14 hm ha
  have hβ : β ≠ 0 := by
    rintro rfl
    norm_num at hBeta18
  have hγ : γ ≠ 0 := by
    rintro rfl
    norm_num at hGamma14
  have hδ : δ ≠ 0 := by
    rintro rfl
    norm_num at hδ2
  ext x
  constructor
  · intro hx
    exact quadric_cone_closed.cone_mem_quadric ha hx
  · intro hx
    simp only [homogeneousVanishingLocus, Set.mem_ofPred_eq]
    intro n G hG hVanish86
    obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ 2 / δ) (n := 2) (by norm_num)
    have hs : δ * σ ^ 2 = γ ^ 2 := by rw [hσ, mul_div_cancel₀ _ hδ]
    have hs' : δ * (-σ) ^ 2 = γ ^ 2 := by rw [neg_sq]; exact hs
    have hSigmaNe : σ ≠ 0 := by
      rintro rfl
      apply hγ
      have : γ ^ 2 = 0 := by linear_combination -hs
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    by_cases h0 : x 0 - σ * x 1 = 0
    · by_cases hPermZero : x 0 - -σ * x 1 = 0
      · exact quadric_cone_closed.homogeneous_vanish_degenerate hδ hβ hSigmaNe hx h0 hPermZero hG hVanish86
      · exact quadric_cone_closed.homogeneous_vanish_of_generic hδ2 hβ hγ hs' hm ha hG hVanish86 hx hPermZero
    · exact quadric_cone_closed.homogeneous_vanish_of_generic hδ2 hβ hγ hs hm ha hG hVanish86 hx h0

end ArithmeticCore.PlaneOctic2
