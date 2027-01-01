import Ising.PaperII.Moments.Tori.Definitions

/-!
# Stage ExAH: reciprocal polynomials, the basis `t^j (1 + t)^{N - 2j}` and the pairing of zeros

Generic polynomial algebra behind the fold product (ons:fold-product), tex 3910-3916 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`.

* `exAH_recW_spec`: "any reciprocal polynomial of degree at most `N` has an expansion in the
  basis `t^j (1 + t)^{N - 2j}`, `0 ≤ j ≤ N/2`, obtained successively from its lowest-degree
  terms", over any commutative ring; `exAH_recSum_injective`: the expansion is unique;
  `exAH_recW_map`: it commutes with ring homomorphisms.
* `exAH_recSum_prod`: `(1 + t)^{2k} Π_j (1 - 4 λ_j s)` at `s = t/(1 + t)²` is
  `Π_j ((1 + t)² - 4 λ_j t)`.
* `exAH_pair_factor`: "pairing inverse zeros (the root `-1`, if present, has even
  multiplicity)": a monic real polynomial all of whose complex zeros lie on the unit circle and
  which does not vanish at `1` is `(1 + t)^{d mod 2} Π_j ((1 + t)² - 4 λ_j t)` with
  `λ_j ∈ [0, 1]`, and the folded values `(1 + Re ζ)/2` of its zeros are the `λ_j`, each twice
  (each conjugate pair contributes one folded value), and `0` once if the degree is odd.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- Splitting off the constant term: the reciprocal sum of degree `N + 2` of `a + s W` is
`a (1 + t)^{N + 2} + t Σ_j w_j t^j (1 + t)^{N - 2j}`. -/
theorem exAH_fd_recSum_C_add_X_mul {R : Type*} [CommRing R] (N : ℕ) (a : R) (W : R[X]) :
    exAH_recSum (N + 2) (C a + X * W) = C a * (1 + X) ^ (N + 2) + X * exAH_recSum N W := by
  have h2 : (N + 2) / 2 + 1 = (N / 2 + 1) + 1 := by omega
  rw [exAH_recSum, exAH_recSum, h2, Finset.sum_range_succ', Finset.mul_sum,
    add_comm (C a * (1 + X) ^ (N + 2))]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h3 : N + 2 - 2 * (j + 1) = N - 2 * j := by omega
    rw [h3, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, pow_succ]
    ring
  · simp

/-- The reciprocal sum of `s W` in degree `N + 2` is `t` times the reciprocal sum of `W` in
degree `N`. -/
theorem exAH_fd_recSum_X_mul {R : Type*} [CommRing R] (N : ℕ) (W : R[X]) :
    exAH_recSum (N + 2) (X * W) = X * exAH_recSum N W := by
  have h := exAH_fd_recSum_C_add_X_mul N 0 W
  simpa using h

/-- The reciprocal sum is additive: it sends a difference to the difference. -/
theorem exAH_fd_recSum_sub {R : Type*} [CommRing R] (N : ℕ) (W V : R[X]) :
    exAH_recSum N (W - V) = exAH_recSum N W - exAH_recSum N V := by
  simp only [exAH_recSum, coeff_sub, C_sub, sub_mul, Finset.sum_sub_distrib]

/-- The reciprocal sum commutes with multiplication by a constant. -/
theorem exAH_fd_recSum_C_mul {R : Type*} [CommRing R] (N : ℕ) (a : R) (W : R[X]) :
    exAH_recSum N (C a * W) = C a * exAH_recSum N W := by
  simp only [exAH_recSum, coeff_C_mul, C_mul, Finset.mul_sum, mul_assoc]

/-- Raising the degree by two: for `deg W ≤ N/2` the reciprocal sum of `W` in degree `N + 2` is
`(1 + t)²` times the reciprocal sum in degree `N`. -/
theorem exAH_fd_recSum_add_two {R : Type*} [CommRing R] (N : ℕ) (W : R[X])
    (hW : W.natDegree ≤ N / 2) :
    exAH_recSum (N + 2) W = (1 + X) ^ 2 * exAH_recSum N W := by
  have h2 : (N + 2) / 2 + 1 = (N / 2 + 1) + 1 := by omega
  rw [exAH_recSum, exAH_recSum, h2, Finset.sum_range_succ,
    coeff_eq_zero_of_natDegree_lt (by omega), Finset.mul_sum, C_0, zero_mul, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj2 : j < N / 2 + 1 := Finset.mem_range.1 hj
  have h3 : N + 2 - 2 * j = (N - 2 * j) + 2 := by omega
  rw [h3, pow_add]
  ring

/-- The reciprocal sum of degree `N` vanishes only on the zero polynomial among the polynomials
of degree at most `N/2`. -/
theorem exAH_fd_recSum_eq_zero {R : Type*} [CommRing R] (N : ℕ) (D : R[X])
    (hD : D.natDegree ≤ N / 2) (h : exAH_recSum N D = 0) : D = 0 := by
  induction N using Nat.twoStepInduction generalizing D with
  | zero =>
    have hD0 : D = C (D.coeff 0) := eq_C_of_natDegree_le_zero (by simpa using hD)
    have h0 : (exAH_recSum 0 D).coeff 0 = D.coeff 0 := by simp [exAH_recSum]
    rw [h, coeff_zero] at h0
    rw [hD0, ← h0, C_0]
  | one =>
    have hD0 : D = C (D.coeff 0) := eq_C_of_natDegree_le_zero (by simpa using hD)
    have h0 : (exAH_recSum 1 D).coeff 0 = D.coeff 0 := by simp [exAH_recSum]
    rw [h, coeff_zero] at h0
    rw [hD0, ← h0, C_0]
  | more N ih _ =>
    have hsplit : D = C (D.coeff 0) + X * divX D := by
      rw [add_comm]
      exact (X_mul_divX_add D).symm
    have h1 := exAH_fd_recSum_C_add_X_mul N (D.coeff 0) (divX D)
    rw [← hsplit, h] at h1
    have h0 : D.coeff 0 = 0 := by
      have h3 := congrArg (fun q : R[X] ↦ q.coeff 0) h1
      simpa [coeff_one_add_X_pow] using h3.symm
    rw [h0, C_0, zero_mul, zero_add] at h1
    have h4 : exAH_recSum N (divX D) = 0 := by
      ext n
      rw [← coeff_X_mul, ← h1, coeff_zero, coeff_zero]
    have h5 : divX D = 0 := by
      refine ih (divX D) ?_ h4
      rw [natDegree_divX_eq_natDegree_tsub_one]
      omega
    rw [hsplit, h0, h5, C_0, mul_zero, add_zero]

/-- **Reciprocal basis.** A polynomial `P` of degree at most `N` that is reciprocal at degree
`N` is `Σ_{j ≤ N/2} w_j t^j (1 + t)^{N - 2j}` with `w = exAH_recW N P`; the polynomial `w` has
degree at most `N/2` and constant term `P(0)`. -/
theorem exAH_recW_spec {R : Type*} [CommRing R] (N : ℕ) (P : R[X]) (hdeg : P.natDegree ≤ N)
    (hrefl : P.reflect N = P) :
    (exAH_recW N P).natDegree ≤ N / 2 ∧ (exAH_recW N P).coeff 0 = P.coeff 0 ∧
      exAH_recSum N (exAH_recW N P) = P := by
  induction N using Nat.twoStepInduction generalizing P with
  | zero =>
    have hP : P = C (P.coeff 0) := eq_C_of_natDegree_le_zero hdeg
    refine ⟨by simp [exAH_recW], by simp [exAH_recW], ?_⟩
    rw [exAH_recW]
    conv_rhs => rw [hP]
    simp [exAH_recSum]
  | one =>
    have h10 : P.coeff 1 = P.coeff 0 := by
      have h3 := congrArg (fun q : R[X] ↦ q.coeff 0) hrefl
      simpa [coeff_reflect, revAt_le] using h3
    refine ⟨by simp [exAH_recW], by simp [exAH_recW], ?_⟩
    rw [exAH_recW]
    ext n
    rcases n with _ | _ | n
    · simp [exAH_recSum, mul_add]
    · simp [exAH_recSum, mul_add, h10]
    · have hP2 : P.coeff (n + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hP2]
      simp [exAH_recSum, mul_add]
  | more N ih _ =>
    have hsym : ∀ k, k ≤ N + 2 → P.coeff (N + 2 - k) = P.coeff k := by
      intro k hk
      have h3 := congrArg (fun q : R[X] ↦ q.coeff k) hrefl
      simpa [coeff_reflect, revAt_le hk] using h3
    rw [exAH_recW]
    generalize hD : P - C (P.coeff 0) * (1 + X) ^ (N + 2) = D
    have hDc : ∀ k, D.coeff k = P.coeff k - P.coeff 0 * ((N + 2).choose k : R) := by
      intro k
      rw [← hD, coeff_sub, coeff_C_mul, coeff_one_add_X_pow]
    have hD0 : D.coeff 0 = 0 := by simp [hDc]
    have hXD : X * divX D = D := by
      have h3 := X_mul_divX_add D
      rwa [hD0, C_0, add_zero] at h3
    have hdeg1 : (divX D).natDegree ≤ N := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_divX, hDc]
      rcases Nat.lt_or_ge (N + 2) (k + 1) with h | h
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), Nat.choose_eq_zero_of_lt h]
        simp
      · have hk2 : k + 1 = N + 2 := by omega
        have h3 := hsym 0 (by omega)
        rw [Nat.sub_zero] at h3
        rw [hk2, Nat.choose_self, h3]
        simp
    have hrefl1 : (divX D).reflect N = divX D := by
      ext k
      rw [coeff_reflect]
      rcases Nat.lt_or_ge N k with h | h
      · rw [revAt_eq_self_of_lt h]
      · have e : N - k + 1 = N + 2 - (k + 1) := by omega
        rw [revAt_le h, coeff_divX, coeff_divX, hDc, hDc, e, hsym (k + 1) (by omega),
          Nat.choose_symm (by omega)]
    obtain ⟨ih1, ih2, ih3⟩ := ih (divX D) hdeg1 hrefl1
    refine ⟨?_, ?_, ?_⟩
    · have h2 : (N + 2) / 2 = N / 2 + 1 := by omega
      rw [h2]
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine natDegree_mul_le.trans ?_
      have h3 : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
      omega
    · simp
    · rw [exAH_fd_recSum_C_add_X_mul, ih3, hXD, ← hD]
      ring

/-- The expansion in the reciprocal basis is unique. -/
theorem exAH_recSum_injective {R : Type*} [CommRing R] (N : ℕ) (W W' : R[X])
    (hW : W.natDegree ≤ N / 2) (hW' : W'.natDegree ≤ N / 2)
    (h : exAH_recSum N W = exAH_recSum N W') : W = W' := by
  refine sub_eq_zero.1 (exAH_fd_recSum_eq_zero N (W - W') ?_ ?_)
  · exact (natDegree_sub_le _ _).trans (max_le hW hW')
  · rw [exAH_fd_recSum_sub, h, sub_self]

/-- The reciprocal-basis coefficients commute with ring homomorphisms. -/
theorem exAH_recW_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ)
    (P : R[X]) : exAH_recW N (P.map f) = (exAH_recW N P).map f := by
  induction N using Nat.twoStepInduction generalizing P with
  | zero => simp [exAH_recW]
  | one => simp [exAH_recW]
  | more N ih _ =>
    have hdivX : ∀ Q : R[X], divX (Q.map f) = (divX Q).map f := by
      intro Q
      ext k
      simp [coeff_divX]
    rw [exAH_recW, exAH_recW, Polynomial.map_add, Polynomial.map_mul, map_X, map_C, ← ih,
      ← hdivX, coeff_map]
    simp

/-- A product of `k` factors `1 - 4 λ_j s` has degree at most `k`. -/
theorem exAH_fd_natDegree_prod_le {R : Type*} [CommRing R] (Λ : Multiset R) :
    (Λ.map fun l ↦ (1 - C (4 * l) * X : R[X])).prod.natDegree ≤ Multiset.card Λ := by
  induction Λ using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine natDegree_mul_le.trans ?_
    have h1 : (1 - C (4 * a) * X : R[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    omega

/-- A product `Π_j (1 - 4 λ_j s)` of `k` factors, expanded in the reciprocal basis of degree
`2k`, is `Π_j ((1 + t)² - 4 λ_j t)`. -/
theorem exAH_recSum_prod {R : Type*} [CommRing R] (Λ : Multiset R) :
    exAH_recSum (2 * Multiset.card Λ) (Λ.map fun l ↦ (1 - C (4 * l) * X : R[X])).prod =
      (Λ.map fun l ↦ ((1 + X) ^ 2 - C (4 * l) * X : R[X])).prod := by
  induction Λ using Multiset.induction_on with
  | empty => simp [exAH_recSum]
  | cons a s ih =>
    have hdeg := exAH_fd_natDegree_prod_le s
    have hdeg2 : (s.map fun l ↦ (1 - C (4 * l) * X : R[X])).prod.natDegree ≤
        2 * Multiset.card s / 2 := by omega
    have h2 : 2 * (Multiset.card s + 1) = 2 * Multiset.card s + 2 := by ring
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons, h2, ← ih]
    generalize (s.map fun l ↦ (1 - C (4 * l) * X : R[X])).prod = W at hdeg2 ⊢
    have h3 : (1 - C (4 * a) * X) * W = W - C (4 * a) * (X * W) := by ring
    rw [h3, exAH_fd_recSum_sub, exAH_fd_recSum_C_mul, exAH_fd_recSum_X_mul,
      exAH_fd_recSum_add_two _ _ hdeg2]
    ring

/-- The quadratic `(1 + t)² - 4 λ t` in the normal form `t² + (2 - 4 λ) t + 1`. -/
theorem exAH_fd_quad_eq (l : ℝ) :
    ((1 + X) ^ 2 - C (4 * l) * X : ℝ[X]) = C 1 * X ^ 2 + C (2 - 4 * l) * X + C 1 := by
  rw [C_sub, C_1, C_ofNat]
  ring

/-- The quadratic `(1 + t)² - 4 λ t` is monic. -/
theorem exAH_fd_quad_monic (l : ℝ) : ((1 + X) ^ 2 - C (4 * l) * X : ℝ[X]).Monic := by
  rw [exAH_fd_quad_eq, Monic, leadingCoeff_quadratic one_ne_zero]

/-- The quadratic `(1 + t)² - 4 λ t` has degree two. -/
theorem exAH_fd_quad_natDegree (l : ℝ) :
    ((1 + X) ^ 2 - C (4 * l) * X : ℝ[X]).natDegree = 2 := by
  rw [exAH_fd_quad_eq, natDegree_quadratic one_ne_zero]

/-- For `λ ∈ [0, 1]` both complex zeros of `(1 + t)² - 4 λ t` have the folded value
`(1 + Re ζ)/2 = λ`. -/
theorem exAH_fd_quad_aroots (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    (((1 + X) ^ 2 - C (4 * l) * X : ℝ[X]).aroots ℂ).map exAH_fold = {l} + {l} := by
  have h2 : ({l} + {l} : Multiset ℝ) = Multiset.replicate 2 l := by
    rw [← Multiset.replicate_one, ← Multiset.replicate_add]
  rw [h2, Multiset.eq_replicate, Multiset.card_map, IsAlgClosed.card_aroots_eq_natDegree,
    exAH_fd_quad_natDegree]
  refine ⟨rfl, fun b hb ↦ ?_⟩
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hb
  have hz0 : (1 + z) ^ 2 - 4 * (l : ℂ) * z = 0 := by
    have h3 := (mem_aroots.1 hz).2
    simpa using h3
  have hre := congrArg Complex.re hz0
  have him := congrArg Complex.im hz0
  simp [pow_two] at hre him
  have hx : z.re = 2 * l - 1 := by
    have him2 : z.im * (z.re - (2 * l - 1)) = 0 := by linarith
    rcases mul_eq_zero.1 him2 with hy | hx
    · rw [hy] at hre
      have h4 : (z.re - (2 * l - 1)) ^ 2 ≤ 0 := by
        nlinarith [mul_nonneg hl0 (sub_nonneg.2 hl1)]
      have h5 : z.re - (2 * l - 1) = 0 := by
        have h6 := le_antisymm h4 (sq_nonneg _)
        exact pow_eq_zero_iff (two_ne_zero) |>.1 h6
      linarith
    · linarith
  rw [exAH_fold, hx]
  ring

/-- Splitting off a monic factor `Q` from a monic real polynomial `Q P₁` with all zeros on the
unit circle and no zero at `1`: the cofactor `P₁` inherits the hypotheses, the degrees add and
the complex zeros of the product are those of `Q` together with those of `P₁`. -/
theorem exAH_fd_factor_step (Q P₁ : ℝ[X]) (hQ : Q.Monic) (hmonic : (Q * P₁).Monic)
    (hcirc : ∀ z : ℂ, aeval z (Q * P₁) = 0 → ‖z‖ = 1) (h1 : (Q * P₁).eval 1 ≠ 0) :
    P₁.Monic ∧ (Q * P₁).natDegree = Q.natDegree + P₁.natDegree ∧
      (∀ z : ℂ, aeval z P₁ = 0 → ‖z‖ = 1) ∧ P₁.eval 1 ≠ 0 ∧
      (Q * P₁).aroots ℂ = Q.aroots ℂ + P₁.aroots ℂ := by
  have hP₁ : P₁.Monic := hQ.of_mul_monic_left hmonic
  refine ⟨hP₁, hQ.natDegree_mul hP₁, fun z hz ↦ hcirc z (by rw [map_mul, hz, mul_zero]), ?_,
    aroots_mul hmonic.ne_zero⟩
  intro h
  apply h1
  rw [eval_mul, h, mul_zero]

/-- **Pairing of the zeros**, in the form used for the induction on the degree `d`: a monic
real polynomial of degree `d` with all complex zeros on the unit circle and no zero at `1` is
`(1 + t)^{d mod 2} Π_j ((1 + t)² - 4 λ_j t)` with `λ_j ∈ [0, 1]`, and its folded zeros are the
`λ_j`, each twice, and `0` once if `d` is odd. -/
theorem exAH_fd_pair_factor_aux (d : ℕ) : ∀ P : ℝ[X], P.natDegree = d → P.Monic →
    (∀ z : ℂ, aeval z P = 0 → ‖z‖ = 1) → P.eval 1 ≠ 0 →
    ∃ Λ : Multiset ℝ, 2 * Multiset.card Λ + d % 2 = d ∧
      (∀ l ∈ Λ, 0 ≤ l ∧ l ≤ 1) ∧
      P = (1 + X) ^ (d % 2) *
        (Λ.map fun l ↦ ((1 + X) ^ 2 - C (4 * l) * X : ℝ[X])).prod ∧
      (P.aroots ℂ).map exAH_fold = Multiset.replicate (d % 2) 0 + (Λ + Λ) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro P hd hmonic hcirc h1
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · subst hd0
      have hP : P = 1 := eq_one_of_monic_natDegree_zero hmonic hd
      subst hP
      exact ⟨0, by simp, by simp, by simp, by simp⟩
    · have hdegpos : 0 < (P.map (algebraMap ℝ ℂ)).degree := by
        rw [degree_map]
        exact natDegree_pos_iff_degree_pos.1 (hd ▸ hdpos)
      obtain ⟨ζ, hζ⟩ := Complex.exists_root hdegpos
      have hζ0 : aeval ζ P = 0 := by rwa [IsRoot.def, eval_map_algebraMap] at hζ
      have hζn := hcirc ζ hζ0
      have hnsq : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, hζn, one_pow]
      by_cases him : ζ.im = 0
      · -- a real zero: it is `-1`
        have hζre : ζ = (ζ.re : ℂ) := Complex.ext (by simp) (by simp [him])
        have hev : P.eval ζ.re = 0 := by
          have h3 : ((P.eval ζ.re : ℝ) : ℂ) = 0 := by
            have h4 := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) ζ.re P
            rw [Complex.coe_algebraMap, ← hζre, hζ0] at h4
            exact h4.symm
          exact_mod_cast h3
        rw [him, mul_zero, add_zero] at hnsq
        have hm1 : ζ.re = -1 := by
          rcases mul_self_eq_one_iff.1 hnsq with h | h
          · rw [h] at hev
            exact absurd hev h1
          · exact h
        rw [hm1] at hev
        obtain ⟨P₁, rfl⟩ := dvd_iff_isRoot.2 hev
        obtain ⟨hm, hdeg, hc, he, har⟩ :=
          exAH_fd_factor_step _ P₁ (monic_X_sub_C (-1)) hmonic hcirc h1
        rw [natDegree_X_sub_C] at hdeg
        obtain ⟨Λ₁, hcard, hΛ, hP₁, hroots⟩ :=
          ih (d - 1) (by omega) P₁ (by omega) hm hc he
        have hX : (X - C (-1) : ℝ[X]) = 1 + X := by
          rw [C_neg, C_1]
          ring
        have hf : exAH_fold ((algebraMap ℝ ℂ) (-1)) = 0 := by simp [exAH_fold]
        rw [har, Multiset.map_add, hroots, aroots_X_sub_C, Multiset.map_singleton, hf, hX]
        rcases Nat.mod_two_eq_zero_or_one d with hpar | hpar
        · -- even degree: a second factor `1 + t` is present
          have hpar1 : (d - 1) % 2 = 1 := by omega
          rw [hpar1] at hcard hP₁ ⊢
          rw [hpar]
          refine ⟨0 ::ₘ Λ₁, ?_, ?_, ?_, ?_⟩
          · rw [Multiset.card_cons]
            omega
          · intro l hl
            rcases Multiset.mem_cons.1 hl with rfl | hl
            · exact ⟨le_rfl, zero_le_one⟩
            · exact hΛ l hl
          · rw [Multiset.map_cons, Multiset.prod_cons]
            conv_lhs => rw [hP₁]
            rw [mul_zero, C_0]
            ring
          · rw [Multiset.replicate_one, Multiset.replicate_zero, ← Multiset.singleton_add]
            abel
        · -- odd degree
          have hpar1 : (d - 1) % 2 = 0 := by omega
          rw [hpar1] at hcard hP₁ ⊢
          rw [hpar]
          refine ⟨Λ₁, by omega, hΛ, ?_, ?_⟩
          · conv_lhs => rw [hP₁]
            ring
          · rw [Multiset.replicate_one, Multiset.replicate_zero]
            abel
      · -- a pair of conjugate zeros
        have hdvd := quadratic_dvd_of_aeval_eq_zero_im_ne_zero P hζ0 him
        have hre := abs_le.1 ((Complex.abs_re_le_norm ζ).trans hζn.le)
        have hquad : (X ^ 2 - C (2 * ζ.re) * X + C (‖ζ‖ ^ 2) : ℝ[X]) =
            (1 + X) ^ 2 - C (4 * ((1 + ζ.re) / 2)) * X := by
          have h4 : 4 * ((1 + ζ.re) / 2) = 2 + 2 * ζ.re := by ring
          rw [hζn, one_pow, C_1, h4, C_add, C_ofNat]
          ring
        rw [hquad] at hdvd
        obtain ⟨P₁, rfl⟩ := hdvd
        obtain ⟨hm, hdeg, hc, he, har⟩ :=
          exAH_fd_factor_step _ P₁ (exAH_fd_quad_monic _) hmonic hcirc h1
        rw [exAH_fd_quad_natDegree] at hdeg
        obtain ⟨Λ₁, hcard, hΛ, hP₁, hroots⟩ :=
          ih (d - 2) (by omega) P₁ (by omega) hm hc he
        have hpar : (d - 2) % 2 = d % 2 := by omega
        rw [hpar] at hcard hP₁ hroots
        have hl0 : 0 ≤ (1 + ζ.re) / 2 := by linarith [hre.1]
        have hl1 : (1 + ζ.re) / 2 ≤ 1 := by linarith [hre.2]
        refine ⟨((1 + ζ.re) / 2) ::ₘ Λ₁, ?_, ?_, ?_, ?_⟩
        · rw [Multiset.card_cons]
          omega
        · intro l hl
          rcases Multiset.mem_cons.1 hl with rfl | hl
          · exact ⟨hl0, hl1⟩
          · exact hΛ l hl
        · rw [Multiset.map_cons, Multiset.prod_cons]
          conv_lhs => rw [hP₁]
          ring
        · rw [har, Multiset.map_add, hroots, exAH_fd_quad_aroots _ hl0 hl1,
            ← Multiset.singleton_add]
          abel

/-- **Pairing of the zeros.** Let `P` be a monic real polynomial all of whose complex zeros lie
on the unit circle, with `P(1) ≠ 0`. Then there are `λ_j ∈ [0, 1]`, `⌊deg P / 2⌋` of them, with
`P = (1 + t)^{deg P mod 2} Π_j ((1 + t)² - 4 λ_j t)`, and the multiset of the folded zeros
`(1 + Re ζ)/2` consists of each `λ_j` twice, and of `0` once when the degree is odd. -/
theorem exAH_pair_factor (P : ℝ[X]) (hmonic : P.Monic)
    (hcirc : ∀ z : ℂ, aeval z P = 0 → ‖z‖ = 1) (h1 : P.eval 1 ≠ 0) :
    ∃ Λ : Multiset ℝ, 2 * Multiset.card Λ + P.natDegree % 2 = P.natDegree ∧
      (∀ l ∈ Λ, 0 ≤ l ∧ l ≤ 1) ∧
      P = (1 + X) ^ (P.natDegree % 2) *
        (Λ.map fun l ↦ ((1 + X) ^ 2 - C (4 * l) * X : ℝ[X])).prod ∧
      (P.aroots ℂ).map exAH_fold = Multiset.replicate (P.natDegree % 2) 0 + (Λ + Λ) :=
  exAH_fd_pair_factor_aux P.natDegree P rfl hmonic hcirc h1

end

end Ising3D
