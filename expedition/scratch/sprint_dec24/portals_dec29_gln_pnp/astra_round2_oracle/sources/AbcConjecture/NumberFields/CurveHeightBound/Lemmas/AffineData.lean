import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.NormMap
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.DehomogenisationIrreducible
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ResultantHomogeneous

noncomputable section
namespace AbcNumberFields.D
open Polynomial

variable {K : Type} [Field K]

theorem coeff_dt (u : K[X][X]) (i : ℕ) : (dt u).coeff i = derivative (u.coeff i) := by
  simp only [dt, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem dt_add (u v : K[X][X]) : dt (u + v) = dt u + dt v := by
  ext1 i; simp [coeff_dt]

theorem innerDerivative_C (c : K[X]) : dt (C c) = C (derivative c) := by
  ext1 i; rw [coeff_dt, coeff_C, coeff_C]; split_ifs <;> simp

theorem innerDerivative_mul_X (u : K[X][X]) : dt (u * X) = dt u * X := by
  ext1 i; rcases i with _ | i <;> simp [coeff_dt]

theorem innerDerivative_mul_C (u : K[X][X]) (c : K[X]) : dt (u * C c) = dt u * C c + u * C (derivative c) := by
  ext1 i; simp [coeff_dt, coeff_mul_C, derivative_mul]

theorem derivative_dehomogeniseForm (F : BinaryFormRing K) : derivative (dehomogeniseForm F) = dehomogeniseForm (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [dehomogeniseForm]
  | add P Q hP hQ => simp only [dehomogeniseForm, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogeniseForm, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem derivative_dehomogeniseTernary (P : MvPolynomial (Fin 3) K) : derivative (dehomogeniseTernary P) = dehomogeniseTernary (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [dehomogeniseTernary]
  | add P Q hP hQ => simp only [dehomogeniseTernary, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogeniseTernary, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem innerDerivative_dehomogeniseTernary (P : MvPolynomial (Fin 3) K) : dt (dehomogeniseTernary P) = dehomogeniseTernary (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [dehomogeniseTernary, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, innerDerivative_C]
  | add P Q hP hQ => simp only [dehomogeniseTernary, map_add, dt_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [dehomogeniseTernary, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, innerDerivative_mul_X, hP]; ring
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, innerDerivative_mul_C, hP]; ring

theorem coeff_dv (i : Fin 2) (G : (BinaryFormRing K)[X]) (n : ℕ) : (dv i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [dv, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem derivative_dehomogenise (G : (BinaryFormRing K)[X]) : derivative (dehomogenise₂ G) = dehomogenise₂ (derivative G) := by
  simp only [dehomogenise₂, derivative_map]

theorem dehomogenise_coeffDerivative_one (G : (BinaryFormRing K)[X]) : dehomogenise₂ (dv 1 G) = dt (dehomogenise₂ G) := by
  ext1 n; rw [coeff_dehomogenise, coeff_dt, coeff_dehomogenise, coeff_dv, derivative_dehomogeniseForm]

theorem coeff_X_mul_derivative {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem euler_form {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) :
    C (MvPolynomial.X 0) * dv 0 G + C (MvPolynomial.X 1) * dv 1 G + C (a : BinaryFormRing K) * (X * derivative G) =
      C ((a * N : ℕ) : BinaryFormRing K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, coeff_dv, coeff_X_mul_derivative]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h2 : a * (N - n) + a * n = a * N := by rw [← mul_add, Nat.sub_add_cancel hn]
    have h3 : ((a * (N - n) : ℕ) : BinaryFormRing K) + (a : BinaryFormRing K) * n = ((a * N : ℕ) : BinaryFormRing K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, h2]
    linear_combination e + G.coeff n * h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

theorem euler_identity_dehomogenise {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) :
    dehomogenise₂ (dv 0 G) + C X * dt (dehomogenise₂ G) + C (a : K[X]) * (X * derivative (dehomogenise₂ G)) =
      C ((a * N : ℕ) : K[X]) * dehomogenise₂ G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom) (euler_form hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← derivative_map] at e
  rw [← dehomogenise_coeffDerivative_one]
  simpa [dehomogenise₂] using e

private theorem map_toRel3 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (toRel3 G) = toRel3 (G.map (MvPolynomial.map f)) := by
  simp only [toRel3, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

theorem dehomogeniseTernary_toRel3 (G : (BinaryFormRing K)[X]) : dehomogeniseTernary (toRel3 G) = dehomogenise₂ G := by
  rw [dehomogeniseTernary, toRel3, dehomogenise₂, Polynomial.map]
  rw [show (MvPolynomial.aeval ![(1 : K[X][X]), X, C X]) (eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom
      (MvPolynomial.X 1) G) = eval₂ ((MvPolynomial.aeval ![(1 : K[X][X]), X, C X]).toRingHom.comp
      (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom) (MvPolynomial.aeval ![(1 : K[X][X]), X, C X] (MvPolynomial.X 1)) G
    from Polynomial.hom_eval₂ _ _ _ _]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

theorem wt_zero (a : ℕ) (n : ℤ) : HasWeightedDegreeLE a n (0 : K[X][X]) := fun i h => (h (coeff_zero i)).elim

theorem wt_one (a : ℕ) : HasWeightedDegreeLE a 0 (1 : K[X][X]) := by
  intro i hi
  rw [coeff_one] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact (hi rfl).elim

theorem wt_iff {a : ℕ} {n : ℤ} {u : K[X][X]} :
    HasWeightedDegreeLE a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  constructor
  · intro h i j hij
    have hi : u.coeff i ≠ 0 := fun e => hij (by rw [e, coeff_zero])
    have h1 := h i hi
    have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
    linarith
  · intro h i hi
    exact h i _ (leadingCoeff_ne_zero.mpr hi)

theorem wt_C_mul {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : HasWeightedDegreeLE a n u) (c : K[X]) : HasWeightedDegreeLE a (n + c.natDegree) (C c * u) := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have h1 := hu i (right_ne_zero_of_mul hi)
  have h2 : ((c * u.coeff i).natDegree : ℤ) ≤ c.natDegree + (u.coeff i).natDegree := by
    exact_mod_cast natDegree_mul_le
  linarith

theorem wt_sum (h0 : WeightLaws) {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, HasWeightedDegreeLE a n (f i)) : HasWeightedDegreeLE a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (HasWeightedDegreeLE a n) (fun u v hu hv => ((h0 K a).2.1 n u v hu hv).1) (wt_zero a n) hf

theorem wt_pow (h0 : WeightLaws) {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : HasWeightedDegreeLE a n u) (k : ℕ) : HasWeightedDegreeLE a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using wt_one (K := K) a
  | succ k ih =>
    rw [pow_succ]
    have := (h0 K a).1 _ _ _ _ ih hu
    convert this using 1; push_cast; ring

theorem weight_dehomogenise {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) : HasWeightedDegreeLE a (a * N) (dehomogenise₂ G) := by
  intro i hi
  rw [coeff_dehomogenise] at hi ⊢
  by_cases hiN : i ≤ N
  · have h1 := natDegree_dehomogeniseForm_le (hG.hom i hiN)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel hiN]
    have h3 : ((dehomogeniseForm (G.coeff i)).natDegree : ℤ) + a * i ≤ ((a * (N - i) + a * i : ℕ) : ℤ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right h1 _
    rw [h2] at h3; exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi; exact (hi (by simp [dehomogeniseForm])).elim

theorem dehomogeniseTernary_eq_sum (P : MvPolynomial (Fin 3) K) :
    dehomogeniseTernary P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [dehomogeniseTernary, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem wt_dehomogeniseTernary {a e : ℕ} {P : MvPolynomial (Fin 3) K} (hP : P.IsWeightedHomogeneous (w3 a) e) :
    HasWeightedDegreeLE a e (dehomogeniseTernary P) := by
  rw [wt_iff]
  intro i j hij
  rw [dehomogeniseTernary_eq_sum, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [if_pos h1] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, w3] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have : m 2 + a * m 1 ≤ e := by rw [← hw]; nlinarith
        exact_mod_cast this
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [if_neg h1] at hm0; exact (hm0 (by simp)).elim

def normCofactor (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) *
      derivative G ^ k

theorem dvd_norm_sub_normCofactor_mul (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) - normCofactor G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have hCH : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have hdeg : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp [B]
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [B, χ]
  rw [aeval_eq_sum_range, hdeg, Finset.sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one] at hCH
  have hb : AdjoinRoot.mk G (normCofactor G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [normCofactor, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow, map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * hCH

theorem wt_normCofactor (h0 : WeightLaws) (h0' : CharpolyWeight) {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (hdeg : G.natDegree = N)
    (hN : 1 ≤ N) (hw : HasWeightedDegreeLE a (a * N) G) : HasWeightedDegreeLE a (a * (N - 1) * (N - 1)) (normCofactor G hG) := by
  have hw' : HasWeightedDegreeLE a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : HasWeightedDegreeLE a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (h0 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  refine wt_sum h0 _ _ fun k hk => ?_
  rw [Finset.mem_range, hdeg] at hk
  have hc := wt_C_mul (wt_pow h0 hd k) (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1))
  refine (h0 K a).2.2.1 _ _ _ ?_ hc
  have h1 := h0' K a N (a * (N - 1)) G (derivative G) hG hdeg hw' hd (N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 : k * (a * (N - 1)) + (C ((-1 : K) ^ (G.natDegree + 1)) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff
        (k + 1)).natDegree ≤ (N - 1) * (a * (N - 1)) := e1 ▸ Nat.add_le_add_left h2 _
  have h4 := (Nat.cast_le (α := ℤ)).mpr h3
  push_cast [Nat.cast_sub hN] at h4 ⊢
  linarith

theorem isHomogeneous_natCast_add_one (n : ℕ) : ((n : BinaryFormRing K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem isHomogeneous_coeff_derivative {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have := (hG.hom (i + 1) hi).mul (isHomogeneous_natCast_add_one (K := K) i)
    convert this using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_derivative_eq_zero {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) {i : ℕ}
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem coeff_derivCombination (G : (BinaryFormRing K)[X]) (α β : K) (lam : BinaryFormRing K) (i : ℕ) :
    (fD G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) * ((i : BinaryFormRing K) + 1)) := by
  simp [fD, coeff_dv, coeff_derivative]

theorem coeff_derivCombination_eq_zero_of_le {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) (α β : K) (lam : BinaryFormRing K) {i : ℕ}
    (hi : N ≤ i) : (fD G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · subst h; exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [coeff_derivCombination, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1) (by rw [hG.deg]; omega), hc]
  simp

theorem isHomogeneous_coeff_derivCombination {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) (ha : 1 ≤ a) (α β : K)
    {lam : BinaryFormRing K} (hlam : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((fD G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have e3 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 e3
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul (MvPolynomial.IsHomogeneous.pderiv (i := 0) (hG.hom i hi.le))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul (MvPolynomial.IsHomogeneous.pderiv (i := 1) (hG.hom i hi.le))
    have t3 := hlam.mul ((hG.hom (i + 1) hi).mul (isHomogeneous_natCast_add_one (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at t3
    rw [coeff_derivCombination]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at t3
    exact (t1.add t2).add t3
  · rw [coeff_derivCombination_eq_zero_of_le hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_derivCombination_eq_zero_of_lt {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) (ha : 1 ≤ a) (α β : K) (lam : BinaryFormRing K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (fD G α β lam).coeff i = 0 := by
  refine coeff_derivCombination_eq_zero_of_le hG α β lam (not_lt.mp fun h => ?_)
  have e3 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at e3
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

theorem dehomogenise_derivCombination (G : (BinaryFormRing K)[X]) (α β : K) (lam : BinaryFormRing K) :
    dehomogenise₂ (fD G α β lam) = C (C α) * dehomogenise₂ (dv 0 G) + C (C β) * dt (dehomogenise₂ G) + C (dehomogeniseForm lam) * derivative (dehomogenise₂ G) := by
  rw [← dehomogenise_coeffDerivative_one, derivative_dehomogenise]
  simp [fD, dehomogenise₂, dehomogeniseForm, Polynomial.map_add, Polynomial.map_mul, Polynomial.algebraMap_apply]

theorem affine_data_of_res (h0 : WeightLaws) (h0' : CharpolyWeight)
    (hres : ∀ {K : Type} [Field K] {a N w : ℕ} {G H : (BinaryFormRing K)[X]}, Form a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
        (res G H).IsHomogeneous (N * w)) : AffineDataAt := by
  intro p _ K _ _ _ a N Gw C0 hL
  obtain ⟨α, β, lam, hd⟩ := hL.data
  have hF := hd.form
  have hm := monic_dehomogenise hF
  have hdeg := natDegree_dehomogenise hF
  have ha := hd.a1
  have hN2 := hd.N2
  have hD := hres hF (isHomogeneous_coeff_derivative hF) (fun i hi => coeff_derivative_eq_zero hF hi)
  have hΦ := hres hF (isHomogeneous_coeff_derivCombination hF ha α β hd.lamIsHomogeneous) (fun i hi => coeff_derivCombination_eq_zero_of_lt hF ha α β lam hi)
  have hnorm : dehomogeniseForm (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction)))) =
      Algebra.norm K[X] (AdjoinRoot.mk (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction)))
        (derivative (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction))))) := by
    rw [derivative_dehomogenise]; exact norm_mk_map (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have hΔdeg : (dehomogeniseForm (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction))))).natDegree =
      a * N * (N - 1) := by
    rw [natDegree_dehomogeniseForm hD hL.d01]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨normCofactor _ hm, ?_⟩
  refine ⟨ha, hN2, hm, hdeg, weight_dehomogenise hF, irreducible_dehomogenise hF hd.irr, hnorm, hΔdeg,
    wt_normCofactor h0 h0' hm hdeg (by omega) (weight_dehomogenise hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact dvd_norm_sub_normCofactor_mul _ hm
  · have := wt_dehomogeniseTernary hL.hom
    convert this using 1; push_cast; ring
  · have h1 : dehomogeniseTernary (MvPolynomial.pderiv 1 (toRel3 (Gw.map (MvPolynomial.map wittReduction)))) =
        derivative (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction))) := by rw [← derivative_dehomogeniseTernary, dehomogeniseTernary_toRel3]
    have h2 := dehomogeniseTernary_toRel3 (Gw.map (MvPolynomial.map wittReduction))
    have h3 : dehomogeniseTernary (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [dehomogeniseTernary]
    rw [derivative_dehomogeniseTernary, hL.dC 1, map_toRel3]
    simp only [dehomogeniseTernary] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : dehomogeniseTernary (MvPolynomial.pderiv 2 (toRel3 (Gw.map (MvPolynomial.map wittReduction)))) =
        dt (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction))) := by rw [← innerDerivative_dehomogeniseTernary, dehomogeniseTernary_toRel3]
    have h2 := dehomogeniseTernary_toRel3 (Gw.map (MvPolynomial.map wittReduction))
    have h3 : dehomogeniseTernary (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by simp [dehomogeniseTernary]
    rw [innerDerivative_dehomogeniseTernary, hL.dC 2, map_toRel3]
    simp only [dehomogeniseTernary] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, tp]
  · refine ⟨C (dehomogeniseForm lam) - C (C ((a : K) * α)) * X, C (C β - C α * X), fun h hΔ hΦ' => ?_⟩
    have key : AdjoinRoot.mk (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction)))
        ((C (dehomogeniseForm lam) - C (C ((a : K) * α)) * X) * derivative (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction))) +
          C (C β - C α * X) * dt (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction)))) =
        AdjoinRoot.mk (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction))) (dehomogenise₂ (fD (Gw.map (MvPolynomial.map wittReduction)) α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := euler_identity_dehomogenise hF
      rw [dehomogenise_derivCombination]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : dehomogeniseForm (res (Gw.map (MvPolynomial.map wittReduction)) (fD (Gw.map (MvPolynomial.map wittReduction)) α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (dehomogenise₂ (Gw.map (MvPolynomial.map wittReduction)))
          (dehomogenise₂ (fD (Gw.map (MvPolynomial.map wittReduction)) α β lam))) :=
      norm_mk_map (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at hΦ'
    have hD0 : dehomogeniseForm (res (Gw.map (MvPolynomial.map wittReduction)) (derivative (Gw.map (MvPolynomial.map wittReduction)))) ≠ 0 := by
      intro e; rw [e, natDegree_zero] at hΔdeg; omega
    have h0' : h ≠ 0 := by rintro rfl; exact hD0 (zero_dvd_iff.mp hΔ)
    have := hd.R (homogeniseToDegree h.natDegree h) (homogeniseToDegree_dvd hD hΔ) (homogeniseToDegree_dvd hΦ hΦ')
    rwa [totalDegree_homogeniseToDegree h0'] at this

theorem affine_data_of (h0 : WeightLaws) (h0' : CharpolyWeight) : AffineDataAt :=
  affine_data_of_res h0 h0' fun hG hH hH' => res_isHomogeneous hG hH hH'

end AbcNumberFields.D
