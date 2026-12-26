/- Reading edition
Combines bounded nondivisible pairs, congruence closure, and differential nondivisibility
to obtain bounded pairs whose prescribed linear combination is nonzero at a given point.
-/

import P.Arithmetic.E.ExplicitCurveCongruenceWitnesses

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open ArithmeticCore.D hiding CurveDifferentialHypotheses Condition k1_2 wittDen pairedCongruenceClosure differentialNondivisibility CurveDifferentialRankLowerBound existsBoundedNondivisiblePair existsPointwiseNonvanishingPair boundedCongruenceRepresentatives
open Polynomial

section
variable {K : Type} [Field K]

private theorem wt_of_eq {a : ℕ} {n m : ℤ} {u : K[X][X]} (h : n = m) (hu : LaurentPoly a n u) : LaurentPoly a m u := h ▸ hu

private theorem dvd_modByMonic_sub_self {G : K[X][X]} (u : K[X][X]) : G ∣ u %ₘ G - u := by
  have e := modByMonic_add_div u G
  exact ⟨-(u /ₘ G), by linear_combination e⟩

private theorem eval_modByMonic_of_eval_zero {G : K[X][X]} {t0 s0 : K} (h0 : evalBivariate8 G t0 s0 = 0) (u : K[X][X]) :
    evalBivariate8 (u %ₘ G) t0 s0 = evalBivariate8 u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [evalBivariate8, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem degreeCompatible_modByMonic {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} {q qs qDouble R R' : K[X][X]}
    (h : DegreeCompatible p G b c Δ q qs qDouble R R') : DegreeCompatible p G b c Δ q qs qDouble (R %ₘ G) (R' %ₘ G) := by
  unfold D.DegreeCompatible at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have e := dvd_sub h1 (dvd_modByMonic_sub_self R)
    rwa [sub_sub, add_sub_cancel] at e
  · have e := dvd_sub h2 (dvd_modByMonic_sub_self R')
    rwa [sub_sub, add_sub_cancel] at e

private theorem exists_coeff_mod_decomposition (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have hc : ∀ f : K[X] → K[X], f 0 = 0 → ∀ i,
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    intro f hf i
    rw [finset_sum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · have hz : u.coeff i = 0 := by simpa using hi
      rw [hz, hf]
  have hCoeff : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j / h)).coeff i = u.coeff i / h :=
    hc (fun x => x / h) (by simp)
  have hCoeffMod : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j % h)).coeff i = u.coeff i % h :=
    hc (fun x => x % h) (by simp)
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, hCoeffMod⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, hCoeff, hCoeffMod]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem wt_coeffwise_remainder {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]} (hu : u.natDegree < N)
    (hρ : ∀ i, ρ.coeff i = u.coeff i % h) : LaurentPoly a (((h.natDegree + a * (N - 1) : ℕ) : ℤ) - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := by
    intro h0
    apply hi
    rw [hρ, h0, EuclideanDomain.zero_mod]
  have hiLe : i ≤ N - 1 := by
    have := le_natDegree_of_ne_zero hui
    omega
  have hDegLt : (ρ.coeff i).natDegree < h.natDegree := by
    apply natDegree_lt_natDegree hi
    rw [hρ]
    exact degree_mod_lt _ hh
  have hai : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a hiLe
  have key : (((ρ.coeff i).natDegree + a * i + 1 : ℕ) : ℤ) ≤ ((h.natDegree + a * (N - 1) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : (ρ.coeff i).natDegree + a * i + 1 ≤ h.natDegree + a * (N - 1))
  push_cast at key ⊢
  linarith

private theorem exists_mul_eq_norm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S) (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  have hχ : aeval x (Algebra.leftMulMatrix b x).charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card ι * aeval x (Algebra.leftMulMatrix b x).charpoly.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add (Algebra.leftMulMatrix b x).charpoly)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card ι) * e

private theorem exists_nonzero_constant_mod_mul {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G) (hH : ¬ G ∣ H) :
    ∃ h : K[X], h ≠ 0 ∧ ∃ liftPoly8 : K[X][X], G ∣ C h - H * liftPoly8 := by
  haveI : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  haveI : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  haveI : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rw [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
    exact hH
  · obtain ⟨y, hy⟩ := exists_mul_eq_norm pb.basis (AdjoinRoot.mk G H)
    obtain ⟨liftPoly8, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨liftPoly8, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem wt_curveDeriv (h0 : WeightedMulStatement) {a N : ℕ} {G u : K[X][X]} {n : ℤ} (hG : LaurentPoly a (a * N) G) (hu : LaurentPoly a n u) :
    LaurentPoly a (n + a * N - a - 1) (jacobianDeterminant G u) := by
  obtain ⟨hmul, hAddRelation, -, hdt, hMemProp, -⟩ := h0 K a
  have e1 := hmul _ _ _ _ (hMemProp _ _ hG) (hdt _ _ hu)
  have e2 := hmul _ _ _ _ (hdt _ _ hG) (hMemProp _ _ hu)
  exact (hAddRelation _ _ _ (wt_of_eq (by ring) e1) (wt_of_eq (by ring) e2)).2

private theorem wt_modByMonic_of_C_mul_congruence (h0 : WeightedMulStatement) {a N : ℕ} {G X Y : K[X][X]} {h : K[X]} {n : ℤ} (hG : G.Monic)
    (hN : G.natDegree = N) (hwG : LaurentPoly a (a * N) G) (hh : h ≠ 0) (hd : G ∣ C h * Y - X) (hX : LaurentPoly a n X) :
    LaurentPoly a (n - h.natDegree) (Y %ₘ G) := by
  obtain ⟨-, -, -, -, -, hCoeffMod, hC, -⟩ := h0 K a
  have e : C h * (Y %ₘ G) = X %ₘ G := by
    have e1 : C h * (Y %ₘ G) = (C h * Y) %ₘ G := by
      simpa only [smul_eq_C_mul] using (smul_modByMonic h Y).symm
    rw [e1]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (hCoeffMod N n G X hG hN hwG hX).1
  rw [← e] at hw
  exact (hC _ h _ hh).mp (wt_of_eq (by ring) hw)

end

theorem pointwise_pair_of_differential_bounds (h0 : WeightedMulStatement) (h2 : existsBoundedNondivisiblePair) (h3 : pairedCongruenceClosure) (h4 : differentialNondivisibility) : existsPointwiseNonvanishingPair := by
  intro K _ _ p _ _ a N G b c Δ hA hp t0 s0 t1 hSOne hΔ
  obtain ⟨hmul, hAddRelation, hmono, -, hMemProp, -, -, hHeightLast⟩ := h0 K a
  obtain ⟨q, qs, qDouble, R, R', hrep, ⟨hInvMem, hInvMemR⟩, hR'⟩ := h2 K p a N G b c Δ hA hp
  obtain ⟨hRep, hLin, hsum, hHouseOneLe⟩ := h3 K p a N G b c Δ hA
  have hH := h4 K p a N G b c Δ hA hp R R' hR'
  have hOneLeCastA : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (1 : ℤ) ≤ (a : ℤ) * N - a := by nlinarith
  have hp0 : (1 : ℤ) ≤ p := by
    have := (Fact.out : p.Prime).one_lt
    omega
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by omega
  have hpLe : (p : ℤ) ≤ pPlusCeilDivTwice p N := by exact_mod_cast Nat.le_add_right p _
  have hk : ((k1_2 p N + 2 * a * N : ℕ) : ℤ) = (k1_2 p N : ℤ) + 2 * a * N := by push_cast; ring
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
    have := hA.N2
    omega
  have hLaurentDerivative : LaurentPoly a (a * N - a) (derivative G) := hMemProp _ _ hA.ternaryWittCoeff
  have hProp : LaurentPoly a ((p - 1 : ℕ) : ℤ) (htPos2 p : K[X][X]) := by
    have := hHeightLast (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have hHeightLe := (hAddRelation _ _ _ (wt_curveDeriv h0 hA.ternaryWittCoeff hInvMem)
    (hmono _ _ _ (by linarith) (hmul _ _ _ _ (hmul _ _ _ _ hLaurentDerivative hProp) hInvMemR))).2
  have hInvR := wt_curveDeriv h0 hA.ternaryWittCoeff hInvMemR
  obtain ⟨h, hh, liftPoly8, hHs⟩ := exists_nonzero_constant_mod_mul hA.monic hA.curvePolynomialIrreducible hH
  obtain ⟨A1, hA1_2⟩ : ∃ A1, A1 = (C (Δ ^ p) * liftPoly8 * R') %ₘ G := ⟨_, rfl⟩
  obtain ⟨A2, hA2_2⟩ : ∃ A2, A2 = (-(C (Δ ^ p) * liftPoly8 * jacobianDeterminant G R')) %ₘ G := ⟨_, rfl⟩
  obtain ⟨m1, hM1, hA1, hRhoEstOne⟩ := exists_coeff_mod_decomposition h A1
  obtain ⟨m2, hRhoMulLe, hA2, hRhoEstimate⟩ := exists_coeff_mod_decomposition h A2
  have hGNeOne : G ≠ 1 := by
    intro e
    have h1 := hA.deg
    rw [e, natDegree_one] at h1
    have := hA.N2
    omega
  have hA1Deg : A1.natDegree < N := by
    rw [hA1_2, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic hGNeOne
  have hA2Deg : A2.natDegree < N := by
    rw [hA2_2, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic hGNeOne
  have hBoundOne := wt_coeffwise_remainder (a := a) hh hA1Deg hRhoEstOne
  have hBoundTwo := wt_coeffwise_remainder (a := a) hh hA2Deg hRhoEstimate
  have hcast : ((h.natDegree + a * (N - 1) : ℕ) : ℤ) = h.natDegree + a * N - a := by
    rw [Nat.cast_add, Nat.cast_mul, hN1]
    ring
  have d1 : G ∣ A1 - C (Δ ^ p) * liftPoly8 * R' := by
    rw [hA1_2]
    exact dvd_modByMonic_sub_self _
  have d2 : G ∣ A2 + C (Δ ^ p) * liftPoly8 * jacobianDeterminant G R' := by
    rw [hA2_2, ← sub_neg_eq_add]
    exact dvd_modByMonic_sub_self _
  have hRepBound := hRep q qs qDouble R R' hrep
  have hSumBound := degreeCompatible_modByMonic (hsum _ _ _ _ _ _ _ _ _ _ (hsum _ _ _ _ _ _ _ _ _ _ hHouseOneLe (hLin (-m1) _ _ _ _ _ hRepBound))
    (hLin (-m2) _ _ _ _ _ hrep))
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * (jacobianDeterminant G R - derivative G * htPos2 p * R') + -m2 * R) -
      (hM1 * (jacobianDeterminant G R - derivative G * htPos2 p * R') + hRhoMulLe * R) := by
    have e : C h * (C (Δ ^ p) + -m1 * (jacobianDeterminant G R - derivative G * htPos2 p * R') + -m2 * R) -
        (hM1 * (jacobianDeterminant G R - derivative G * htPos2 p * R') + hRhoMulLe * R) =
        C (Δ ^ p) * (C h - (R' * jacobianDeterminant G R - R * jacobianDeterminant G R' - derivative G * htPos2 p * R' ^ 2) * liftPoly8) -
          (jacobianDeterminant G R - derivative G * htPos2 p * R') * (A1 - C (Δ ^ p) * liftPoly8 * R') -
          R * (A2 + C (Δ ^ p) * liftPoly8 * jacobianDeterminant G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs _) (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have hDvd : G ∣ C h * (0 + -m1 * jacobianDeterminant G R' + -m2 * R') - (hM1 * jacobianDeterminant G R' + hRhoMulLe * R') := by
    have e : C h * (0 + -m1 * jacobianDeterminant G R' + -m2 * R') - (hM1 * jacobianDeterminant G R' + hRhoMulLe * R') =
        -(jacobianDeterminant G R' * (A1 - C (Δ ^ p) * liftPoly8 * R')) - R' * (A2 + C (Δ ^ p) * liftPoly8 * jacobianDeterminant G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have hHeightOne := (hAddRelation _ _ _ (hmul _ _ _ _ hBoundOne hHeightLe) (hmono _ _ _ (by linarith) (hmul _ _ _ _ hBoundTwo hInvMem))).1
  have hHeightTwo := (hAddRelation _ _ _ (hmul _ _ _ _ hBoundOne hInvR) (hmono _ _ _ (by linarith) (hmul _ _ _ _ hBoundTwo hInvMemR))).1
  have hReduceOne := wt_modByMonic_of_C_mul_congruence h0 hA.monic hA.deg hA.ternaryWittCoeff hh dX hHeightOne
  have hReduceTwo := wt_modByMonic_of_C_mul_congruence h0 hA.monic hA.deg hA.ternaryWittCoeff hh hDvd hHeightTwo
  by_cases hWitness : evalBivariate8 R t0 s0 + evalBivariate8 R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, qDouble, R, R', hrep, And.intro (hmono _ _ _ (by linarith) hInvMem) (hmono _ _ _ (by linarith) hInvMemR), hWitness⟩
  by_cases hEvalZero49 : evalBivariate8 (jacobianDeterminant G R - derivative G * htPos2 p * R') t0 s0 + evalBivariate8 (jacobianDeterminant G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, hRepBound, And.intro (hmono _ _ _ (by linarith) hHeightLe) (hmono _ _ _ (by linarith) hInvR), hEvalZero49⟩
  refine ⟨_, _, _, _, _, hSumBound, And.intro (hmono _ _ _ (by linarith) hReduceOne) (hmono _ _ _ (by linarith) hReduceTwo), ?_⟩
  rw [eval_modByMonic_of_eval_zero hSOne, eval_modByMonic_of_eval_zero hSOne]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [evalBivariate8, eval_add, eval_mul, eval_neg, eval_sub, eval_C, eval_pow, eval_zero] at hz hWitness hEvalZero49
  linear_combination hz + ((m1.eval (C s0)).eval t0) * hEvalZero49 + ((m2.eval (C s0)).eval t0) * hWitness

end ArithmeticCore.EffectiveDiophantineBounds
