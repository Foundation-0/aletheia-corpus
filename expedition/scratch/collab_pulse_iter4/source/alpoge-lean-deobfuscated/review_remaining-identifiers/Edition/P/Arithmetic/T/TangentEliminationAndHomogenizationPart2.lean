/- Reading edition
Constructs polynomial numerators for logarithmic derivatives and Jacobian minors,
eliminates tangent variables by determinant identities, and proves evaluation and degree
formulas for homogenized substitutions.
-/

module
public import P.Arithmetic.D.DerivationAndIntegralRelationStatementsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations.isTangentSolution
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open Fintype (card)

section Linear
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
  (c : γ → S) (t : Fin s → S) (ϑ : S)

omit [Fintype σ] [DecidableEq σ] in
theorem exists_log_deriv_direction_eq_sum_mul (l : σ ⊕ Fin r) :
    ∃ β : γ ⊕ Fin s → S, ∀ z, 𝒮.logDeriv4 c t ϑ z l = ∑ m, z m * β m := by
  let e := fun (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) m =>
    evalCoeffPoly c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv m b))
  let w := evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W)
  refine ⟨fun m => (e (𝒮.A l) m - evalCoeffPoly c t ϑ (Polynomial.derivative (𝒮.A l)) * e 𝒮.W m / w) /
      evalCoeffPoly c t ϑ (𝒮.A l) - (e 𝒮.B m - evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.B) * e 𝒮.W m / w) /
      evalCoeffPoly c t ϑ 𝒮.B, fun z => ?_⟩
  simp only [ScaledEmbedding.logDeriv4, ScaledEmbedding.residueRatio, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [e, w]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem log_deriv_sub_eq_sum (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (Sum.elim z y) l - 𝒮.logDeriv4 c t ϑ (Sum.elim z y') l =
      ∑ j, (y j - y' j) * 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  obtain ⟨β, hβ⟩ := exists_log_deriv_direction_eq_sum_mul 𝒮 c t ϑ l
  simp only [hβ, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp only [Pi.single_eq_same, one_mul]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem cramer_residual_independent_of_y (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (Sum.elim z y) l * 𝒮.logDerivMinor c t ϑ I -
        ∑ i, 𝒮.logDeriv4 c t ϑ (Sum.elim z y) (I i) * 𝒮.logDerivMinor c t ϑ (Function.update I i l) =
      𝒮.logDeriv4 c t ϑ (Sum.elim z y') l * 𝒮.logDerivMinor c t ϑ I -
        ∑ i, 𝒮.logDeriv4 c t ϑ (Sum.elim z y') (I i) * 𝒮.logDerivMinor c t ϑ (Function.update I i l) := by
  classical
  set T : Fin s → σ ⊕ Fin r → S := fun j l => 𝒮.logDeriv4 c t ϑ (Sum.elim 0 (Pi.single j 1)) l with hT
  set M : Matrix (Fin s) (Fin s) S := Matrix.of fun j i => T j (I i) with hM
  have hDetEq : 𝒮.logDerivMinor c t ϑ I = M.det := rfl
  have hUpdateDet : ∀ i, 𝒮.logDerivMinor c t ϑ (Function.update I i l) = (M.updateCol i fun j => T j l).det := by
    intro i
    unfold ScaledEmbedding.logDerivMinor
    congr 1
    ext j i'
    by_cases h : i' = i
    · subst h; simp [M, T]
    · simp [M, T, h, Function.update_apply]
  have hCramer : ∀ j, ∑ i, M j i * (M.updateCol i fun j => T j l).det = T j l * M.det := by
    intro j
    have := congr_fun (Matrix.mulVec_cramer M fun j => T j l) j
    simp only [Matrix.mulVec, dotProduct, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, mul_comm]
  have hd : ∀ l', 𝒮.logDeriv4 c t ϑ (Sum.elim z y) l' =
      𝒮.logDeriv4 c t ϑ (Sum.elim z y') l' + ∑ j, (y j - y' j) * T j l' := by
    intro l'
    rw [← log_deriv_sub_eq_sum 𝒮 c t ϑ z y y' l']
    ring
  simp_rw [hUpdateDet, hDetEq, hd]
  have hsum : ∑ i, (∑ j, (y j - y' j) * T j (I i)) * (M.updateCol i fun j => T j l).det =
      ∑ j, (y j - y' j) * (T j l * M.det) := by
    simp_rw [← hCramer, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [M, Matrix.of_apply]
    ring
  simp_rw [add_mul, Finset.sum_add_distrib, hsum, Finset.sum_mul]
  simp_rw [mul_assoc]
  ring

omit [Fintype σ] [DecidableEq σ] in
theorem cramer_identity_of_vanishing (I : Fin s → σ ⊕ Fin r) (z : γ → S) (y y' : Fin s → S)
    (hWitness : ∀ j, 𝒮.logDeriv4 c t ϑ (Sum.elim z y) (I j) = 0) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 c t ϑ (Sum.elim z y) l * 𝒮.logDerivMinor c t ϑ I =
      𝒮.logDeriv4 c t ϑ (Sum.elim z y') l * 𝒮.logDerivMinor c t ϑ I -
        ∑ i, 𝒮.logDeriv4 c t ϑ (Sum.elim z y') (I i) * 𝒮.logDerivMinor c t ϑ (Function.update I i l) := by
  rw [← cramer_residual_independent_of_y 𝒮 c t ϑ I z y y' l]
  simp [hWitness]

end Linear

section SupportSection
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ} (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))
  (coeffs11 : γ → k)

def subst (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  h.eval₂ (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (coeffs11 g)) (fun i => X (some i)))) (X none)

def trivialAbelianVariety {S : Type} (t : Fin s → S) (ϑ : S) : Option (Fin s) → S := fun o => Option.elim o ϑ t

omit [Fintype γ] in
theorem eval_coeff_poly_eq_aeval_subst {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    evalCoeffPoly (algebraMap k S ∘ coeffs11) t ϑ h = aeval (trivialAbelianVariety t ϑ) (subst coeffs11 h) := by
  unfold evalCoeffPoly trivialAbelianVariety subst
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n; simp [evaluationHom2]
    · intro i; cases i <;> simp [evaluationHom2]
  · simp

def coeffDirectionalDerivPoly (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  ∑ m, C (ζ m) * subst coeffs11 (h.sum fun n b => Polynomial.monomial n (pderiv m b))

def residueNumerator (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : MvPolynomial (Option (Fin s)) k :=
  coeffDirectionalDerivPoly coeffs11 ζ h * subst coeffs11 (Polynomial.derivative 𝒮.W) - subst coeffs11 (Polynomial.derivative h) * coeffDirectionalDerivPoly coeffs11 ζ 𝒮.W

theorem aeval_coeff_directional_deriv_poly {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (ζ : γ ⊕ Fin s → k) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    ∑ m, (algebraMap k S ∘ ζ) m * evalCoeffPoly (algebraMap k S ∘ coeffs11) t ϑ
        (h.sum fun n b => Polynomial.monomial n (pderiv m b)) = aeval (trivialAbelianVariety t ϑ) (coeffDirectionalDerivPoly coeffs11 ζ h) := by
  simp [coeffDirectionalDerivPoly, map_sum, eval_coeff_poly_eq_aeval_subst]

omit [Fintype σ] [DecidableEq σ] in
theorem residue_mul_deriv_eq_aeval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : aeval (trivialAbelianVariety t ϑ) (subst coeffs11 (Polynomial.derivative 𝒮.W)) ≠ 0) :
    𝒮.residueRatio (algebraMap k S ∘ coeffs11) t ϑ (algebraMap k S ∘ ζ) h *
        aeval (trivialAbelianVariety t ϑ) (subst coeffs11 (Polynomial.derivative 𝒮.W)) = aeval (trivialAbelianVariety t ϑ) (residueNumerator 𝒮 coeffs11 ζ h) := by
  have e := aeval_coeff_directional_deriv_poly coeffs11 t ϑ ζ
  simp only [ScaledEmbedding.residueRatio, eval_coeff_poly_eq_aeval_subst] at *
  rw [e, e, residueNumerator, map_sub, map_mul, map_mul]
  field_simp

def commonDenominator4 : MvPolynomial (Option (Fin s)) k :=
  subst coeffs11 (Polynomial.derivative 𝒮.W) * subst coeffs11 𝒮.B * ∏ l, subst coeffs11 (𝒮.A l)

def logDerivNumerator (ζ : γ ⊕ Fin s → k) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (residueNumerator 𝒮 coeffs11 ζ (𝒮.A l) * subst coeffs11 𝒮.B - residueNumerator 𝒮 coeffs11 ζ 𝒮.B * subst coeffs11 (𝒮.A l)) *
    ∏ l' ∈ Finset.univ.erase l, subst coeffs11 (𝒮.A l')

theorem log_deriv_mul_denom_eq_aeval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (ζ : γ ⊕ Fin s → k)
    (hP : aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11) ≠ 0) (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 (algebraMap k S ∘ coeffs11) t ϑ (algebraMap k S ∘ ζ) l * aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11) =
      aeval (trivialAbelianVariety t ϑ) (logDerivNumerator 𝒮 coeffs11 ζ l) := by
  have hProductSqBound := Finset.mul_prod_erase Finset.univ (fun l => aeval (trivialAbelianVariety t ϑ) (subst coeffs11 (𝒮.A l)))
    (Finset.mem_univ l)
  simp only [commonDenominator4, map_mul, map_prod] at hP
  rw [← hProductSqBound] at hP
  have hw : aeval (trivialAbelianVariety t ϑ) (subst coeffs11 (Polynomial.derivative 𝒮.W)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hb : aeval (trivialAbelianVariety t ϑ) (subst coeffs11 𝒮.B) ≠ 0 := by
    intro h; apply hP; simp [h]
  have ha : aeval (trivialAbelianVariety t ϑ) (subst coeffs11 (𝒮.A l)) ≠ 0 := by
    intro h; apply hP; simp [h]
  have hA := residue_mul_deriv_eq_aeval 𝒮 coeffs11 t ϑ ζ (𝒮.A l) hw
  have hB := residue_mul_deriv_eq_aeval 𝒮 coeffs11 t ϑ ζ 𝒮.B hw
  simp only [ScaledEmbedding.logDeriv4, commonDenominator4, logDerivNumerator, eval_coeff_poly_eq_aeval_subst, map_mul, map_sub, map_prod]
  rw [← hProductSqBound, ← hA, ← hB]
  field_simp

def jacobianMinorNumerator (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  (Matrix.of fun j i => logDerivNumerator 𝒮 coeffs11 (Sum.elim 0 (Pi.single j 1)) (I i)).det

theorem minor_mul_denom_pow_eq_aeval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (hP : aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11) ≠ 0) (I : Fin s → σ ⊕ Fin r) :
    𝒮.logDerivMinor (algebraMap k S ∘ coeffs11) t ϑ I * aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11) ^ s =
      aeval (trivialAbelianVariety t ϑ) (jacobianMinorNumerator 𝒮 coeffs11 I) := by
  have hz : ∀ j : Fin s, (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → S) =
      algebraMap k S ∘ (Sum.elim 0 (Pi.single j 1) : γ ⊕ Fin s → k) := by
    intro j; funext x
    cases x with
    | inl g => simp
    | inr i => by_cases h : i = j <;> simp [h]
  have hs : (aeval (trivialAbelianVariety t ϑ)) (commonDenominator4 𝒮 coeffs11) ^ s = (aeval (trivialAbelianVariety t ϑ)) (commonDenominator4 𝒮 coeffs11) ^ card (Fin s) := by
    rw [Fintype.card_fin]
  rw [ScaledEmbedding.logDerivMinor, jacobianMinorNumerator, AlgHom.map_det, mul_comm, hs, ← Matrix.det_smul]
  congr 1
  ext j i
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply]
  rw [hz j, mul_comm, log_deriv_mul_denom_eq_aeval 𝒮 coeffs11 t ϑ _ hP]

def eliminatedLogDerivNumerator (derivCoeffs4 : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k :=
  logDerivNumerator 𝒮 coeffs11 (Sum.elim derivCoeffs4 0) l * jacobianMinorNumerator 𝒮 coeffs11 I -
    ∑ i, logDerivNumerator 𝒮 coeffs11 (Sum.elim derivCoeffs4 0) (I i) * jacobianMinorNumerator 𝒮 coeffs11 (Function.update I i l)

theorem eliminated_log_deriv_eq_aeval {S : Type} [Field S] [Algebra k S] (t : Fin s → S) (ϑ : S) (derivCoeffs4 : γ → k)
    (hP : aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11) ≠ 0) (I : Fin s → σ ⊕ Fin r) (y : Fin s → S)
    (hWitness : ∀ j, 𝒮.logDeriv4 (algebraMap k S ∘ coeffs11) t ϑ (Sum.elim (algebraMap k S ∘ derivCoeffs4) y) (I j) = 0)
    (l : σ ⊕ Fin r) :
    𝒮.logDeriv4 (algebraMap k S ∘ coeffs11) t ϑ (Sum.elim (algebraMap k S ∘ derivCoeffs4) y) l *
        aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11 * jacobianMinorNumerator 𝒮 coeffs11 I) =
      aeval (trivialAbelianVariety t ϑ) (eliminatedLogDerivNumerator 𝒮 coeffs11 derivCoeffs4 I l) := by
  have hw0 : (Sum.elim (algebraMap k S ∘ derivCoeffs4) 0 : γ ⊕ Fin s → S) = algebraMap k S ∘ Sum.elim derivCoeffs4 0 := by
    funext x; cases x <;> simp
  have hC := cramer_identity_of_vanishing 𝒮 (algebraMap k S ∘ coeffs11) t ϑ I (algebraMap k S ∘ derivCoeffs4) y 0 hWitness l
  rw [hw0] at hC
  have hm := minor_mul_denom_pow_eq_aeval 𝒮 coeffs11 t ϑ hP
  have hn := log_deriv_mul_denom_eq_aeval 𝒮 coeffs11 t ϑ (Sum.elim derivCoeffs4 0) hP
  have hsum : ∑ i, aeval (trivialAbelianVariety t ϑ) (logDerivNumerator 𝒮 coeffs11 (Sum.elim derivCoeffs4 0) (I i)) *
      aeval (trivialAbelianVariety t ϑ) (jacobianMinorNumerator 𝒮 coeffs11 (Function.update I i l)) =
      (aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11) ^ s * aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11)) *
        ∑ i, 𝒮.logDeriv4 (algebraMap k S ∘ coeffs11) t ϑ (algebraMap k S ∘ Sum.elim derivCoeffs4 0) (I i) *
          𝒮.logDerivMinor (algebraMap k S ∘ coeffs11) t ϑ (Function.update I i l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hn, ← hm]
    ring
  simp only [eliminatedLogDerivNumerator, map_mul, map_sub, map_sum]
  rw [hsum, ← hn, ← hm]
  linear_combination (aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11) ^ s * aeval (trivialAbelianVariety t ϑ) (commonDenominator4 𝒮 coeffs11)) * hC

end SupportSection

section Clear
variable {k R S ι : Type} [Field k] [CommRing R] [Algebra k R] [Field S] [Algebra k S]

def homogenizedEval4 (M : ℕ) (p : MvPolynomial ι k) (u : ι → R) (d : R) : R :=
  ∑ m ∈ p.support, algebraMap k R (p.coeff m) * m.prod (fun i e => u i ^ e) * d ^ (M - m.degree)

def homogenizedCoeffPolyEval (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (num : Option ι → R) (d : R) : R :=
  ∑ n ∈ Finset.range (N + 1), homogenizedEval4 M (Q.coeff n) (num ∘ some) d * num none ^ n * d ^ (N - n)

theorem map_homogenized_eval (φ : R →ₐ[k] S) (M : ℕ) (p : MvPolynomial ι k) (hp : p.totalDegree ≤ M) (u : ι → R) (d : R)
    (hd : φ d ≠ 0) : φ (homogenizedEval4 M p u d) = φ d ^ M * aeval (fun i => φ (u i) / φ d) p := by
  rw [homogenizedEval4, map_sum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hDegLe : m.degree ≤ M := (le_totalDegree hm).trans hp
  have hProductSqBound : ∏ i ∈ m.support, (φ (u i) / φ d) ^ m i =
      (∏ i ∈ m.support, φ (u i) ^ m i) / φ d ^ m.degree := by
    simp_rw [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hProductSqBound, map_mul, map_mul, map_pow, AlgHom.commutes, Finsupp.prod, map_prod]
  simp_rw [map_pow]
  rw [← Nat.sub_add_cancel hDegLe, pow_add, Nat.add_sub_cancel]
  field_simp

theorem map_homogenized_comp (φ : R →ₐ[k] S) (Q : Polynomial (MvPolynomial ι k)) (N M : ℕ) (hN : Q.natDegree ≤ N)
    (hM : ∀ n, (Q.coeff n).totalDegree ≤ M) (num : Option ι → R) (d : R) (hd : φ d ≠ 0) :
    φ (homogenizedCoeffPolyEval Q N M num d) = φ d ^ (M + N) *
      Q.eval₂ (aeval fun i => φ (num (some i)) / φ d).toRingHom (φ (num none) / φ d) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), homogenizedCoeffPolyEval, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_mul, map_mul, map_pow, map_pow, map_homogenized_eval φ M _ (hM n) _ d hd]
  simp only [Function.comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Nat.sub_add_cancel hn', pow_add (φ d) M, pow_add, Nat.add_sub_cancel, div_pow]
  field_simp

theorem coeff_total_degree_mul_le2 {p q : Polynomial (MvPolynomial ι k)} {a b : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (hq : ∀ n, (q.coeff n).totalDegree ≤ b) (n : ℕ) :
    ((p * q).coeff n).totalDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hp _) (hq _))

theorem coeff_total_degree_prod_le2 {α : Type} (s : Finset α) (f : α → Polynomial (MvPolynomial ι k)) (b : α → ℕ)
    (hf : ∀ j ∈ s, ∀ n, ((f j).coeff n).totalDegree ≤ b j) (n : ℕ) :
    ((∏ j ∈ s, f j).coeff n).totalDegree ≤ ∑ j ∈ s, b j := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact coeff_total_degree_mul_le2 (hf j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj')) n

theorem coeff_total_degree_mul_X_pow_le {p : Polynomial (MvPolynomial ι k)} {a : ℕ}
    (hp : ∀ n, (p.coeff n).totalDegree ≤ a) (m n : ℕ) : ((p * Polynomial.X ^ m).coeff n).totalDegree ≤ a := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact hp _
  · simp

theorem monic_mul_X_pow_nat_degree {Q : Polynomial (MvPolynomial ι k)} {N : ℕ} (hQ : Q.Monic) (hN : Q.natDegree ≤ N) :
    (Q * Polynomial.X ^ (N - Q.natDegree)).Monic ∧ (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
  refine ⟨hQ.mul (Polynomial.monic_X_pow _), ?_⟩
  rw [hQ.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow]
  omega

omit [Algebra k S] in
theorem eval2_monic_eq_pow_add_sum (f : MvPolynomial ι k →+* S) {Q : Polynomial (MvPolynomial ι k)} {N : ℕ}
    (hQ : Q.Monic) (hN : Q.natDegree = N) (x : S) :
    Q.eval₂ f x = x ^ N + ∑ j : Fin N, f (Q.coeff j) * x ^ (j : ℕ) := by
  rw [Polynomial.eval₂_eq_sum_range' f (n := N + 1) (by omega), Finset.sum_range_succ,
    Fin.sum_univ_eq_sum_range (fun j => f (Q.coeff j) * x ^ j)]
  have h1 : Q.coeff N = 1 := by rw [← hN]; exact hQ.coeff_natDegree
  rw [h1, map_one, one_mul, add_comm]
end Clear
end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.LogDerivIntegralRelations.isTangentSolution
