/- Reading edition
Uses twisted power series and reduction modulo a cyclotomic ideal to express the prime
Hecke polynomial correction as a prime multiple of an integral polynomial.
-/

module
public import P.AdditionalResults.L.LargeGaloisImageFramework
public import P.AdditionalResults.P.PrimeDiagonalModularPolynomialCongruence
public import P.AdditionalResults.I.InvariantPolynomialsInJ

@[expose] public section

open UpperHalfPlane Polynomial ModularForm ModularInvariant ArithmeticResults
open scoped MatrixGroups

namespace LargeGaloisImages.G
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {l : ℕ}

def auxiliaryPolynomial (l : ℕ) (x y z : R) (w : ℕ → R) : R[X] :=
  (C (x ^ (l * l - 1)) * X - C z) * ∏ b ∈ Finset.range l, (X - C (w b)) -
    (C (x ^ (l * l - 1)) * X - C (y ^ l)) * (X ^ l - C y)

theorem map_tensor_coeff (φ : R →+* S) (x y z : R) (w : ℕ → R) (k : ℕ) :
    φ ((auxiliaryPolynomial l x y z w).coeff k) = (auxiliaryPolynomial l (φ x) (φ y) (φ z) fun b ↦ φ (w b)).coeff k := by
  rw [← coeff_map]
  simp [auxiliaryPolynomial, Polynomial.map_prod]

theorem auxiliaryPolynomial_expand_eq_zero_mod_prime (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    auxiliaryPolynomial l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  have : CharP (PowerSeries (ZMod l)) l :=
    charP_of_injective_algebraMap (algebraMap (ZMod l) (PowerSeries (ZMod l))).injective l
  unfold auxiliaryPolynomial
  rw [Finset.prod_const, Finset.card_range, sub_pow_char, ← C_pow, frob, frob, sub_self]

def heckeCorrectionSeries (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) : PowerSeries R :=
  (auxiliaryPolynomial l PowerSeries.X (PowerSeries.expand l hl.ne_zero (intCoeffSeries R c))
    (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (intCoeffSeries R c)))
    (fun b ↦ twistedCoeffSeries c ζ l b)).coeff k

theorem map_heckeCorrectionSeries (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) (φ : R →+* S) :
    PowerSeries.map φ (heckeCorrectionSeries hl c ζ k) = heckeCorrectionSeries hl c (φ ζ) k := by
  simp only [heckeCorrectionSeries, map_tensor_coeff, PowerSeries.map_expand, PowerSeries.map_X, map_intCoeffSeries, map_twistedCoeffSeries]

theorem correction_coeff_mem_one_sub_zeta (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (k n : ℕ) :
    PowerSeries.coeff n (heckeCorrectionSeries hl c ζ k) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have hPiZeta : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have hlZero : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, hPiZeta] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr hlZero
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h0 : heckeCorrectionSeries hl c (1 : ZMod l) k = 0 := by
    simp only [heckeCorrectionSeries, twistedCoeffSeries_one, auxiliaryPolynomial_expand_eq_zero_mod_prime hl, coeff_zero]
  rw [map_heckeCorrectionSeries, hPiZeta, ← map_one ι, ← map_heckeCorrectionSeries, h0, map_zero, map_zero]

theorem correction_constant_coeff_eq_zero (hl : l.Prime) {c : ℕ → ℤ} (h0 : c 0 = 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l) (k : ℕ) :
    PowerSeries.coeff 0 (heckeCorrectionSeries hl c ζ k) = 0 := by
  have h1 : IsPrimitiveRoot (ζ ^ (l - 1)) l := by
    refine hζ.pow_of_coprime _ ?_
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
    simp
  have h2 := X_pow_sub_C_eq_prod h1 hl.pos (one_pow l)
  have e (f : PowerSeries ℂ) : PowerSeries.constantCoeff (PowerSeries.expand l hl.ne_zero f) =
      PowerSeries.constantCoeff f := by
    simp
  have hIndexJ : PowerSeries.constantCoeff (intCoeffSeries ℂ c) = 1 := by
    simp [intCoeffSeries, h0]
  have hW (b : ℕ) : PowerSeries.constantCoeff (twistedCoeffSeries c ζ l b) = (ζ ^ (l - 1)) ^ b * 1 := by
    simp [twistedCoeffSeries, h0, ← pow_mul, mul_comm]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, heckeCorrectionSeries, map_tensor_coeff]
  simp only [e, hIndexJ, hW, auxiliaryPolynomial, ← h2, one_pow, sub_self, coeff_zero]

def modularPolyError (l : ℕ) (τ : ℍ) : ℂ[X] :=
  modularPoly l τ - (X - C (jInvariant τ ^ l)) * (X ^ l - C (jInvariant τ))

theorem hasSum_heckeCorrectionSeries (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * jInvariant τ)) (τ : ℍ) (k : ℕ) :
    ∃ h, HasSum (fun n ↦ PowerSeries.coeff n (heckeCorrectionSeries hl c (Complex.exp (2 * Real.pi * Complex.I / l)) k) *
          Function.Periodic.qParam l τ ^ n) h ∧ h * Function.Periodic.qParam l τ ^ k =
      Function.Periodic.qParam l τ ^ (l * l + l) * (modularPolyError l τ).coeff k := by
  have hlNe := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l hlNe
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with hTDef
  have hlCastNe : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hlNe
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have hIndexJ : intCoeffSeries ℂ c ∈ unitDiskSeries := mem_unitDiskSeries_of_q_summable fun τ ↦ (hc τ).summable
  have hE := expand_mem_unitDiskSeries hlNe hIndexJ
  have hPowMem := expand_mem_unitDiskSeries hlNe hE
  have hW (b : ℕ) : twistedCoeffSeries c ζ l b ∈ unitDiskSeries :=
    mem_unitDiskSeries_of_coeff_le hIndexJ fun n ↦ by
      simp [twistedCoeffSeries, intCoeffSeries, hprim.norm'_eq_one hlNe]
  let correctionSeriesInUnitDisk : unitDiskSeries := (auxiliaryPolynomial l ⟨_, X_mem_unitDiskSeries⟩ ⟨_, hE⟩ ⟨_, hPowMem⟩
    fun b ↦ ⟨_, hW b⟩).coeff k
  have hSubtype := map_tensor_coeff (l := l) unitDiskSeries.subtype ⟨_, X_mem_unitDiskSeries⟩
    ⟨_, hE⟩ ⟨_, hPowMem⟩ (fun b ↦ ⟨_, hW b⟩) k
  simp only [Subring.subtype_apply] at hSubtype
  refine ⟨unitDiskEval T hT correctionSeriesInUnitDisk, by rw [heckeCorrectionSeries, ← hSubtype]; exact hasSum_unitDiskEval hT correctionSeriesInUnitDisk, ?_⟩
  have hTopMem : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ heckeReps l :=
    mem_heckeReps_iff.mpr ⟨mul_one l, hlNe, zero_lt_one⟩
  have hBottomMem {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ heckeReps l :=
    mem_heckeReps_iff.mpr ⟨one_mul l, hlNe, hb⟩
  have hQParam : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [hTDef, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hQParamTop : Function.Periodic.qParam 1 (heckeAct (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [hTDef, Function.Periodic.qParam, coe_heckeAct hTopMem, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have hQParamBot (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (heckeAct (1, b, l) τ) = ζ ^ b * T := by
    simp only [hTDef, ζ, Function.Periodic.qParam, coe_heckeAct (hBottomMem hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hEvalX : unitDiskEval T hT ⟨_, X_mem_unitDiskSeries⟩ = T :=
    (hasSum_unitDiskEval hT _).unique hasSum_X
  have hEvalE : unitDiskEval T hT ⟨_, hE⟩ = T ^ l * jInvariant τ :=
    (hasSum_unitDiskEval hT _).unique <| hasSum_expand hlNe <| by
      simpa [intCoeffSeries, hQParam] using hc τ
  have hEvalTop : unitDiskEval T hT ⟨_, hPowMem⟩ = (T ^ l) ^ l * jInvariant (heckeAct (l, 0, 1) τ) :=
    (hasSum_unitDiskEval hT _).unique <| hasSum_expand hlNe <| hasSum_expand hlNe <| by
      simpa [intCoeffSeries, hQParamTop] using hc (heckeAct (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have hEvalBot (b : ℕ) (hb : b < m + 1) :
      unitDiskEval T hT ⟨_, hW b⟩ = T * jInvariant (heckeAct (1, b, m + 1) τ) := by
    refine (hasSum_unitDiskEval hT _).unique ?_
    have := (hc (heckeAct (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [hQParamBot b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [twistedCoeffSeries, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * jInvariant (heckeAct (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * jInvariant (heckeAct (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [map_tensor_coeff, hEvalX, hEvalE, hEvalTop, ← comp_C_mul_X_coeff, ← coeff_C_mul]
  refine congrArg (fun P : ℂ[X] ↦ P.coeff k) (Polynomial.funext fun z ↦ ?_)
  have e : (m + 1) * (m + 1) - 1 = m * (m + 2) := by
    rw [show (m + 1) * (m + 1) = m * (m + 2) + 1 by ring, Nat.add_sub_cancel]
  simp only [auxiliaryPolynomial, modularPolyError, modularPoly, eval_comp, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod, e]
  rw [prod_prime_representatives hl]
  have hProdEq : ∏ b ∈ Finset.range (m + 1), (T * z - unitDiskEval T hT ⟨_, hW b⟩) =
      T ^ (m + 1) * ∏ b ∈ Finset.range (m + 1), (z - jInvariant (heckeAct (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1), T * (z - jInvariant (heckeAct (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [hEvalBot b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hProdEq]
  ring

theorem exists_coeff_modularPolyError (hl : l.Prime) {k : ℕ} (hk : k ≤ l) : ∃ e : ℕ → ℤ, (k = l → e l = 0) ∧
    ∀ τ, (modularPolyError l τ).coeff k = l * ∑ i ∈ Finset.range (l + 1), (e i : ℂ) * jInvariant τ ^ i := by
  obtain ⟨c, c0, -, hc⟩ := exists_integral_q_times_j_expansion
  have hprim := Complex.isPrimitiveRoot_exp l hl.ne_zero
  let ζ : integralClosure ℤ ℂ := ⟨_, hprim.isIntegral hl.pos⟩
  let D : ℤ[X] := modularCoeffPoly l k - ((X - C (X ^ l)) * (X ^ l - C X) : ℤ[X][X]).coeff k
  have hD (τ : ℍ) : (modularPolyError l τ).coeff k = (D.map (Int.castRingHom ℂ)).eval (jInvariant τ) := by
    simp only [modularPolyError, D, coeff_sub, Polynomial.map_sub, eval_sub, modular_coeff_eq_eval]
    congr 1
    rw [eval_map, ← coe_eval₂RingHom, ← coeff_map]
    simp
  have hTwoLe := hl.two_le
  have hLSqPos : 0 < l * l := by positivity
  obtain ⟨a, ha⟩ : ∃ a, l * l + l = a + 1 + k := ⟨l * l + l - 1 - k, by omega⟩
  have hE : HasQExpansionWithPole l a (fun n ↦ PowerSeries.coeff (n + 1) (heckeCorrectionSeries hl c ζ k))
      fun τ ↦ (modularPolyError l τ).coeff k := by
    intro τ
    obtain ⟨h, h1, h2⟩ := hasSum_heckeCorrectionSeries hl hc τ k
    have hT : Function.Periodic.qParam l τ ≠ 0 := Complex.exp_ne_zero _
    set T := Function.Periodic.qParam l τ
    have h3 := ((hasSum_nat_add_iff' 1).2 h1).div_const T
    rw [Finset.sum_range_one, correction_constant_coeff_eq_zero hl c0 hprim] at h3
    convert h3 using 1
    · funext n
      rw [← PowerSeries.coeff_map, map_heckeCorrectionSeries, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hT]
      rfl
    · rw [ha, pow_add, mul_right_comm] at h2
      rw [mul_right_cancel₀ (pow_ne_zero k hT) h2]
      field_simp
      ring
  obtain ⟨P, hPDegLe, hPCoeffMem, hPInv⟩ := exists_polynomial_in_j_of_invariant (Ideal.span {1 - ζ}) hl.pos
    (fun γ τ ↦ by simp only [hD, jInvariant_smul]) (fun n ↦ correction_coeff_mem_one_sub_zeta hl c rfl k _) hE
  have hP : D.map (Int.castRingHom ℂ) = P.map (algebraMap _ ℂ) :=
    eq_of_eval_j_eq fun τ ↦ by rw [← hD, hPInv, eval_map_algebraMap]
  have hc' (i : ℕ) : ((D.coeff i : ℤ) : integralClosure ℤ ℂ) = P.coeff i := Subtype.ext <| by
    simpa using congrArg (coeff · i) hP
  have hdvd (i : ℕ) : (l : ℤ) ∣ D.coeff i := prime_dvd_of_mem_span_one_sub_zeta hl (ζ := ζ) rfl (hc' i ▸ hPCoeffMem i)
  choose e he using hdvd
  refine ⟨e, fun h ↦ ?_, fun τ ↦ ?_⟩
  · have : P.natDegree < l := hPDegLe.trans_lt (Nat.div_lt_of_lt_mul (by omega))
    have h1 := hc' l
    rw [coeff_eq_zero_of_natDegree_lt this, he, Int.cast_eq_zero] at h1
    simpa [hl.ne_zero] using h1
  · have : P.natDegree < l + 1 := hPDegLe.trans_lt (Nat.div_lt_of_lt_mul (by rw [mul_add]; omega))
    rw [hPInv, aeval_eq_sum_range' this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hc', he, Algebra.smul_def]
    simp [mul_assoc]

theorem prod_heckeAction_eq_representatives (hl : l.Prime) (g : ℍ → ℂ) (τ : ℍ) :
    ∏ B, g (heckeAction l B τ) = ∏ x ∈ heckeReps l, g (heckeAct x τ) := by
  rw [prod_prime_representatives hl, Fintype.prod_option, Finset.prod_range]
  simp [heckeAction, heckeAct]

theorem heckeCorrection_natDegree_lt (hl : l.Prime) (τ : ℍ) : (modularPolyError l τ).natDegree < l + 1 := by
  have hc : (heckeReps l).card = l + 1 := by
    have := prod_prime_representatives hl fun _ ↦ 2
    rw [Finset.prod_const, Finset.prod_const, Finset.card_range, ← pow_succ'] at this
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)
  have m1 := modularPoly_monic l τ
  have hMonicProd := (monic_X_sub_C (jInvariant τ ^ l)).mul (monic_X_pow_sub_C (jInvariant τ) hl.ne_zero)
  have d1 : (modularPoly l τ).degree = (l + 1 : ℕ) := by
    rw [degree_eq_natDegree m1.ne_zero, natDegree_modularPoly, hc]
  have := degree_sub_lt_left (q := (X - C (jInvariant τ ^ l)) * (X ^ l - C (jInvariant τ)))
    (by rw [d1, degree_mul, degree_X_sub_C, degree_X_pow_sub_C hl.pos]; push_cast; rw [add_comm]) m1.ne_zero
    (by rw [m1, hMonicProd])
  rw [d1] at this
  by_cases h : modularPolyError l τ = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 this

theorem modularPolynomialCongruence : ModularPolynomialCongruence := by
  intro l hl
  choose! e e1 e2 using fun k (hk : k ≤ l) ↦ exists_coeff_modularPolyError hl hk
  let Ψ : MvPolynomial (Fin 2) ℤ := ∑ k ∈ Finset.range (l + 1), ∑ i ∈ Finset.range (l + 1),
    MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 k) (e k i)
  have hs : ∀ m ∈ Ψ.support, m 0 ≤ l ∧ m 1 ≤ l ∧ m 0 + m 1 < 2 * l := by
    intro m hm
    obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [MvPolynomial.support_monomial] at hm
    split_ifs at hm with h
    · simp at hm
    rw [Finset.mem_singleton] at hm
    rw [Finset.mem_range] at hk hi
    have : ¬(k = l ∧ i = l) := by
      rintro ⟨rfl, rfl⟩
      exact h (e1 _ le_rfl rfl)
    subst hm
    simp
    omega
  refine ⟨Ψ, fun k ↦ MvPolynomial.degreeOf_le_iff.2 fun m hm ↦ ?_, ?_, fun τ z ↦ ?_⟩
  · fin_cases k
    exacts [(hs m hm).1, (hs m hm).2.1]
  · rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by simpa using hl.pos)]
    intro m hm
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
    exact (hs m hm).2.2
  · have h := eval_eq_sum_range' (heckeCorrection_natDegree_lt hl τ) z
    rw [prod_heckeAction_eq_representatives hl fun t ↦ z - modularJ t]
    simp only [modularPolyError, modularPoly, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod] at h
    rw [sub_eq_iff_eq_add'] at h
    refine h.trans ?_
    congr 1
    simp only [Ψ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := e2 k (by simpa [Nat.lt_succ_iff] using hk) τ
    simp only [modularPolyError, modularPoly] at this
    rw [this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [mul_assoc, modularJ, jInvariant]

end
end LargeGaloisImages.G
