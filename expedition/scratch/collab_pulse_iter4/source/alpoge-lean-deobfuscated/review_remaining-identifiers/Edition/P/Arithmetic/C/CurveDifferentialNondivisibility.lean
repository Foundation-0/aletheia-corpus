/- Reading edition
Uses expansions in powers of Xᵖ modulo an irreducible curve and an obstruction to
polynomial differentiation to prove nondivisibility of a corrected differential
expression.
-/

import P.Arithmetic.W.WeightedCurveDifferentialStatements

noncomputable section
namespace ArithmeticCore.D
open Polynomial

section Derivation
variable {K : Type} [Field K]

private theorem coeff_coeffwise_derivative2 (u : K[X][X]) (n : ℕ) : (coeffwiseDerivative2 u).coeff n = derivative (u.coeff n) := by
  unfold coeffwiseDerivative2
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem coeffwise_derivative_add (u v : K[X][X]) : coeffwiseDerivative2 (u + v) = coeffwiseDerivative2 u + coeffwiseDerivative2 v := by
  ext1 n; simp only [coeff_coeffwise_derivative2, coeff_add, derivative_add]

private theorem coeffwise_derivative_neg (u : K[X][X]) : coeffwiseDerivative2 (-u) = -coeffwiseDerivative2 u := by
  ext1 n; simp only [coeff_coeffwise_derivative2, coeff_neg, derivative_neg]

private theorem coeffwise_derivative_mul (u v : K[X][X]) : coeffwiseDerivative2 (u * v) = coeffwiseDerivative2 u * v + u * coeffwiseDerivative2 v := by
  ext1 n
  simp only [coeff_coeffwise_derivative2, coeff_add, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem coeffwise_derivative_const (f : K[X]) : coeffwiseDerivative2 (C f) = C (derivative f) := by
  ext1 n; rw [coeff_coeffwise_derivative2, coeff_C, coeff_C]; split_ifs <;> simp

private theorem wronskian_bracket_add (G u v : K[X][X]) : jacobianDeterminant G (u + v) = jacobianDeterminant G u + jacobianDeterminant G v := by
  simp only [jacobianDeterminant, coeffwise_derivative_add, derivative_add]; ring

private theorem wronskian_bracket_sub (G u v : K[X][X]) : jacobianDeterminant G (u - v) = jacobianDeterminant G u - jacobianDeterminant G v := by
  simp only [jacobianDeterminant, sub_eq_add_neg, coeffwise_derivative_add, coeffwise_derivative_neg, derivative_add, derivative_neg]; ring

private theorem wronskian_bracket_zero (G : K[X][X]) : jacobianDeterminant G 0 = 0 := by
  have h := wronskian_bracket_add G 0 0
  rw [add_zero] at h
  linear_combination -h

private theorem wronskian_bracket_sum (G : K[X][X]) (s : Finset ℕ) (f : ℕ → K[X][X]) :
    jacobianDeterminant G (∑ i ∈ s, f i) = ∑ i ∈ s, jacobianDeterminant G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, wronskian_bracket_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, wronskian_bracket_add, ih]

private theorem wronskian_bracket_mul2 (G u v : K[X][X]) : jacobianDeterminant G (u * v) = jacobianDeterminant G u * v + u * jacobianDeterminant G v := by
  simp only [jacobianDeterminant, coeffwise_derivative_mul, derivative_mul]; ring

private theorem wronskian_bracket_self (G : K[X][X]) : jacobianDeterminant G G = 0 := by
  simp only [jacobianDeterminant]; ring

private theorem wronskian_bracket_const (G : K[X][X]) (f : K[X]) : jacobianDeterminant G (C f) = derivative G * C (derivative f) := by
  simp only [jacobianDeterminant, coeffwise_derivative_const, derivative_C, mul_zero, sub_zero]

private theorem wronskian_bracket_pow_succ2 (G u : K[X][X]) (k : ℕ) :
    jacobianDeterminant G (u ^ (k + 1)) = ((k + 1 : ℕ) : K[X][X]) * u ^ k * jacobianDeterminant G u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, wronskian_bracket_mul2, ih]; push_cast; ring

private theorem wronskian_bracket_pow_char (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : jacobianDeterminant G (u ^ p) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have h0 : ((k + 1 : ℕ) : K[X][X]) = 0 := by rw [← hk]; exact CharP.cast_eq_zero _ p
  rw [hk, wronskian_bracket_pow_succ2, h0, zero_mul, zero_mul]

private theorem dvd_wronskian_bracket_of_dvd2 (G w : K[X][X]) (h : G ∣ w) : G ∣ jacobianDeterminant G w := by
  obtain ⟨v, rfl⟩ := h
  rw [wronskian_bracket_mul2, wronskian_bracket_self, zero_mul, zero_add]
  exact dvd_mul_right G _

private theorem wronskian_bracket_const_mul_x_pow_char_mul (p : ℕ) [Fact p.Prime] [CharP K p] (G : K[X][X]) (f : K[X]) (i : ℕ) :
    jacobianDeterminant G (C f * X ^ (p * i)) = derivative G * C (derivative f) * X ^ (p * i) := by
  rw [wronskian_bracket_mul2, wronskian_bracket_const, show (X : K[X][X]) ^ (p * i) = (X ^ i) ^ p from pow_mul' _ _ _, wronskian_bracket_pow_char p]
  ring

end Derivation

private theorem derivative_ne_x_pow_pred_mul_pow_char {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (m : K[X]) (hm : m ≠ 0) (f : K[X]) : derivative f ≠ X ^ (p - 1) * m ^ p := by
  intro h
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have h1 := congrArg (fun q => q.coeff (p * m.natDegree + (p - 1))) h
  rw [coeff_derivative, mul_comm (X ^ (p - 1)), coeff_mul_X_pow, coeff_pow_mul_natDegree] at h1
  have hc : ((p * m.natDegree + (p - 1) : ℕ) : K) + 1 = 0 := by
    rw [← Nat.cast_succ]
    refine (CharP.cast_eq_zero_iff K p _).2 ⟨m.natDegree + 1, ?_⟩
    zify [hp1]; ring
  rw [hc, mul_zero] at h1
  exact pow_ne_zero p (leadingCoeff_ne_zero.2 hm) h1.symm

private theorem frobenius_basis_and_inverse_mod_irreducible {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (N : ℕ)
    (G : K[X][X]) (hMonic44 : G.Monic) (hIndexWeightEq : G.natDegree = N) (hirr : Irreducible G) (hN : 0 < N)
    (hg : derivative G ≠ 0) :
    (∀ u : K[X][X], ∃ h : K[X], h ≠ 0 ∧ ∃ f : ℕ → K[X],
      G ∣ C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) ∧
    (∀ f : ℕ → K[X], G ∣ ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i) → ∀ i < N, f i = 0) ∧
    (∀ R' : K[X][X], ¬ G ∣ R' → ∃ S : K[X][X], ∃ n : K[X], n ≠ 0 ∧ G ∣ R' * S - C n) := by
  classical
  let F := FractionRing K[X]
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective K[X] F) p
  have : ExpChar F p := ExpChar.prime (Fact.out : p.Prime)
  let φ : K[X] →+* F := algebraMap K[X] F
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] F
  let mappedG : F[X] := G.map φ
  have hMonic : mappedG.Monic := hMonic44.map φ
  have hNatDeg : mappedG.natDegree = N := by rw [hMonic44.natDegree_map]; exact hIndexWeightEq
  have hMappedGIrreducible : Irreducible mappedG := (hMonic44.irreducible_iff_irreducible_map_fraction_map (K := F)).1 hirr
  have : Fact (Irreducible mappedG) := ⟨hMappedGIrreducible⟩
  have hNeZero : mappedG ≠ 0 := hMonic.ne_zero
  let L := AdjoinRoot mappedG
  let ι : K[X][X] →+* L := (AdjoinRoot.mk mappedG).comp (mapRingHom φ)
  have hι : ∀ w, ι w = 0 ↔ G ∣ w := by
    intro w
    change AdjoinRoot.mk mappedG (w.map φ) = 0 ↔ _
    rw [AdjoinRoot.mk_eq_zero]
    exact map_dvd_map φ hφ hMonic44
  have hIotaC : ∀ h : K[X], ι (C h) = algebraMap F L (φ h) := by
    intro h
    change AdjoinRoot.mk mappedG ((C h).map φ) = _
    rw [map_C, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  have hIotaX : ι X = AdjoinRoot.root mappedG := by
    change AdjoinRoot.mk mappedG ((X : K[X][X]).map φ) = _
    rw [map_X, AdjoinRoot.mk_X]
  have hDerivNeZero : derivative mappedG ≠ 0 := by
    rw [derivative_map]; exact (Polynomial.map_ne_zero_iff hφ).2 hg
  have hsep : mappedG.Separable := (separable_iff_derivative_ne_zero hMappedGIrreducible).2 hDerivNeZero
  let s : L := AdjoinRoot.root mappedG
  have hMinpoly : minpoly F s = mappedG :=
    (minpoly.eq_of_irreducible_of_monic hMappedGIrreducible (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) hMonic).symm
  have hSep : IsSeparable F s := by unfold IsSeparable; rw [hMinpoly]; exact hsep
  have htop : IntermediateField.adjoin F {s ^ p} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F L hSep p]
    exact IntermediateField.adjoin_root_eq_top mappedG
  let pb := AdjoinRoot.powerBasis hNeZero
  have : FiniteDimensional F L := pb.finite
  have hfin : Module.finrank F L = N := by rw [pb.finrank, AdjoinRoot.powerBasis_dim, hNatDeg]
  have hIntPow : IsIntegral F (s ^ p) := IsIntegral.of_finite F _
  have hMinpolyPowDeg : (minpoly F (s ^ p)).natDegree = N := by
    rw [← IntermediateField.adjoin.finrank hIntPow, htop, IntermediateField.finrank_top', hfin]
  have hli : LinearIndependent F (fun i : Fin N => (s ^ p) ^ (i : ℕ)) := by
    have := linearIndependent_pow (K := F) (s ^ p)
    rw [hMinpolyPowDeg] at this; exact this
  have hcard : Fintype.card (Fin N) = Module.finrank F L := by rw [Fintype.card_fin, hfin]
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ∀ i, B i = (s ^ p) ^ (i : ℕ) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
  have hIotaPowSum : ∀ f : ℕ → K[X], ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) =
      ∑ i : Fin N, φ (f i) • (s ^ p) ^ (i : ℕ) := by
    intro f
    rw [map_sum, Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_mul, map_pow, hIotaC, hIotaX, Algebra.smul_def, pow_mul]
  have hExistsPolyRep : ∀ y : L, ∃ b : K[X], b ≠ 0 ∧ ∃ f : ℕ → K[X],
      algebraMap F L (φ b) * y = ι (∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
    intro y
    obtain ⟨⟨b, hb⟩, hint⟩ :=
      IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K[X]) (fun i : Fin N => B.repr y i)
    choose f hf using hint
    refine ⟨b, nonZeroDivisors.ne_zero hb, fun i => if h : i < N then f ⟨i, h⟩ else 0, ?_⟩
    rw [hIotaPowSum]
    conv_lhs => rw [← B.sum_repr y]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fin.is_lt, ↓reduceDIte, Fin.eta]
    rw [hf i, hB]
    simp only [Algebra.smul_def, map_mul, φ]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro u
    obtain ⟨b, hb, f, hf⟩ := hExistsPolyRep (ι u)
    refine ⟨b, hb, f, (hι _).1 ?_⟩
    rw [map_sub, map_mul, hIotaC, hf, sub_self]
  · intro f hf i hi
    rw [← hι, hIotaPowSum] at hf
    have := Fintype.linearIndependent_iff.1 hli _ hf ⟨i, hi⟩
    exact hφ (this.trans (map_zero φ).symm)
  · intro R' hR'
    have hIotaRNeZero : ι R' ≠ 0 := fun h => hR' ((hι _).1 h)
    obtain ⟨b, hb, f, hf⟩ := hExistsPolyRep (ι R')⁻¹
    refine ⟨∑ i ∈ Finset.range N, C (f i) * X ^ (p * i), b, hb, (hι _).1 ?_⟩
    rw [map_sub, map_mul, hIotaC, ← hf, mul_left_comm, mul_inv_cancel₀ hIotaRNeZero, mul_one, sub_self]

theorem differential_nondivisibility : differentialNondivisibility := by
  intro K _ _ p _ _ a N G b c Δ hA hp R R' hR' hIota
  have hpp : p.Prime := Fact.out
  have hNPos : 0 < N := by have := hA.N2; omega
  have hNLtP : N < p := by
    have h1 := hA.a1
    have h2 : N ≤ 12 * a * N ^ 2 := by
      calc N = 1 * 1 * N := by ring
        _ ≤ 12 * a * (N * N) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h1) (Nat.le_mul_of_pos_left N hNPos)
        _ = 12 * a * N ^ 2 := by ring
    omega
  have hg : derivative G ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff (N - 1)) h0
    simp only [coeff_derivative, coeff_zero] at h1
    have hN1 : N - 1 + 1 = N := by omega
    have hc : ((N - 1 : ℕ) : K[X]) + 1 = (N : K[X]) := by rw [← Nat.cast_succ]; exact congrArg Nat.cast hN1
    rw [hN1, hc, ← hA.deg, hA.monic.coeff_natDegree, one_mul, hA.deg] at h1
    have hdvd : p ∣ N := (CharP.cast_eq_zero_iff K[X] p N).1 h1
    exact absurd (Nat.le_of_dvd hNPos hdvd) (by omega)
  have hNotDvdDeriv : ¬ G ∣ derivative G := by
    intro h
    have := natDegree_le_of_dvd h hg
    have := natDegree_derivative_lt (p := G) (by rw [hA.deg]; omega)
    omega
  have hGPrime : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.1 hA.curvePolynomialIrreducible
  obtain ⟨hExistsPolyRep, hind, hinv⟩ := frobenius_basis_and_inverse_mod_irreducible p N G hA.monic hA.deg hA.curvePolynomialIrreducible hNPos hg
  obtain ⟨S, n, hn, hSn⟩ := hinv R' hR'
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hpp.two_le; omega⟩
  have hPredEq : p - 1 = k + 1 := by omega
  have hcast : ((k + 1 : ℕ) : K[X][X]) + 1 = 0 := by
    have h0 : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
    rw [hk] at h0; push_cast at h0 ⊢; linear_combination h0
  set u := R * R' ^ (p - 1) * S ^ p with hu
  have hdu : jacobianDeterminant G u = S ^ p * R' ^ k * (R' * jacobianDeterminant G R - R * jacobianDeterminant G R') := by
    rw [hu, hPredEq, wronskian_bracket_mul2, wronskian_bracket_pow_char p, wronskian_bracket_mul2, wronskian_bracket_pow_succ2]
    linear_combination (R * R' ^ k * jacobianDeterminant G R' * S ^ p) * hcast
  have hGDvd : G ∣ jacobianDeterminant G u - derivative G * htPos2 p * C n ^ p := by
    have e : jacobianDeterminant G u - derivative G * htPos2 p * C n ^ p =
        S ^ p * R' ^ k * (R' * jacobianDeterminant G R - R * jacobianDeterminant G R' - derivative G * htPos2 p * R' ^ 2) +
          derivative G * htPos2 p * ((R' * S) ^ p - C n ^ p) := by
      have hPowSplit : R' ^ p = R' ^ k * R' ^ 2 := by rw [hk, pow_add]
      rw [hdu, mul_pow, hPowSplit]; ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hIota _)
      (dvd_mul_of_dvd_right (dvd_trans hSn (sub_dvd_pow_sub_pow _ _ p)) _)
  obtain ⟨h, hh, f, hf⟩ := hExistsPolyRep u
  let f' : ℕ → K[X] := fun i => h ^ (p - 1) * f i
  have hGDvdScaledUSubSum : G ∣ C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) := by
    have e : C (h ^ p) * u - ∑ i ∈ Finset.range N, C (f' i) * X ^ (p * i) =
        C (h ^ (p - 1)) * (C h * u - ∑ i ∈ Finset.range N, C (f i) * X ^ (p * i)) := by
      have h1 : C (h ^ (p - 1)) * (C h * u) = C (h ^ p) * u := by
        rw [← mul_assoc, ← map_mul, ← pow_succ, Nat.sub_add_cancel hpp.pos]
      rw [mul_sub, Finset.mul_sum, h1]
      refine congrArg (C (h ^ p) * u - ·) (Finset.sum_congr rfl (fun i _ => ?_))
      simp only [f', map_mul]; ring
    rw [e]; exact dvd_mul_of_dvd_right hf _
  have hGDvdSum : G ∣ C (h ^ p) * jacobianDeterminant G u -
      ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) := by
    have hEvalZero : jacobianDeterminant G (C (h ^ p)) = 0 := by rw [map_pow]; exact wronskian_bracket_pow_char p G _
    have := dvd_wronskian_bracket_of_dvd2 G _ hGDvdScaledUSubSum
    rwa [wronskian_bracket_sub, wronskian_bracket_mul2, wronskian_bracket_sum, hEvalZero, zero_mul, zero_add,
      Finset.sum_congr rfl (fun i _ => wronskian_bracket_const_mul_x_pow_char_mul p G (f' i) i)] at this
  have hGDvdDerivativeMulDiff : G ∣ derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
      C (h ^ p * X ^ (p - 1) * n ^ p)) := by
    have e : derivative G * (∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) -
        C (h ^ p * X ^ (p - 1) * n ^ p)) =
        C (h ^ p) * (jacobianDeterminant G u - derivative G * htPos2 p * C n ^ p) -
          (C (h ^ p) * jacobianDeterminant G u - ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i)) := by
      have hs : ∑ i ∈ Finset.range N, derivative G * C (derivative (f' i)) * X ^ (p * i) =
          derivative G * ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [hs]; simp only [htPos2, map_mul, map_pow]; ring
    rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hGDvd _) hGDvdSum
  have hGDvdDiff := (hGPrime.dvd_or_dvd hGDvdDerivativeMulDiff).resolve_left hNotDvdDeriv
  obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  let e : ℕ → K[X] := fun i => if i = 0 then derivative (f' 0) - h ^ p * X ^ (p - 1) * n ^ p
    else derivative (f' i)
  have he : ∑ i ∈ Finset.range N, C (e i) * X ^ (p * i) =
      ∑ i ∈ Finset.range N, C (derivative (f' i)) * X ^ (p * i) - C (h ^ p * X ^ (p - 1) * n ^ p) := by
    rw [hM, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [e, ↓reduceIte, Nat.add_one_ne_zero, mul_zero, pow_zero, mul_one, map_sub]
    ring
  have h0 := hind e (he ▸ hGDvdDiff) 0 hNPos
  simp only [e, ↓reduceIte] at h0
  have hDerivFZero : derivative (f' 0) = X ^ (p - 1) * (h * n) ^ p := by
    rw [mul_pow]; linear_combination h0
  exact derivative_ne_x_pow_pred_mul_pow_char p (h * n) (mul_ne_zero hh hn) (f' 0) hDerivFZero

end ArithmeticCore.D
