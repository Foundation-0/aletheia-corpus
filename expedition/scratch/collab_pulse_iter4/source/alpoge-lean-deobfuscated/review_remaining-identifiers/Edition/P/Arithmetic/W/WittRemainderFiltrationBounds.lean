/- Reading edition
Bounds the filtration levels of a Witt quotient numerator and of remainder values obtained
from bounded polynomial data with monic defining polynomials.
-/

module
public import P.Arithmetic.W.WittPolynomialRemainderEvaluation
public import P.Arithmetic.W.WittAndBivariateFiltrations

@[expose] public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration
open Polynomial WittTwo
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [CharP T p] {Φ : RingBifiltration T} {d : ℕ}

theorem wittQuotientNumerator_mem {G num den : (WittTwo p T)[X][Y]} (hG : (Φ.Estimates7 p).isBoundedBivariate d G)
    (hnum : (Φ.Estimates7 p).isBoundedBivariate d num) (hden : (Φ.Estimates7 p).isBoundedBivariate d den) :
    wittQuotientNumerator G num den ∈ (Φ.bivariateFiltration d).F (3 * p * (d * (d + 1) ^ 2)) 1 := by
  have hReduceSpec2 : ∀ {Q : (WittTwo p T)[X][Y]}, (Φ.Estimates7 p).isBoundedBivariate d Q →
      reduceCoeffs2 Q ^ p ∈ (Φ.bivariateFiltration d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.bivariateFiltration d).mem_of_le3 ((Φ.bivariateFiltration d).pow_mem_scaled_span h.reduceCoeffs2.mem_bivariateFiltration p) le_rfl (by simp)
  have hReduceSpec : ∀ {Q : (WittTwo p T)[X][Y]}, (Φ.Estimates7 p).isBoundedBivariate d Q →
      derivative (reduceCoeffs2 Q) ^ p ∈ (Φ.bivariateFiltration d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.bivariateFiltration d).mem_of_le3 ((Φ.bivariateFiltration d).pow_mem_scaled_span (RingBifiltration.derivative_mem_bivariateFiltration h.reduceCoeffs2.mem_bivariateFiltration) p) le_rfl
      (by simp)
  have hReduceSpec3 : ∀ {Q : (WittTwo p T)[X][Y]}, (Φ.Estimates7 p).isBoundedBivariate d Q →
      wittDerivativeBracket G Q ∈ (Φ.bivariateFiltration d).F (2 * p * (d * (d + 1) ^ 2)) 1 := fun h => by
    unfold wittDerivativeBracket
    refine sub_mem ?_ ?_
    · exact (Φ.bivariateFiltration d).mem_of_le3 ((Φ.bivariateFiltration d).mul_mem (hReduceSpec hG) (RingBifiltration.secondCoeff_mem_filtration h.mem_bivariateFiltration))
        (le_of_eq (by ring)) le_rfl
    · exact (Φ.bivariateFiltration d).mem_of_le3 ((Φ.bivariateFiltration d).mul_mem (hReduceSpec h) (RingBifiltration.secondCoeff_mem_filtration hG.mem_bivariateFiltration))
        (le_of_eq (by ring)) le_rfl
  unfold wittQuotientNumerator
  refine sub_mem ?_ ?_
  · exact (Φ.bivariateFiltration d).mem_of_le3 ((Φ.bivariateFiltration d).mul_mem (hReduceSpec3 hnum) (hReduceSpec2 hden)) (le_of_eq (by ring)) le_rfl
  · exact (Φ.bivariateFiltration d).mem_of_le3 ((Φ.bivariateFiltration d).mul_mem (hReduceSpec3 hden) (hReduceSpec2 hnum)) (le_of_eq (by ring)) le_rfl

structure WittRemainderData.isBoundedBivariate (D : WittRemainderData p T) (Φ : RingBifiltration T) (d : ℕ) : Prop where
  G : (Φ.Estimates7 p).isBoundedBivariate d D.G
  num : (Φ.Estimates7 p).isBoundedBivariate d D.num
  den : (Φ.Estimates7 p).isBoundedBivariate d D.den
  n : Φ.isBoundedBivariate d (C D.n)
  m : Φ.isBoundedBivariate d (C D.m)
  a : Φ.isBoundedBivariate d (C D.a)
  U : Φ.isBoundedBivariate d D.U

theorem WittRemainderData.value_mem_filtration {D : WittRemainderData p T} (hD : D.isBoundedBivariate Φ d) (hG : D.G.Monic) (hm : D.m.Monic) {c : ℤ}
    {B : T[X][Y]} (hB : B ∈ (Φ.bivariateFiltration d).F c 0) (r : ℕ) :
    D.value2 B r ∈ Φ.F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hCastLe : ((2 * p - r : ℕ) : ℤ) ≤ 2 * p := by omega
  have hReduce := hD.G.reduceCoeffs2
  have hC : (C (D.a ^ (3 * p) * D.n ^ (2 * p - r)) : T[X][Y]) = C D.a ^ (3 * p) * C D.n ^ (2 * p - r) := by
    rw [map_mul, map_pow, map_pow]
  have hM : D.scaledWittRemainderNumerator B r * derivative (reduceCoeffs2 D.G) ∈ (Φ.bivariateFiltration d).F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
    have h := (Φ.bivariateFiltration d).mul_mem ((Φ.bivariateFiltration d).mul_mem ((Φ.bivariateFiltration d).mul_mem
      ((Φ.bivariateFiltration d).mul_mem hB (wittQuotientNumerator_mem hD.G hD.num hD.den)) ((Φ.bivariateFiltration d).pow_mem_scaled_span hD.U.mem_bivariateFiltration p))
      ((Φ.bivariateFiltration d).mul_mem ((Φ.bivariateFiltration d).pow_mem_scaled_span hD.a.mem_bivariateFiltration (3 * p))
        ((Φ.bivariateFiltration d).pow_mem_scaled_span hD.n.mem_bivariateFiltration (2 * p - r)))) (RingBifiltration.derivative_mem_bivariateFiltration hReduce.mem_bivariateFiltration)
    rw [WittRemainderData.scaledWittRemainderNumerator, hC]
    refine (Φ.bivariateFiltration d).mem_of_le3 h ?_ (by simp)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hCastLe hD0, mul_le_mul_of_nonneg_right hp hD0]
  have hMemFamily := hReduce.modByMonic_mem_bivariateFiltration (reduce_coeffs_monic hG) hM
  have hCoeffMem := (Φ.Estimates6 d).coeff_mem_of_mem_weightedPolynomial hMemFamily ((reduceCoeffs2 D.G).natDegree - 1)
  obtain ⟨-, hMemF2⟩ := hD.m
  have hMemF : D.m ∈ (Φ.Estimates6 d).F (d * D.m.natDegree) 0 :=
    Φ.monic_mem_of_lower_coeff_bounds d hm fun i _ => by simpa using (hMemF2 0).2 i
  have hmp : D.m ^ p ∈ (Φ.Estimates6 d).F (d * (D.m ^ p).natDegree) 0 := by
    rw [hm.natDegree_pow]
    exact (Φ.Estimates6 d).mem_of_le3 ((Φ.Estimates6 d).pow_mem_scaled_span hMemF p) (le_of_eq (by push_cast; ring)) (by simp)
  exact Φ.coeff_mem_of_mem_weightedPolynomial (Φ.modByMonic_mem_filtration (hm.pow p) hmp hCoeffMem) _

end ArithmeticCore.FrobeniusProjectiveFiltration
