/- Reading edition
Defines tangent vectors via the inverse Jacobian of a polynomial system with nonvanishing
determinant, proves they are tangent, and bounds the algebraic size of the resulting frame
minors.
-/

module
public import P.Arithmetic.F.FieldForwardStepCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
open MvPolynomial
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field
open Fintype (card)

namespace ImplicitTangentFrameStep

theorem alg_of_size_mono2 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : AlgOfSize2 g y x)
    (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hHMonic, ⟨hDegLe, hsum⟩, hEval⟩ := h
  exact ⟨H, hHMonic, ⟨hDegLe.trans hg, hsum.trans (Nat.pow_le_pow_right two_pos hg)⟩, hEval⟩

theorem self_le_growth10 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) :=
    (Nat.lt_of_lt_of_le (by omega) (Nat.lt_pow_self (by omega : 1 < b + 2)))
  exact (h1.trans_le (hG.2 b)).le

theorem double_le_fifth_iterate {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : G (G b) ≤ G^[5] b := by
  have hm : Monotone G^[2] := hG.1.iterate 2
  have h3 : b ≤ G^[3] b := by
    have h := self_le_growth10 hG b
    have h' := self_le_growth10 hG (G b)
    have h'' := self_le_growth10 hG (G (G b))
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
    omega
  have h := hm h3
  rw [← Function.iterate_add_apply] at h
  simpa using h

def implicitTangentVector {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (s : σ) : σ ⊕ ν → K :=
  Sum.elim (fun t => if s = t then 1 else 0)
    (-((Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)))⁻¹.mulVec fun i => aeval x (pderiv (.inl s) (ρ i))))

theorem isTangent_implicitTangentVector {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K) (h0 : ∀ i, aeval x (ρ i) = 0)
    (hDetNeZero33 : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0) :
    IsTangentData ρ x (implicitTangentVector ρ x) := by
  refine ⟨h0, hDetNeZero33, fun s t => rfl, fun s i => ?_⟩
  set M : Matrix ν ν K := Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) with hM
  set b : ν → K := fun i => aeval x (pderiv (.inl s) (ρ i)) with hb
  have hinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hDetNeZero33)
  have hMulVecNeg : M.mulVec (-(M⁻¹.mulVec b)) = -b := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hi := congrFun hMulVecNeg i
  simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, Matrix.of_apply] at hi
  rw [Fintype.sum_sum_type]
  simp only [implicitTangentVector, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∑ j, (-(M⁻¹.mulVec b)) j * aeval x (pderiv (.inr j) (ρ i)) = -b i := by
    rw [← hi]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [this, hb]; ring

end ImplicitTangentFrameStep

open ImplicitTangentFrameStep in
theorem tangent_frame_size_bounds : BoundedTangentAndLogMinors := by
  intro G hG hL hT g σ ν _ _ _ _ ρ S X c' x' hcard hρ hS h0 hDetNeZero33
  let E : IndependentParameterField := { K := X.K, τ := S.U ⊕ S.T, y := S.restrictedCoordinates c' (x' ∘ .inl), indep := hS.indep }
  have hCond := isTangent_implicitTangentVector ρ x' h0 hDetNeZero33
  obtain ⟨-, hq, hTSpec⟩ := hT g σ ν X.K ρ x' _ hcard hρ hCond
  have hx : ∀ l, AlgOfSize2 (G g) E.y (x' l) := hS.size.2.1
  have hR := fun z (h : QuotOfSize2 (G g) x' z) => (hL.2.1 E (G g) (σ ⊕ ν)).1 x' z hx h
  refine ⟨implicitTangentVector ρ x', hCond, fun s l => ?_, fun I => ?_⟩
  · exact alg_of_size_mono2 (hR _ (hq s l)) (double_le_fifth_iterate hG g)
  · exact alg_of_size_mono2 (hR _ (hTSpec I)) (double_le_fifth_iterate hG g)

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
