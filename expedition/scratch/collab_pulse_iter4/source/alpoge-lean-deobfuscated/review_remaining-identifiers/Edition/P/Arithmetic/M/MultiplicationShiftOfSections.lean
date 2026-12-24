/- Reading edition
Shows multiplying the n-th pluricanonical space by a nonzero function gives the (c+n)-th
space twisted by its divisor, and derives a multiplication shift step from degree axioms.
-/

import P.Arithmetic.H.HeightInequalityFramework
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Height

open Module
open scoped NNReal Classical

namespace MultiplicationShift

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

theorem map_mul_R_eq_shifted_R (hc : FunctionFieldInputs) (X : Frame Ω F) (c n : ℤ) {s : F} (hs0 : s ≠ 0) :
    (X.R n 0).map (LinearMap.mul Ω F s) = X.R (c + n) (-(principalDivisor Ω s + c • X.K)) := by
  have hM := hc.existence3
  have hI := hc.spaceMono
  have hds : ∀ P : Place5 Ω F, (principalDivisor Ω s + c • X.K) P = P.order3 s + c * X.K P := fun P => by
    simp [principal_divisor_apply2 hc.finiteSupport2 hs0]
  ext p
  simp only [Submodule.mem_map, LinearMap.mul_apply']
  unfold Frame.R
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [hI] at hq ⊢
    intro P
    have h1 := P.bounded_mul67 hM ((P.upperTail_iff_of_ne_zero hs0).2 le_rfl) (hq P)
    refine P.bounded_mono232 ?_ h1
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul]
    omega
  · intro hp
    refine ⟨p / s, ?_, mul_div_cancel₀ p hs0⟩
    rw [hI] at hp ⊢
    intro P
    by_cases hp0 : p = 0
    · simp [hp0, Place5.upperTail_zero2]
    have h1 := (P.upperTail_iff_of_ne_zero hp0).1 (hp P)
    refine (P.upperTail_iff_of_ne_zero (div_ne_zero hp0 hs0)).2 ?_
    rw [P.order_div9 hM hp0 hs0]
    simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul, hds,
      add_zero, add_mul] at h1 ⊢
    omega

end MultiplicationShift

open MultiplicationShift

theorem multiplication_shift_holds : SectionTwistStep := by
  intro hc ha hb hn L Ω F _ _ _ _ _ _ t ht hg C c hcSpec s hs hs0
  have hdl := ha.degree L Ω t ht F F F
  have hI := hc.spaceMono
  obtain ⟨E, hE⟩ : ∃ E : Divisor2 Ω F, E = principalDivisor Ω s + c • C.X.K := ⟨_, rfl⟩
  have hENonneg : (0 : Divisor2 Ω F) ≤ E := Finsupp.le_def.2 fun P => by
    have h1 := (hI Ω F _ s).1 hs P
    rw [P.upperTail_iff_of_ne_zero hs0] at h1
    simp only [hE, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, principal_divisor_apply2 hc.finiteSupport2 hs0,
      Finsupp.coe_zero, Pi.zero_apply, add_zero] at h1 ⊢
    omega
  have hDegData := hc.degreeAdd Ω F C.X
  have hEWeight : E.indexWeight = c * (2 * genus2 Ω F - 2) := by
    rw [hE, Divisor2.degree_add3, Divisor2.degree_zsmul, hc.gluingBound Ω F s hs0, hDegData, zero_add]
  refine ⟨E, hENonneg, hEWeight, fun n hn2 => ?_⟩
  obtain ⟨hSpaceSpec2, -, -, -, mulC⟩ := hb L Ω F t ht hg C c hcSpec
  obtain ⟨isNat_add, -, -, -, -⟩ := hb L Ω F t ht hg C n hn2
  obtain ⟨hbFirst, -, -, -, -⟩ := hb L Ω F t ht hg C (c + n) (by omega)
  have hDegShift := map_mul_R_eq_shifted_R hc C.X c n hs0
  rw [← hE] at hDegShift
  have hle : C.X.R (c + n) (-E) ≤ C.X.R (c + n) 0 :=
    riemann_roch_space_mono hI (Finsupp.le_def.2 fun P => by
      have := Finsupp.le_def.1 hENonneg P
      simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      omega)
  have ad_single_eq_structure_constant : HasGaloisOrthonormalBasis (C.ν (c + n)) ((C.X.R n 0).map (LinearMap.mul Ω F s)) := by
    rw [hDegShift]; exact hdl.sub _ _ _ hbFirst hle
  have bound : ∀ b : NormalizedPlace L t, ∀ v ∈ C.X.R c 0, ∀ q ∈ C.X.R n 0,
      C.ν (c + n) b (v * q) ≤ C.ν c b v * C.ν n b q := fun b v hWitness q hq => (mulC n hn2 b v hWitness q hq).1
  have pos : ∀ b : NormalizedPlace L t, 0 < C.ν c b s := fun b => by
    obtain ⟨r, e, hrEq, hRSpec⟩ := hSpaceSpec2.1 b
    rw [← hrEq] at hs
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hs
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact hs0 (by simp [h])
    rw [hRSpec a]
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (Finset.le_sup (Finset.mem_univ i))
  have hml := hdl.map_le (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F s) (C.X.R n 0) (fun b => C.ν c b s)
    isNat_add ad_single_eq_structure_constant pos (hdl.line (C.ν c) (C.X.R c 0) s hSpaceSpec2 hs hs0).1
    (fun b q hq => by rw [LinearMap.mul_apply']; exact bound b s hs q hq)
  have hKerInf : C.X.R n 0 ⊓ LinearMap.ker (LinearMap.mul Ω F s) = ⊥ := by
    rw [LinearMap.ker_eq_bot.2 (mul_right_injective₀ hs0), inf_bot_eq]
  rw [hKerInf, (hn L Ω t ht F (C.ν n) (C.X.R n 0) 0 isNat_add).1, hDegShift] at hml
  have hrk := hc.weightData Ω F ((c + n) • C.X.K + -E) (by
    rw [Divisor2.degree_add3, Divisor2.degree_zsmul, Divisor2.degree_neg2, hEWeight, hDegData]; nlinarith)
  rw [Divisor2.degree_add3, Divisor2.degree_zsmul, Divisor2.degree_neg2, hEWeight, hDegData] at hrk
  have hFinrankEq5 : (finrank Ω (C.X.R (c + n) (-E)) : ℝ) = (2 * n - 1) * (genus2 Ω F - 1) := by
    have h2 : ((finrank Ω (C.X.R (c + n) (-E)) : ℤ) : ℝ) = ((2 * n - 1) * (genus2 Ω F - 1) : ℤ) := by
      unfold Frame.R; rw [hrk]; ring_nf
    push_cast at h2
    exact h2
  refine ⟨?_, fun a hna => ?_⟩
  · unfold vanishingSpaceDegree vectorDegree
    rw [neg_zero, ← hFinrankEq5]
    linarith
  · have hsBound5 := (hn L Ω t ht F (C.ν c) (C.X.R c 0) 0 hSpaceSpec2).2.2.2 s hs hs0
    have hsub : (Ω ∙ s) ≤ C.X.R c 0 := (Submodule.span_singleton_le_iff_mem _ _).2 hs
    have hMulSpace : HasGaloisOrthonormalBasis (C.ν (c + n)) (Submodule.map₂ (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0)) := by
      rw [Submodule.map₂_span_singleton_eq_map]; exact ad_single_eq_structure_constant
    have hTensor := hdl.tensor (C.ν c) (C.ν n) (C.ν (c + n)) (LinearMap.mul Ω F) (Ω ∙ s) (C.X.R n 0) _ _
      (hdl.sub _ _ _ hSpaceSpec2 hsub) isNat_add hMulSpace
      (fun b v hWitness q hq => by rw [LinearMap.mul_apply']; exact bound b v (hsub hWitness) q hq) hsBound5 hna
    rwa [Submodule.map₂_span_singleton_eq_map, hDegShift, neg_add_eq_sub] at hTensor

end ArithmeticCore.ValuedFunctionFields.Height
