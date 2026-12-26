/- Reading edition
Builds a ring homomorphism from ternary forms to germs of rational functions by
specialization and shows linear independence of forms persists eventually after
specialization.
-/

import P.AdditionalResults.S.SpecializedDynamicsOnProjectiveLine
import P.AdditionalResults.S.SumZeroDegreeBoundOnRationalFunctions
import P.AdditionalResults.S.SubfieldOfSlowDegreeGrowthGerms
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.TraceForms.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 SpecializationProperty)
open scoped Classical
open ArithmeticBackground (indexWeight IndexSet)
variable {δ : ℕ} (S : DescentSequence δ)
def ev (j : ℤ) (A : ArithmeticCompatibleForms S.LimitAlgebraicClosure 2) (n : ℕ) : Φ := aeval basePoint (bind₁ (S.ι n j) (S.specializePoly n A))
theorem castIntegral_ev_C (j : ℤ) (c : S.LimitAlgebraicClosure) : germRingHom4 Φ (ev S j (C c)) = germRingHom4 Φ fun n => algebraMap Qbar Φ (germRep (c : Q) n) :=
  Germ.coe_eq.2 ((S.specialize_C2 (τ := Fin 3) c).mono fun n h => by rw [ev, h, bind₁_C_right, aeval_C])
def evalGermHom (j : ℤ) : ArithmeticCompatibleForms S.LimitAlgebraicClosure 2 →+* Germ hyperfilterNat Φ := RingHom.mk' ⟨⟨fun A => germRingHom4 Φ (ev S j A), (castIntegral_ev_C S j 1).trans (Germ.coe_eq.2
    ((eventually_out_one (K := Qbar)).mono fun _ h => (congrArg _ h).trans (map_one _)))⟩, fun A B => Germ.coe_eq.2
      ((S.eventually_specialize_mul A B).mono fun n h => by rw [ev, h, map_mul, map_mul]; rfl)⟩
  fun A B => Germ.coe_eq.2 ((S.specialize_add2 A B).mono fun n h => by rw [ev, h, map_add, map_add]; rfl)
theorem eventually_homogeneous_eq_zero_of_aeval_bind (ratio_mem_adjoin : CurveParamFacts) {f} (hf : S.isLimitMap f) (u : S.TendsToInfinity) (j : ℤ) (d : ℕ) : ∀ᶠ n in hyperfilterNat, ∀ G : ArithmeticCompatibleForms Qbar 2, G.IsHomogeneous d →
    aeval basePoint (bind₁ (S.ι n j) G) = 0 → G = 0 := (hundred_le_lam S hf u j (d + 1)).mono fun n l G h z => by_contra fun n0 => by
  have := totalDegree_le_of_dvd_of_isDomain (((ratio_mem_adjoin Qbar _ _ _ (S.prob n j)).1 G (CoordDual.of_homogeneous_ne_zero h n0).1).1
    (eq_zero_of_aeval_basePoint (h.aeval _ (S.prob n j).hom.1) z)) n0
  rw [h.totalDegree n0, (S.prob n j).hom.2.totalDegree (S.prob n j).prime.ne_zero] at this
  omega
theorem eventually_linearIndependent_specialize {r : ℕ} {A : Fin r → ArithmeticCompatibleForms S.LimitAlgebraicClosure 2} (h : LinearIndependent S.LimitAlgebraicClosure A) :
    ∀ᶠ n in hyperfilterNat, ∀ c : Fin r → Qbar, ∑ i, C (c i) * S.specializePoly n (A i) = 0 → c = 0 := eventually_forall_of_forall_seq fun c => by
  by_cases z : ∀ᶠ n in hyperfilterNat, ∑ i, C (c n i) * S.specializePoly n (A i) = 0
  swap
  · exact (eventually_not_of_not z).mono fun _ a b => (a b).elim
  suffices ∀ i, germRingHom4 Qbar (fun n => c n i) = 0 from
    (eventually_all.2 fun i => Germ.coe_eq.1 (this i)).mono fun n a _ => funext a
  refine fun i => by_contra fun n0 => ?_
  obtain ⟨φ, -, f1, f2, -⟩ := exists_coeff_descent_separating (σ := Fin 3) (algebraMap S.LimitAlgebraicClosure Q) n0
  refine f1 (Fintype.linearIndependent_iff.1 h (fun i => φ (germRingHom4 Qbar fun n => c n i)) (MvPolynomial.ext _ _ fun α => ?_) i)
  have : germRingHom4 Qbar (∑ i, (fun n => c n i) * germRep (algebraMap S.LimitAlgebraicClosure Q ((A i).coeff α))) = germRingHom4 Qbar 0 :=
    Germ.coe_eq.2 ((z.and (eventually_slice_coeff (τ := Fin 3) (K := Qbar))).mono fun n a => by
      simpa [coeff_sum, DescentSequence.specializePoly, a.2, coeff_map] using congrArg (·.coeff α) a.1)
  simp only [map_sum, map_mul, map_zero, show ∀ a, germRingHom4 Qbar (germRep a) = a from out_coe_eq] at this
  simp only [coeff_sum, coeff_smul, smul_eq_mul, ← f2, ← map_sum]
  exact (congrArg φ this).trans φ.map_zero

end SupplementaryConditions.TraceForms.U
