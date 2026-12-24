/- Reading edition
Bounds the local evaluation defect below using the valuation of a nonzero support form and
a tensor power containment for Frobenius lifts.
-/

import P.NumberFields.A.AdaptedEvaluationTowerBoundsPart3
import P.NumberFields.S.SectionEvaluationLocalHeightPart3
import P.Auxiliary.S.SymmetricPowerGenericFiber

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.Inputs3
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace LocalEvalDefectLowerBound
open SubmoduleModel SubmoduleModel.Sub Closed2 LocalModels AuxiliaryTheory.IntegralEvaluation

variable (A : LocalExpansionData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem lift_bot : A.B.placeImage ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (SubmoduleGrowthTheory.eq_of_le_of_growth_rate_eq SubmoduleGrowthTheory.saturated_bot_growth_rate (A.B.pure2 ℓ ⊥).1 bot_le
    (by rw [(A.B.pure2 ℓ ⊥).2, SubmoduleGrowthTheory.val_bot3, FiniteRankModel.dim_bot])).symm

theorem lift_map_eq_map_of_left_inverse [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1)
    (S : A.M.Sub ι) : A.B.placeImage ℓ (S.map (intMatrixCast A.F t)) = (A.B.placeImage ℓ S).map t := by
  refine le_antisymm ?_ (SectionEvalLocalHeightLowerBound.map_frobenius_lift2 A ℓ t S)
  have mul : ∀ {μ ν ρ : Type} [Fintype ν] (a : Matrix μ ν ℤ) (b : Matrix ν ρ ℤ),
      intMatrixCast A.F (a * b) = intMatrixCast A.F a * intMatrixCast A.F b := fun _ _ => Matrix.map_mul (f := Int.castRingHom A.F)
  have h' : intMatrixCast A.F s * intMatrixCast A.F t = 1 := by
    rw [← mul, h]
    exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have e : 1 - intMatrixCast A.F t * intMatrixCast A.F s = intMatrixCast A.F (1 - t * s) := by
    rw [← mul,
      ← show intMatrixCast A.F (1 : Matrix κ κ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]
    exact (Matrix.map_sub _ Int.cast_sub _ _).symm
  rw [map_eq_inf_comap_of_leftInverse h', map_eq_inf_comap_of_leftInverse h, A.B.frobeniusLift_comap, e, ← top_inf_eq (SubmoduleModel.Sub.comap2 _ ⊥), A.B.frobeniusLift_comap, lift_bot]
  exact inf_le_inf_right _ inf_le_right

theorem frobeniusLift_step_le_tensorPow {z : A.M.F} (hz : A.isFiniteBasic z) (q : ℕ) (R j : ℝ) :
    (A.bracket2 ℓ).T.scale2 (j * q) (A.B.placeImage ℓ (z.step (R - j))) ≤
      (A.bracket2 ℓ).T.scale2 (R * q) ((A.bracket2 ℓ).lubMap ((q : ℝ≥0) • z)).pt.1 := by
  have step : z.step (R - j) ≤ ((q : ℝ≥0) • z).step ((R - j) * q) := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp [Filtration2.zero_step]
    · rw [Filtration2.smul_step_of_ne_zero (Nat.cast_ne_zero.2 hq), NNReal.coe_natCast, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hq)]
  have mem : ∀ S : A.M.Sub Unit, A.B.placeImage ℓ S ∈ (A.bracket2 ℓ).T.C Unit := fun S => (A.B.pure2 ℓ S).1.1
  have lub := ((A.bracket2 ℓ).lubMapSpec _ (hz.smul q).1).1 ⟨(R - j) * q, rfl⟩
  rw [show j * q = R * q + -((R - j) * q) by ring, shift_add5 _ _ (mem _),
    shift_le_shift_iff _ ((A.bracket2 ℓ).T.tensorPow_mem _ _ (mem _)) ((A.bracket2 ℓ).T.closure3 _ ((A.bracket2 ℓ).lubMap _).pt.2)]
  refine le_trans ((shift_le_shift_iff _ (mem _) (mem _)).2 ((A.B.placeImage ℓ).mono step)) ?_
  rwa [A.B.embeddingEq]

theorem frobeniusLift_sigmaTensor_map_le {z : A.M.F} (hz : A.isFiniteBasic z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.B.placeImage ℓ (productSub fun j : Fin e => z.step (R - j))).map (evalRow (u, u') e) ≤
      (A.bracket2 ℓ).T.scale2 (R * padicValInt ℓ u) ((A.bracket2 ℓ).lubMap ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rintro _ ⟨x, hx, rfl⟩
  refine arithmeticAction_mem_of_terms (i := ()) fun j => mul_smul_mem_of_smul_mem (a := u ^ (j : ℕ)) (frobeniusLift_step_le_tensorPow A ℓ hz _ R j ?_) _
  rw [SectionEvalLocalHeightLowerBound.lift_sigmaTensor] at hx
  have coord : (fun _ : Unit => x j) ∈ (A.B.placeImage ℓ (z.step (R - j))).1 :=
    mem_comap_coordinateMatrix.1 (mem_finset_inf.1 hx j (Finset.mem_univ j))
  have val : ((j : ℕ) : ℝ) * padicValInt ℓ u = padicValInt ℓ (u ^ (j : ℕ)) := by
    rw [padicValInt, padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul]
  rw [val, ← A.B.shiftOverlap ℓ _ (A.B.pure2 ℓ _).1.1 _ (pow_ne_zero _ hu)]
  exact smul_mem_map_smul_one coord _

variable {A} {k : ℕ} (E : A.B.IntegralSupportData k) {p : ℤ × ℤ}

theorem support_linear_form_ne_zero (hp : E.IsAdapted ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) : supportLinearForm E v p ≠ 0 := fun h =>
  hp.2 v (by
    have cast : ((supportLinearForm E v p : ℤ) : A.F) = E.ratio_scalar_descends v ((p.1 : A.F), (p.2 : A.F)) := by
      simp [supportLinearForm, LocalModels.Data2.ratio_scalar_descends, E.cast, intMatrixCast]
    rw [← cast, h, Int.cast_zero])

theorem frobeniusLift_product_map_le (hp : E.IsAdapted ((p.1 : A.F), (p.2 : A.F))) (v : Fin k) (e : ℕ) :
    (A.B.placeImage ℓ (E.sectionSubmodule e)).map (evalRow p e) ≤ (A.bracket2 ℓ).T.scale2 (E.R v * padicValInt ℓ (supportLinearForm E v p))
      ((A.bracket2 ℓ).lubMap ((padicValInt ℓ (supportLinearForm E v p) : ℝ≥0) • E.z v)).pt.1 := by
  classical
  have le : E.sectionSubmodule e ≤
      (productSub fun j : Fin e => (E.z v).step (E.R v - j)).map (intMatrixCast A.F (symPowMatrix (E.mappedLift v) e)) := by
    rw [show intMatrixCast A.F (symPowMatrix (E.mappedLift v) e) = symPowMatrix (intMatrixCast A.F (E.mappedLift v)) e from
      map_symPowMatrix (Int.castRingHom A.F) _ e, ← E.cast]
    exact iInf_le _ v
  refine (map_mono2 _ ((A.B.placeImage ℓ).mono le)).trans ?_
  rw [lift_map_eq_map_of_left_inverse A ℓ (symPowMatrix_adjugate_mul (E.one v) e), map_map2, evalRow_mul_symPowMatrix]
  exact frobeniusLift_sigmaTensor_map_le A ℓ (E.fin v) (support_linear_form_ne_zero E hp v) _ _ e

variable (A)

theorem local_defect_lower_bound {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.B.toEquivariantModel.Generated S) {n : A.X ℓ} {ϑ : ℝ}
    (h : (A.B.placeImage ℓ S).map t ≤ (A.bracket2 ℓ).T.scale2 ϑ n.pt.1) :
    ϑ * FiniteRankModel.size2 (S.map (intMatrixCast A.F t)) - A.B.localHeight ℓ (S.map (intMatrixCast A.F t)) n ≤ (A.B.localMapDefect ℓ t S).toReal := by
  obtain ⟨pure, rk⟩ := A.B.pure2 ℓ (S.map (intMatrixCast A.F t))
  have low := le_heightAt (φ := 0) pure (shift_mem_lattice ϑ n.pt.2) (h.trans_eq (SubmoduleModel.Sub.pow_unit _).symm)
    (by rw [neg_zero, shift_zero pure.1]; exact SectionEvalLocalHeightLowerBound.map_frobenius_lift2 A ℓ t S)
    (SectionEvalLocalHeightLowerBound.extendedLocalDefect_ne_top A ℓ (A.dg.summable t S hS))
  have shift := heightAt_shift pure n.pt.2 (-ϑ)
  rw [neg_neg, rk] at shift
  rw [shift, stepIndex, (A.bracket2 ℓ).T.rel_eq_zero_of_le (SectionEvalLocalHeightLowerBound.map_frobenius_lift2 A ℓ t S), ENNReal.toReal_zero] at low
  rw [ArithmeticModel2.localHeight, ArithmeticModel2.localMapDefect]
  linarith

end LocalEvalDefectLowerBound

open SubmoduleModel SubmoduleModel.Sub Closed2 LocalEvalDefectLowerBound in
theorem local_eval_defect_lower_bound : LocalEvalDefectLowerBound := by
  intro A k E ℓ p v e hp
  refine local_defect_lower_bound A ℓ (SectionEvalLocalHeightLowerBound.generated_sections_of_finite_basic E e) ((frobeniusLift_product_map_le ℓ E hp v e).trans_eq ?_)
  rw [IndexSet.center_pt, ← shift_add5 _ _ ((A.bracket2 ℓ).T.closure3 _ ((A.bracket2 ℓ).lubMap _).pt.2), Filtration2.degree_smul, NNReal.coe_natCast]
  congr 1
  ring

end ArithmeticCore.NumberFields.BoxEstimates.Inputs3
