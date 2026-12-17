/- Reading edition
Bounds images of Frobenius lifts of section families by tensor powers of lattice points
and deduces lower bounds on local defects in terms of p-adic valuations and heights.
-/

module
public import P.Auxiliary.S.SymmetricPowerGenericFiber
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace IntegralEvaluation
open ArithmeticModel LocalModels SubmoduleModel.Sub Closed2
variable {A : ArithmeticModel} (ℓ : Nat.Primes)

theorem frobeniusLift_step_le_tensorPow {z : A.M.F} (hz : A.isFiniteBasic z) (q : ℕ) (R j : ℝ) :
    (A.pl ℓ).T.scale2 (j * q) (A.placeImage ℓ (z.step (R - j))) ≤
      (A.pl ℓ).T.scale2 (R * q) ((A.pl ℓ).lubMap ((q : ℝ≥0) • z)).pt.1 := by
  set P := A.pl ℓ
  set y : A.M.F := (q : ℝ≥0) • z
  rw [A.embeddingEq]
  have hC : ∀ S, P.placeImage S ∈ P.T.C Unit := fun S => (P.pure S).1
  obtain ⟨hle, hfin⟩ : z.step (R - j) ≤ y.step ((R - j) * q) ∧ (Set.range y.step).Finite := by
    rcases eq_or_ne q 0 with rfl | hq
    · refine ⟨by simp [y, Filtration2.zero_step], ((Set.finite_singleton ⊥).insert ⊤).subset ?_⟩
      rintro _ ⟨a, rfl⟩
      simp only [y, Nat.cast_zero, MetricCone.zero_smul2, Filtration2.zero_step]
      split_ifs <;> simp
    · have hs := Filtration2.smul_step_of_ne_zero (t := (q : ℝ≥0)) (by exact_mod_cast hq) z
      exact ⟨by rw [hs]; simp [hq], hz.1.subset fun _ ⟨a, h⟩ => ⟨a / q, (hs a).symm.trans h⟩⟩
  have h2 := (shift_le_shift_iff (R * q) (P.T.tensorPow_mem _ _ (hC _)) (P.T.closure3 Unit (P.lubMap y).pt.2)).2
    (((shift_le_shift_iff _ (hC _) (hC _)).2 (P.placeImage.monotone hle)).trans ((P.lubMapSpec y hfin).1 ⟨_, rfl⟩))
  rw [← shift_add5 _ _ (hC _)] at h2
  convert h2 using 2
  ring

theorem frobeniusLift_sigmaTensor_map_le {z : A.M.F} (hz : A.isFiniteBasic z) {u : ℤ} (hu : u ≠ 0) (u' : ℤ) (R : ℝ) (e : ℕ) :
    (A.placeImage ℓ (productSub fun j : Fin e => z.step (R - j))).map (evalRow (u, u') e) ≤
      (A.pl ℓ).T.scale2 (R * padicValInt ℓ u) ((A.pl ℓ).lubMap ((padicValInt ℓ u : ℝ≥0) • z)).pt.1 := by
  have hPadicValIntPow : ∀ n : ℕ, padicValInt ℓ (u ^ n) = n * padicValInt ℓ u := fun n => by
    have := Fact.mk ℓ.2
    simp [padicValInt, Int.natAbs_pow, padicValNat.pow]
  rw [ArithmeticModel.lift_sigmaTensor]
  rintro _ ⟨x, hx, rfl⟩
  refine IntegralEvaluation.arithmeticAction_mem_of_terms (i := ()) fun j => IntegralEvaluation.mul_smul_mem_of_smul_mem (a := u ^ (j : ℕ)) ?_ _
  have hm := IntegralEvaluation.smul_mem_map_smul_one (N := A.placeImage ℓ (z.step (R - j))) (x := fun _ => x j) (by
    simpa [act2, ite_smul, (A.pl ℓ).T.mod.one_smul, (A.pl ℓ).T.mod.zero_smul] using
      mem_comap2.1 (mem_finset_inf.1 hx j (Finset.mem_univ _))) (u ^ (j : ℕ))
  rw [A.shiftOverlap ℓ _ (A.pure2 ℓ _).1.1 _ (pow_ne_zero _ hu), hPadicValIntPow] at hm
  push_cast at hm
  exact Subtype.coe_le_coe.mpr (frobeniusLift_step_le_tensorPow ℓ hz (padicValInt ℓ u) R j) hm

variable {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ}

theorem frobeniusLift_product_map_le (hp : E.IsAdapted (intPairToRat p)) (v : Fin k) (e : ℕ) :
    (A.placeImage ℓ (E.sectionSubmodule e)).map (evalRow p e) ≤ (A.pl ℓ).T.scale2 (E.R v * padicValInt ℓ (E.u v p))
      ((A.pl ℓ).lubMap ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)).pt.1 := by
  have hG : E.sectionSubmodule e ≤
      mapIntMatrix (symPowMatrix (E.mappedLift v) e) (productSub fun j : Fin e => (E.z v).step (E.R v - j)) := by
    rw [mapIntMatrix, IntegralEvaluation.cast_symPowMatrix_rat, ← E.cast v]
    exact iInf_le _ v
  refine le_trans (map_mono2 _ ((A.placeImage ℓ).monotone hG)) ?_
  rw [ArithmeticModel.lift_map_of_left_inverse ℓ (IntegralEvaluation.symPowMatrix_adjugate_mul (E.one v) e), map_map2, evalRow_mul_symPowMatrix]
  exact frobeniusLift_sigmaTensor_map_le ℓ (E.fin v) (IntegralEvaluation.u_ne_zero_of_adapted E hp v) _ _ e

theorem local_defect_lower_bound (d : DegreeTheory A) {ι : Type} [Fintype ι] {t : Matrix Unit ι ℤ} {S : A.M.Sub ι} (hS : A.Generated S)
    {n : A.X ℓ} {ϑ : ℝ} (h : (A.placeImage ℓ S).map t ≤ (A.pl ℓ).T.scale2 ϑ n.pt.1) :
    ϑ * FiniteRankModel.size2 (mapIntMatrix t S) - A.localHeight ℓ (mapIntMatrix t S) n ≤ A.localDefect ℓ t S := by
  have hP := (A.pure2 ℓ (mapIntMatrix t S)).1
  have hX := A.map_frobenius_lift2 ℓ t S
  have hn := shift_mem_lattice ϑ n.pt.2
  have key := le_heightAt hP hn (φ := 0) (by rwa [Closed2.pow_unit])
    (by rwa [neg_zero, shift_zero hP.1]) (ArithmeticModel.extendedLocalDefect_ne_top ℓ (d.summable t S hS))
  rw [Closed2.stepIndex, (A.pl ℓ).T.rel_eq_zero_of_le hX, ENNReal.toReal_zero, zero_sub,
    show ϑ = -(-ϑ) by ring, heightAt_shift hP n.pt.2, (A.pure2 ℓ _).2] at key
  delta ArithmeticModel.localHeight; rw [ArithmeticModel.localDefect]; linarith

theorem local_defect_lower_bound2 (d : DegreeTheory A) (hp : E.IsAdapted (intPairToRat p)) (v : Fin k) (e : ℕ) :
    (E.R v - (E.z v).mean2) * padicValInt ℓ (E.u v p) * FiniteRankModel.size2 (mapIntMatrix (evalRow p e) (E.sectionSubmodule e)) -
      A.localHeight ℓ (mapIntMatrix (evalRow p e) (E.sectionSubmodule e)) ((A.pl ℓ).nu2 ((padicValInt ℓ (E.u v p) : ℝ≥0) • E.z v)) ≤
    A.localDefect ℓ (evalRow p e) (E.sectionSubmodule e) := by
  refine local_defect_lower_bound ℓ d (ArithmeticModel.generated_sections_of_finite_basic E.toData2 E.fin e) ?_
  rw [(A.pl ℓ).center_pt, ← shift_add5 _ _ ((A.pl ℓ).T.closure3 Unit ((A.pl ℓ).lubMap _).pt.2), Filtration2.degree_smul]
  convert frobeniusLift_product_map_le ℓ E hp v e using 2
  push_cast
  ring

theorem abs_localValuationPairing_le (u : ℤ) (y z : A.M.F) :
    |A.localValuationPairing ℓ u y z| ≤ padicValInt ℓ u * Real.log ℓ * (norm2 z.center2 * norm2 y.center2) := by
  have hl : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h1 := (A.pl ℓ).abs_busemann_le y ((A.pl ℓ).nu2 ((padicValInt ℓ u : ℝ≥0) • z))
  rw [(A.pl ℓ).dist_center_origin, Filtration2.truncation_smul, normOf_smul] at h1
  rw [ArithmeticModel.localValuationPairing, abs_mul, abs_of_nonneg hl]
  refine (mul_le_mul_of_nonneg_left h1 hl).trans_eq ?_
  push_cast
  ring

end IntegralEvaluation
end AuxiliaryTheory
