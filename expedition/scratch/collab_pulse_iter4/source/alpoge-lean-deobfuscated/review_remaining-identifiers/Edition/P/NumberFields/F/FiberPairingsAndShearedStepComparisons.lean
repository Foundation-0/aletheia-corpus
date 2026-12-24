/- Reading edition
Derives fiber pairing and shifted step bounds, proves centered norms agree at adapted
points, and combines defect and pairing estimates for prime powers.
-/

import P.NumberFields.Z.ZeroEvaluationAndFiberBoundFramework
import P.Auxiliary.F.FiltrationRelativeIntegralBounds
import P.Auxiliary.I.IntegerStepBoundedFiltrations
import P.NumberFields.G.GenericFiberFiniteIntegerStepsPart3
import P.Arithmetic.S.ScaledFiltrationDistanceInterpolation
import P.Auxiliary.S.SupportFiltrationScores
import P.Auxiliary.F.FiltrationTruncationGeometry

section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace FiberLocalPairingLowerBound

variable (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k)

theorem localHeight_bot (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.localHeight ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 ℓ).lift_bot, Closed2.heightAt_bot n.pt.2]

theorem localHeight_top_of_volume_zero (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.bracket2 ℓ).relativeVolume n = 0) :
    A.B.localHeight ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.heightAt_origin_pow (ι := Unit) n.pt.2
  rw [Closed2.pow_unit] at top
  rw [ArithmeticModel2.localHeight, A.B.embeddingEq, (A.bracket2 ℓ).lift_top2, top]
  exact mul_eq_zero_of_right _ hn

theorem local_b_eq_sum_height (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : IsIntegerStep y R) {n : A.X ℓ}
    (hn : (A.bracket2 ℓ).relativeVolume n = 0) :
    (A.bracket2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.localHeight ℓ (y.step i) n := by
  rw [(A.bracket2 ℓ).busemann_eq_integral y ((grid_bounded_one_iff_integer_step.2 hy).finite_range2 one_pos) n hn]
  simp only [← A.B.embeddingEq]
  exact hy.integral_eq_sum (fun S => A.B.localHeight ℓ S n) (localHeight_bot A ℓ n) (localHeight_top_of_volume_zero A ℓ hn)

theorem cast_ev_eq_evalRow (u : ℤ) (e : ℕ) : intMatrixCast A.F (EvaluationDefects.ev u e) = evalRow ((u : A.F), 1) e := by
  ext r i
  simp [evalRow]

theorem sum_step_index_eq_sum_range (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.totalRadius : ℤ)) E.totalRadius, f (E.stepIndex i) =
    ∑ e ∈ Finset.range (2 * E.totalRadius), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.totalRadius - i).toNat) (fun e => E.totalRadius - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data2.stepIndex, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_rho_eq_radius_add_first_moments : ∑ e ∈ Finset.range (2 * E.totalRadius), E.sectionLengthIncrement (e + 1) = E.totalRadius + ∑ v, (E.z v).firstMoment := by
  have hE0Spec := E.dim_sections_shift 0
  have zero : FiniteRankModel.relativeDimension (E.sectionSpace 0) = 0 := by rw [SubmoduleModel.Sub.eq_of_isEmpty (E.sectionSpace 0) ⊥, FiniteRankModel.dim_bot]
  rw [zero_add (2 * E.totalRadius)] at hE0Spec
  refine (Finset.sum_range_sub (fun e => FiniteRankModel.relativeDimension (E.sectionSpace e)) _).trans ?_
  rw [zero, hE0Spec, A.mass2, Finset.sum_add_distrib]
  simp [Data2.totalRadius, add_comm]

theorem truncated_pairing_generated_zero (z : A.M.F) (R : ℕ) : (E.generatedFamily 0).truncatedLocalPairing 1 z R = 0 := by
  have e : E.generatedFamily 0 = SaturatedFamily.const ⊥ := SaturatedFamily.ext
      (funext fun e' => (E.saturatedFamily_zero_eq_bot e').trans (SaturatedFamily.const_bot_apply e').symm)
  rw [e, SaturatedFamily.truncatedLocalPairing, SaturatedFamily.jet_const _ (by simp), SaturatedFamily.growthRate_const, productSub_bot, bot_inf_eq, FiniteRankModel.dim_bot,
      FiniteRankModel.dim_bot,
    mul_zero, sub_zero]

theorem truncated_pairing_of_large_degree {z : A.M.F} {R : ℕ} (hz : IsIntegerStep z R) {e : ℕ} (he : 2 * E.totalRadius < e) :
    (E.generatedFamily e).truncatedLocalPairing 1 z R = z.firstMoment := by
  have top : E.generatedFamily e = SaturatedFamily.const ⊤ := SaturatedFamily.ext
      (funext fun e' => (E.saturatedFamily_eq_top_of_large he e').trans (SaturatedFamily.const_top_apply e').symm)
  rw [top, SaturatedFamily.truncatedLocalPairing, SaturatedFamily.jet_const _ (by simp), SaturatedFamily.growthRate_const, productSub_top, top_inf_eq, jetStepSpace, size_productSub,
    Fin.sum_univ_eq_sum_range fun i => FiniteRankModel.relativeDimension (z.step (R - i)), ← hz.firstMoment_add_eq_step_sum, FiniteRankModel.mass2,
        add_sub_cancel_right]

theorem truncated_pairing_eq_sum_sub_moment {z : A.M.F} {R : ℕ} (hz : IsIntegerStep z R) : (E.h A.mass2).truncatedLocalPairing 1 z R =
    ∑ e ∈ Finset.range (2 * E.totalRadius), (E.generatedFamily (e + 1)).truncatedLocalPairing 1 z R - E.totalRadius * z.firstMoment := by
  have ae : (fun a : ℝ => (E.generatedFamily (E.stepIndex a)).truncatedLocalPairing 1 z R - if a < 0 then z.firstMoment else 0) =ᵐ[volume]
      fun a => (E.generatedFamily (E.stepIndex a)).truncatedLocalPairing 1 z R - if a ≤ 0 then z.firstMoment else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.totalRadius : ℤ)) E.totalRadius, (if (i : ℝ) ≤ 0 then z.firstMoment else 0) =
      E.totalRadius * z.firstMoment := by
    have : (Finset.Ioc (-(E.totalRadius : ℤ)) E.totalRadius).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(E.totalRadius : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integral_eq_sum_ceil_grid one_pos (r := E.totalRadius) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_step_index_eq_sum_range A E fun e => (E.generatedFamily e).truncatedLocalPairing 1 z R]
  · simp only [div_one, one_mul, Data2.stepIndex, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.totalRadius : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [truncated_pairing_of_large_degree A E hz (by rw [Data2.stepIndex]; omega), ite_eq_left (ha.trans (by simp)),
        sub_self]
  · have : (E.totalRadius : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.stepIndex a = 0 by rw [Data2.stepIndex]; omega, truncated_pairing_generated_zero,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end FiberLocalPairingLowerBound

open FiberLocalPairingLowerBound in
theorem fiber_pairing_of_section_heights (h : SectionEvalLocalHeightLowerBound) : FiberLocalPairingLowerBound := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have component2 := E.supportFiltration_eval_boundedBy hoff.1
  rw [E.supportFiltration_eval_of_adapted hoff] at component2
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.totalRadius)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [local_b_eq_sum_height A ℓ component2 ((A.bracket2 ℓ).centeredLift_bounds _ 0).2.1]
  simp only [E.eval_step_eq_map hoff, ← cast_ev_eq_evalRow]
  rw [sum_step_index_eq_sum_range A E fun e => A.B.localHeight ℓ ((E.sectionSpace e).map (intMatrixCast A.F (EvaluationDefects.ev u e))) _,
      truncated_pairing_eq_sum_sub_moment A E hz, totalZeroEvalDefect]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum,
    sum_rho_eq_radius_add_first_moments A E]
  ring

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.LocalModels MetricCone AuxiliaryTheory.SubmoduleModel.Sub ArithmeticCore.NumberFields

theorem sections_le_sheared_fiber_steps : SectionsLeShearedFiberSteps := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : firstRowKernelVector g = (s, 1) := by simp [hg, firstRowKernelVector]
  have idx : E.stepIndex ((E.totalRadius : ℝ) - j) = j + 1 := by
    rw [Data2.stepIndex, show ((E.totalRadius : ℝ) - j : ℝ) =
        ((E.totalRadius - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have jets := PolynomialAction.jets_step_le_kernel E.toData2 hk det (pt ▸ hs) ((E.totalRadius : ℝ) - j) (j + 1)
  rw [pt, E.supportFiltration_eval_of_adapted hs, show E.supportFiltration.step ((E.totalRadius : ℝ) - j) =
      E.generatedFamily (j + 1) from congrArg E.generatedFamily idx] at jets
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sectionSpace (j + 1)).comap2 (symPowMatrix g (j + 1)) ≤ (E.generatedFamily (j + 1)).jets g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SubmoduleModel.Sub.map_one2]; exact comap_mono2 _ (E.sections_le_saturatedFamily le_rfl))
  have unit := (det_symPowMatrix_ne_zero det (j + 1)).isUnit
  have back : E.sectionSpace (j + 1) = ((E.sectionSpace (j + 1)).comap2 (symPowMatrix g (j + 1))).map
      (symPowMatrix g (j + 1)) := by
    rw [map_eq_comap_of_inverse (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comap_comap2,
      Matrix.mul_nonsing_inv _ unit, comap_one]
  refine back.le.trans (map_mono2 _ ((low.trans jets).trans (productSub_mono fun i => Filtration2.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace ShiftedFiberRelDefectBound

theorem unit_matrix_mul_eq_smul {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem unit_matrix_mul_factorization {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ :
        Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem evalRow_eq_sum_pow_smul_coord {R : Type} [CommRing R] (a : R) (e : ℕ) :
    LocalModels.evalRow (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • LocalModels.coord2 R e i := by
  ext x c
  simp [LocalModels.evalRow, LocalModels.coord2, Matrix.sum_apply, Fin.val_inj]

theorem map_coord_sigmaTensor_le {K : Type} [Field K] {M : FiniteRankModel.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit)
    (i : Fin e) :
    (LocalModels.productSub V).map (LocalModels.coord2 K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (LocalModels.mem_productSub_iff V x).1 hx i
  convert hx' using 1
  funext k
  simp [matrixAction_apply, LocalModels.coord2, Fin.val_inj]

variable (A : LocalExpansionData) (ℓ : Nat.Primes)

theorem op_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.CoordPolynomial) {S S' : (A.bracket2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem op_frobenius_lift_le_origin {ι : Type} [Fintype ι] (t : Matrix Unit ι A.CoordPolynomial) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.placeImage ℓ S) ≤ (A.bracket2 ℓ).T.o := by
  refine (A.B.op_sub ℓ t S).trans ?_
  rw [← (A.bracket2 ℓ).lift_top2, ← A.B.embeddingEq]
  exact (A.B.placeImage ℓ).mono le_top

theorem map_unit_scalar_le (a : A.CoordPolynomial) (V : A.M.Sub Unit) :
    V.map (toFieldMatrix (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : matrixAction A.M.W (toFieldMatrix (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [matrixAction_apply]
  rw [e]
  exact V.1.smul_mem _ hx

end ShiftedFiberRelDefectBound

open ShiftedFiberRelDefectBound in
theorem fiber_rel_bound_of_sheared_sections : ∀ (h : SectionsLeShearedFiberSteps), ShiftedFiberRelDefectBound := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.eval2 ((s : A.F), 1)).step ((E.totalRadius : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.placeImage ℓ ((E.eval2 ((s : A.F), 1)).step ((E.totalRadius : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.bracket2 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.CoordPolynomial := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.CoordPolynomial :=
      fun i => LocalModels.coord2 A.CoordPolynomial (j + 1) i * LocalModels.symPowMatrix g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.placeImage ℓ (E.sectionSpace (j + 1))) ≤ A.B.placeImage ℓ (V i) := by
    intro i
    refine (A.B.op_sub ℓ _ _).trans ((A.B.placeImage ℓ).mono ((SubmoduleModel.Sub.map_mono2 _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map
        (algebraMap A.CoordPolynomial A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (LocalModels.coord2 A.CoordPolynomial (j + 1) i).map (algebraMap A.CoordPolynomial A.F) = LocalModels.coord2 A.F (j + 1) i := by
      ext x c
      simp [LocalModels.coord2, apply_ite (algebraMap A.CoordPolynomial A.F)]
    have ht : toFieldMatrix (C i) * LocalModels.symPowMatrix !![1, -(s : A.F); 0, 1] (j + 1) =
        LocalModels.coord2 A.F (j + 1) i := by
      rw [toFieldMatrix, Matrix.map_mul, hc, LocalModels.map_symPowMatrix, Matrix.mul_assoc, ← LocalModels.symPowMatrix_mul, hg,
          LocalModels.symPowMatrix_one,
        Matrix.mul_one]
    rw [SubmoduleModel.Sub.map_map2, ht]
    exact map_coord_sigmaTensor_le _ i
  have hEvSum : intMatrixCast A.CoordPolynomial (EvaluationDefects.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : LocalModels.symPowMatrix !![1, -s; 0, 1] (j + 1) * LocalModels.symPowMatrix g (j + 1) = 1 := by
      rw [← LocalModels.symPowMatrix_mul]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, LocalModels.symPowMatrix_one]
    have h0 : intMatrixCast A.CoordPolynomial (EvaluationDefects.ev 0 (j + 1)) = LocalModels.evalRow ((0 : A.CoordPolynomial), 1) (j + 1) := by
      simpa [intMatrixCast] using LocalModels.map_evalRow (Int.castRingHom A.CoordPolynomial) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc intMatrixCast A.CoordPolynomial (EvaluationDefects.ev 0 (j + 1))
        = LocalModels.evalRow ((0 : A.CoordPolynomial), 1) (j + 1) * LocalModels.symPowMatrix !![1, -s; 0, 1] (j + 1) * LocalModels.symPowMatrix g
            (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = LocalModels.evalRow (-s, 1) (j + 1) * LocalModels.symPowMatrix g (j + 1) := by
          rw [LocalModels.evalRow_mul_symPowMatrix]
          simp
      _ = _ := by
          rw [evalRow_eq_sum_pow_smul_coord, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, unit_matrix_mul_eq_smul]
  have key : (A.B.placeImage ℓ (E.sectionSpace (j + 1))).map (EvaluationDefects.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.op_intMatrix, hEvSum]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.placeImage ℓ (E.sectionSpace (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.CoordPolynomial))
          (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (op_mono A ℓ _ (op_frobenius_lift_le_origin A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((op_mono A ℓ _ (coef i)).trans ((A.B.op_sub ℓ _ _).trans
        ((A.B.placeImage ℓ).mono ((map_unit_scalar_le A _ _).trans (Filtration2.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, unit_matrix_mul_factorization, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (op_mono A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact op_frobenius_lift_le_origin A ℓ _ _
  have e0 : (E.eval2 (0, 1)).step ((E.totalRadius : ℝ) - j) =
      (E.sectionSpace (j + 1)).map (intMatrixCast A.F (EvaluationDefects.ev 0 (j + 1))) := by
    rw [SupportReduction.eval_step_eq_map_evalRow E.toData2 h₀ j]
    congr 1
    simpa [intMatrixCast] using (LocalModels.map_evalRow (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ ((E.eval2 (0, 1)).step ((E.totalRadius : ℝ) - j))) Y
      ≤ (A.bracket2 ℓ).T.rel (A.B.placeImage ℓ ((E.eval2 (0, 1)).step ((E.totalRadius : ℝ) - j)))
          ((A.B.placeImage ℓ (E.sectionSpace (j + 1))).map (EvaluationDefects.ev 0 (j + 1))) +
        (A.bracket2 ℓ).T.rel ((A.B.placeImage ℓ (E.sectionSpace (j + 1))).map (EvaluationDefects.ev 0 (j + 1))) Y :=
        MeasuredSystem.rel_triangle _ _ _ _
    _ = A.B.localMapDefect ℓ (EvaluationDefects.ev 0 (j + 1)) (E.sectionSpace (j + 1)) := by
        rw [(A.bracket2 ℓ).T.rel_eq_zero_of_le key, add_zero, e0]
        rfl

end ArithmeticCore.NumberFields.BoxEstimates.TowerAuxiliary

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates

namespace Assembly10

theorem centered_generic_fiber_norm_sq_eq_sum (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) {p : A.F × A.F} (hp : E.IsAdapted p) :
    norm2 (E.eval2 p).centerByFirstMoment ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.totalRadius), FiniteRankModel.relativeDimension (E.sectionSpace (e + 1)) -
        (2 * E.totalRadius + 1) * ∑ v, (E.z v).firstMoment - E.totalRadius *
            (E.totalRadius + 1) * A.M.mass2 - (∑ v, (E.z v).firstMoment) ^ 2 := by
  have a := LocalModels.Data2.sum_dim_sections_eq_norm_sq E.toData2 hp.1
  have b := LocalModels.Data2.supportFiltration_degree_eq_sum E.toData2 hp.1
  rw [LocalModels.Data2.supportFiltration_eval_of_adapted E.toData2 hp] at a b
  have hm : mass2 (A.M.Sub Unit) = 1 := A.mass2
  rw [Filtration2.normOf_centerByFirstMoment_sq hm, b]
  linarith

theorem centered_norm_generic_fiber_eq (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) {p p' : A.F × A.F} (hp : E.IsAdapted p)
    (hp' : E.IsAdapted p') :
    norm2 (E.eval2 p).centerByFirstMoment = norm2 (E.eval2 p').centerByFirstMoment := by
  rw [← Real.sqrt_sq (normOf_nonneg (E.eval2 p).centerByFirstMoment), ← Real.sqrt_sq (normOf_nonneg (E.eval2 p').centerByFirstMoment),
    centered_generic_fiber_norm_sq_eq_sum A E hp, centered_generic_fiber_norm_sq_eq_sum A E hp']

end Assembly10

open Assembly10 in
theorem prime_power_distance_of_aux_bounds (hZeroDefect : TowerAuxiliary.TotalZeroEvalDefectBound) (pairingLower : TowerAuxiliary.FiberLocalPairingLowerBound) : PrimePowerFiberDistanceBound := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hRadiusEq : C.E.totalRadius = k * R := by simp [LocalModels.Data2.totalRadius, C.range]
  have hs0 : ∀ v, (0 : A.CoordPolynomial) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hOnCurve : C.E.IsAdapted (0, 1) := by simpa using GenericFiberDegreeEstimates.GenericFiberFiniteIntegerStep.agreeOff C hs0
  have hFiberFinite : A.isFiniteBasic (C.E.eval2 (0, 1)) := by
    simpa [LocalExpansionData.SaturatedFiltration.eval2] using GenericFiberDegreeEstimates.GenericFiberFiniteIntegerStep.fin C hs0
  have hGenericFiberKR : LocalModels.IsIntegerStep (C.E.eval2 (0, 1)) (k * R) := by
    simpa [LocalExpansionData.SaturatedFiltration.eval2] using GenericFiberDegreeEstimates.GenericFiberFiniteIntegerStep.isIntegerStep_even_smul C hs0
  refine ⟨TowerAuxiliary.totalZeroEvalDefect A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (hZeroDefect A C.E hOnCurve s).trans ?_
    have hD := A.D_nonneg hFiberFinite
    have hLogNonneg : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [boxErrorTerm, C.component2, hRadiusEq, C.H_eq_map_weight]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) hLogNonneg]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have huPos : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have hNeN : ∀ v, (((q : ℕ) ^ m : ℕ) : A.CoordPolynomial) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have huOnCurve : C.E.IsAdapted ((u : A.F), 1) := by simpa [hu] using GenericFiberDegreeEstimates.GenericFiberFiniteIntegerStep.agreeOff C hNeN
  have e0 : C.eval2 0 = C.E.eval2 (0, 1) := by simp [LocalExpansionData.SaturatedFiltration.eval2]
  have e1 : C.eval2 ((q : ℕ) ^ m) = C.E.eval2 ((u : A.F), 1) := by simp [LocalExpansionData.SaturatedFiltration.eval2, hu]
  obtain ⟨z', hzApprox, hzClose, -, hzBound⟩ := A.exists_scaled_step_approx hFiberFinite (LocalModels.IsIntegerStep.bounded2 hGenericFiberKR) ((k : ℝ≥0)⁻¹)
  have hzStep : LocalModels.IsIntegerStep z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at hzClose
  have G := pairingLower A C.E q hOnCurve huPos.ne' huOnCurve hzApprox hzStep
  rw [hvu] at G
  push_cast at G
  have hTruncatedPairing := LocalModels.truncatedLocalPairing_lower_bound A.mass2 C.E.toData2 hk 1 (by simp) (by simpa using hOnCurve) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) hzStep
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at hTruncatedPairing
  have hm : mass2 (A.M.Sub Unit) = 1 := A.mass2
  have short := Filtration2.dist_centerByFirstMoment_le hm z' ((k : ℝ≥0)⁻¹ • C.E.eval2 (0, 1))
  rw [Filtration2.centerByFirstMoment_smul] at short
  have hNormNonneg : 0 ≤ norm2 (C.E.eval2 (0, 1)).centerByFirstMoment := normOf_nonneg _
  have hQ : norm2 (C.E.eval2 (0, 1)).centerByFirstMoment ^ 2 / k - 2 * norm2 (C.E.eval2 (0, 1)).centerByFirstMoment ≤
      (C.E.h A.mass2).truncatedLocalPairing 1 z' (R + 1) - z'.firstMoment * ∑ v, (C.E.z v).firstMoment := by
    nlinarith [hTruncatedPairing, mul_le_mul_of_nonneg_right (short.trans hzBound) hNormNonneg]
  have hb : ((m : ℝ≥0) : ℝ) * ((norm2 (C.E.eval2 (0, 1)).centerByFirstMoment / k) ^ 2 - 2 *
      (norm2 (C.E.eval2 (0, 1)).centerByFirstMoment / k)) -
      2 * ((R : ℝ) + 1) * TowerAuxiliary.totalZeroEvalDefect A C.E q / k ≤
      (A.bracket2 q).b ((k : ℝ≥0)⁻¹ • C.E.eval2 ((u : A.F), 1)) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • z')) := by
    have h := (A.bracket2 q).busemann_smul_shift (k : ℝ≥0)⁻¹ 0 (C.E.eval2 ((u : A.F), 1)) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • z'))
    rw [Filtration2.translate_zero, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * TowerAuxiliary.totalZeroEvalDefect A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hNormScale : norm2 ((k : ℝ≥0)⁻¹ • C.E.eval2 (0, 1)).centerByFirstMoment = norm2 (C.E.eval2 (0, 1)).centerByFirstMoment / k := by
    rw [Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : norm2 ((k : ℝ≥0)⁻¹ • C.E.eval2 ((u : A.F), 1)).centerByFirstMoment = norm2 (C.E.eval2 (0, 1)).centerByFirstMoment / k := by
    rw [Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul, centered_norm_generic_fiber_eq A C.E huOnCurve hOnCurve, NNReal.coe_inv,
        NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : norm2 (C.E.eval2 (0, 1)).centerByFirstMoment / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := MidpointSplitting.norm_centerByFirstMoment_le_of_grid hm (Nat.cast_nonneg _) (grid_bounded_one_iff_integer_step.2 hGenericFiberKR)
    push_cast at h
    linarith
  have step := ArithmeticCore.E.WindowWeightTheory.isWindowWeight.FiltrationInterpolation.interp (A.bracket2 q) _ _ z' (m : ℝ≥0) _ _ hNormScale hX1 hzBound hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hMainIneq : (m : ℝ) ^ 2 * (8 * (norm2 (C.E.eval2 (0, 1)).centerByFirstMoment / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * TowerAuxiliary.totalZeroEvalDefect A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * TowerAuxiliary.totalZeroEvalDefect A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (norm2 (C.E.eval2 (0, 1)).centerByFirstMoment / k) + 4) ≤
        (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * TowerAuxiliary.totalZeroEvalDefect A C.E q / k) =
        4 * m * (R + 1) * TowerAuxiliary.totalZeroEvalDefect A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt hMainIneq]

end ArithmeticCore.NumberFields.BoxEstimates

end

end
