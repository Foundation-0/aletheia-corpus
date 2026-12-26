/- Reading edition
Defines a Frobenius evaluation defect, bounds it by family growth, and integrates a
valuation-weighted estimate to control truncated local pairings of saturated filtrations.
-/

module

public import P.AuxiliaryBounds.J.JetDefectsUnderChartMatrices
public import P.AuxiliaryBounds.C.CenteredFiltrationPairingConcavity
import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems
import P.Auxiliary.S.SaturatedFiltrationIntegrals
import P.Auxiliary.F.FirstMomentIntegralFormula
import P.Auxiliary.S.ShiftCalculusOnClosedSubobjects
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.F.FiltrationPairingAndOpposites
import P.Auxiliary.L.LocalHeightsUnderMatrixOperations

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

def frobeniusEvaluationDefect (𝔟 : SaturatedFamily A.M) (s : ℤ) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, ((A.pl P).T.rel (A.placeImage P (𝔟.eval2 ((s : ℚ), 1)))
    ((A.placeImage P (𝔟.b e)).map (EvaluationDefects.ev s e) ⊔ (A.pl P).T.scale2 E (A.placeImage P (𝔟.eval2 ((s : ℚ), 1))))).toReal

theorem frobeniusEvaluationDefect_nonneg (𝔟 : SaturatedFamily A.M) (s : ℤ) (E : ℝ) : 0 ≤ frobeniusEvaluationDefect P 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem evaluationDefect_le_mul_growthRate (𝔟 : SaturatedFamily A.M) (s : ℤ) {E : ℝ} (hE : 0 ≤ E) : frobeniusEvaluationDefect P 𝔟 s E ≤ E * 𝔟.growthRate := by
  set T := (A.pl P).T
  set I := A.placeImage P (𝔟.eval2 ((s : ℚ), 1))
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.pure2 P (𝔟.eval2 ((s : ℚ), 1))
  have hrk : T.growthRate I = 𝔟.growthRate := by rw [hpure.2, SaturatedFamily.dim_eval_eq_growthRate 𝔟 hp]
  have hRelTensorPow : T.rel I (T.scale2 E I) = ENNReal.ofReal (E * 𝔟.growthRate) := by
    have h := EvaluationDefects.rel_add_rel_eq_mul_growth_rate (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.rel_eq_zero_of_le bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      ((A.placeImage P (𝔟.b e)).map (EvaluationDefects.ev s e) ⊔ T.scale2 E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I ((A.placeImage P (𝔟.b 0)).map (EvaluationDefects.ev s 0) ⊔ T.scale2 E I) ≤ T.rel I (T.scale2 E I) :=
    MeasuredSystem2.rel_anti_right _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.growthRate := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.scale2 E I)).toReal := ENNReal.toReal_mono (by rw [hRelTensorPow]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.growthRate := by rw [hRelTensorPow, ENNReal.toReal_ofReal hnn]

theorem evaluationDefect_const_top (s : ℤ) (E : ℝ) : frobeniusEvaluationDefect P (SaturatedFamily.const (⊤ : A.M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (frobeniusEvaluationDefect_nonneg P _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      ((A.pl P).T.rel (A.placeImage P ((SaturatedFamily.const (⊤ : A.M.Sub Unit)).eval2 ((s : ℚ), 1)))
        ((A.placeImage P ((SaturatedFamily.const (⊤ : A.M.Sub Unit)).b e)).map (EvaluationDefects.ev s e) ⊔
          (A.pl P).T.scale2 E (A.placeImage P ((SaturatedFamily.const (⊤ : A.M.Sub Unit)).eval2 ((s : ℚ), 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  set t : Matrix Unit (Fin 1) ℤ := EvaluationDefects.ev s 1 with ht
  set r : Matrix (Fin 1) Unit ℤ := Matrix.of fun _ _ => 1 with hr
  have hRMulT : r * t = 1 := by
    ext i j
    fin_cases i; fin_cases j
    rw [Matrix.mul_apply]
    simp [hr, ht, EvaluationDefects.ev_apply]
  have hCastMulInv : intMatrixCast ℚ t * intMatrixCast ℚ r = 1 := by
    ext i j
    obtain ⟨⟩ := i; obtain ⟨⟩ := j
    rw [Matrix.mul_apply]
    simp [hr, ht, EvaluationDefects.ev_apply, intMatrixCast]
  have hTopLe : (⊤ : A.M.Sub Unit) ≤ ArithmeticModel.mapIntMatrix t ⊤ := by
    calc (⊤ : A.M.Sub Unit) = SubmoduleModel.Sub.map (intMatrixCast ℚ t * intMatrixCast ℚ r) ⊤ := by rw [hCastMulInv, SubmoduleModel.Sub.map_one2]
      _ = SubmoduleModel.Sub.map (intMatrixCast ℚ t) (SubmoduleModel.Sub.map (intMatrixCast ℚ r) ⊤) := by rw [SubmoduleModel.Sub.map_map2]
      _ ≤ ArithmeticModel.mapIntMatrix t ⊤ := SubmoduleModel.Sub.map_mono2 _ le_top
  have hsplit := ArithmeticModel.lift_map_of_left_inverse (A := A) (ℓ := P) hRMulT (⊤ : A.M.Sub (Fin 1))
  rw [SaturatedFamily.eval_const2, SaturatedFamily.const_top_apply, ← hsplit]
  have hle : A.placeImage P (⊤ : A.M.Sub Unit) ≤ A.placeImage P (ArithmeticModel.mapIntMatrix t ⊤) := (A.placeImage P).monotone hTopLe
  rw [(A.pl P).T.rel_eq_zero_of_le (le_sup_of_le_left hle)]
  simp

theorem evaluationDefect_const_bot (s : ℤ) (E : ℝ) : frobeniusEvaluationDefect P (SaturatedFamily.const (⊥ : A.M.Sub Unit)) s E = 0 := by
  unfold frobeniusEvaluationDefect
  simp only [SaturatedFamily.eval_const2, ArithmeticModel.lift_bot]
  simp [(A.pl P).T.rel_eq_zero_of_le bot_le]

theorem finite_step_range_of_integerStep {K : Type} [Field K] {M : FiniteRankModel.{0} K} {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) :
    (Set.range z.step).Finite := by
  classical
  refine ((Finset.Icc (-(R : ℤ)) (R + 1)).image fun i : ℤ => z.step (i : ℝ)).finite_toSet.subset ?_
  rintro _ ⟨a, rfl⟩
  simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
  rw [hz.1 a]
  by_cases h1 : ⌈a⌉ ≤ -(R : ℤ)
  · refine ⟨-(R : ℤ), ⟨le_rfl, by omega⟩, ?_⟩
    have hle : ((⌈a⌉ : ℤ) : ℝ) ≤ ((-(R : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
    have e1 : z.step (((-(R : ℤ)) : ℤ) : ℝ) = ⊤ := by simpa using hz.2.1
    rw [e1]
    exact (top_le_iff.1 (e1 ▸ z.anti hle)).symm
  by_cases h2 : (R : ℤ) + 1 ≤ ⌈a⌉
  · refine ⟨(R : ℤ) + 1, ⟨by omega, le_rfl⟩, ?_⟩
    have hle : (((R : ℤ) + 1 : ℤ) : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
    have e1 : z.step ((((R : ℤ) + 1 : ℤ)) : ℝ) = ⊥ := by simpa using hz.2.2
    rw [e1]
    exact (le_bot_iff.1 (e1 ▸ z.anti hle)).symm
  · exact ⟨⌈a⌉, ⟨by omega, by omega⟩, rfl⟩

theorem valuation_mul_corrected_pairing_le {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) {s u : ℤ} (hsu : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : IsIntegerStep z R) :
    (padicValInt P (s - u) : ℝ) * (𝔟.truncatedLocalPairing (shear6 u) z R - z.mean2 * 𝔟.growthRate - frobeniusEvaluationDefect P 𝔟 s (2 * R)) ≤
      A.localHeight P (𝔟.eval2 ((s : ℚ), 1)) ((A.pl P).nu2 ((padicValInt P (s - u) : ℝ≥0) • z)) := by
  classical
  set T := (A.pl P).T with hT
  set n := 2 * R with hn
  set placeBelow : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with hValuationDef
  have hSubNeZero3 : s - u ≠ 0 := sub_ne_zero.2 hsu
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 hSubNeZero3) hd
  set I := A.placeImage P (𝔟.eval2 ((s : ℚ), 1)) with hI
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := A.pure2 P (𝔟.eval2 ((s : ℚ), 1))
  have hrk : T.growthRate I = 𝔟.growthRate := by rw [hpure.2, SaturatedFamily.dim_eval_eq_growthRate 𝔟 hp]
  have hILePow : I ≤ T.o.pow Unit := hpure.1.2.1
  have hg : (shear6 u).det ≠ 0 := by simp [shear6, Matrix.det_fin_two]
  set transformedSub : A.M.Sub (Fin n) := 𝔟.jets (shear6 u) n with hComponents3
  have hN : ArithmeticModel.mapIntMatrix (EvaluationDefects.shift n) transformedSub ≤ transformedSub := by
    rw [ArithmeticModel.mapIntMatrix, EvaluationDefects.cast_shift]
    exact SaturatedFamily.map_poly_jets_le 𝔟 hg Polynomial.X n
  have hDimJet : FiniteRankModel.size2 transformedSub = n * 𝔟.growthRate := SaturatedFamily.val_jet 𝔟 hg n
  have hfin : (Set.range z.step).Finite := finite_step_range_of_integerStep hz
  let U : ℕ → A.M.Sub Unit := fun i => z.step ((R : ℝ) - (i : ℝ))
  have mono : Monotone U := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact z.anti (by linarith)
  have top : U n = ⊤ := by
    have hc : (R : ℝ) - ((2 * R : ℕ) : ℝ) = -(R : ℝ) := by push_cast; ring
    simp only [U, hn, hc]
    exact hz.2.1
  have hqr : ((placeBelow : ℝ≥0) : ℝ) = (padicValInt P (s - u) : ℝ) := by simp [hValuationDef]
  have hnq : ∀ i : ℕ, T.scale2 ((i : ℝ) * (padicValInt P (s - u) : ℝ)) (A.placeImage P (U i)) ≤
      T.scale2 ((R : ℝ) * (placeBelow : ℝ)) ((A.pl P).lubMap (placeBelow • z)).pt.1 := by
    intro i
    have h' := EvaluationDefects.scaled_step_lift_le_scaled_point (A.pl P) hfin placeBelow (R : ℝ) (i : ℝ)
    rw [A.embeddingEq, ← hqr]
    exact h'
  set N := T.scale2 ((R : ℝ) * (placeBelow : ℝ)) ((A.pl P).lubMap (placeBelow • z)).pt.1 with hNEq3
  set Y := T.scale2 ((n : ℝ) * (padicValInt P (s - u) : ℝ)) (T.o.pow Unit) with hYDef
  have hYLeN : Y ≤ N := by
    have h' := hnq n
    rwa [top, ArithmeticModel.lift_top2] at h'
  have hEvalBound := EvaluationDefects.eval_rel_bound_of_shift_stable P hSubNeZero3 mono top hnq hN
  set evImage := SubmoduleModel.Sub.map (EvaluationDefects.ev (s - u) n) (A.placeImage P transformedSub) with hCAgreement
  have key : ∀ e : ℕ, T.rel I N ≤ (padicValInt P (s - u) : ENNReal) *
      T.rel I ((A.placeImage P (𝔟.b e)).map (EvaluationDefects.ev s e) ⊔ T.scale2 (2 * R) I) + T.rel evImage N := by
    intro e
    set F' : Matrix (Fin e) (Fin e) ℤ := LocalModels.symPowMatrix !![1, u; 0, 1] e with hF'
    set G' : A.M.Sub (Fin e) := ArithmeticModel.mapIntMatrix F' (𝔟.b e) with hG'
    have hFMatrix : intMatrixCast ℚ F' = LocalModels.symPowMatrix !![1, (u : ℚ); 0, 1] e := by
      have hm : (!![1, u; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ) = !![1, (u : ℚ); 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← hm, ← LocalModels.map_symPowMatrix]
      rfl
    have hMatInv : (!![1, (u : ℚ); 0, 1] : Matrix (Fin 2) (Fin 2) ℚ) * shear6 u = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [shear6]
    have hMapG : SubmoduleModel.Sub.map (LocalModels.symPowMatrix (shear6 u) e) G' = 𝔟.b e := by
      rw [hG', ArithmeticModel.mapIntMatrix, hFMatrix, SubmoduleModel.Sub.map_map2, ← LocalModels.symPowMatrix_mul, hMatInv, LocalModels.symPowMatrix_one, SubmoduleModel.Sub.map_one2]
    have hIndexJ : ArithmeticModel.mapIntMatrix (LocalModels.trunc ℤ n e) G' ≤ transformedSub := by
      have hGLeComap : G' ≤ SubmoduleModel.Sub.comap2 (LocalModels.symPowMatrix (shear6 u) e) (𝔟.b e) := by
        rw [← SubmoduleModel.Sub.map_le_iff_le_comap2, hMapG]
      rw [ArithmeticModel.mapIntMatrix, EvaluationDefects.cast_trunc]
      exact le_trans (SubmoduleModel.Sub.map_mono2 _ hGLeComap) (le_iSup (fun e' =>
        SubmoduleModel.Sub.map (LocalModels.trunc ℚ n e') (SubmoduleModel.Sub.comap2 (LocalModels.symPowMatrix (shear6 u) e') (𝔟.b e'))) e)
    have hEvShift : EvaluationDefects.ev (s - u) e * F' = EvaluationDefects.ev s e := by
      rw [hF']
      erw [LocalModels.evalRow_mul_symPowMatrix]
      congr 1
      simp
    have h2 : SubmoduleModel.Sub.map (EvaluationDefects.ev s e) (A.placeImage P (𝔟.b e)) ≤ SubmoduleModel.Sub.map (EvaluationDefects.ev (s - u) e) (A.placeImage P G') := by
      rw [← hEvShift, ← SubmoduleModel.Sub.map_map2]
      exact SubmoduleModel.Sub.map_mono2 _ (A.map_frobenius_lift2 P F' (𝔟.b e))
    have h3 := EvaluationDefects.map_ev_le_of_trunc_le P hSubNeZero3 hIndexJ
    set evImageS := SubmoduleModel.Sub.map (EvaluationDefects.ev s e) (A.placeImage P (𝔟.b e)) with hAction2
    have hMemC : evImageS ∈ T.C Unit := T.mapMem _ _ (A.pure2 P (𝔟.b e)).1.1
    have t1 : T.rel I N ≤ T.rel I (evImageS ⊔ T.scale2 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) +
        T.rel (evImageS ⊔ T.scale2 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N :=
      MeasuredSystem.rel_triangle _ _ _ _
    have hTensorLeN : T.scale2 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I ≤ N := by
      refine le_trans ?_ hYLeN
      have e1 : ((padicValInt P (s - u) : ℕ) : ℝ) * (2 * R : ℝ) = (n : ℝ) * (padicValInt P (s - u) : ℝ) := by
        simp [hn]; ring
      rw [hYDef, e1]
      exact (T.shift_le_shift_iff _ hpure.1.1 T.base_pow_mem_closed).2 hILePow
    have t2 : T.rel (evImageS ⊔ T.scale2 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N ≤ T.rel evImage N := by
      calc _ ≤ T.rel evImageS N + T.rel (T.scale2 ((padicValInt P (s - u) : ℕ) * (2 * R : ℝ)) I) N := by
            simpa using MeasuredSystem2.rel_sup_le_add _ evImageS N _ N
        _ = T.rel evImageS N := by rw [T.rel_eq_zero_of_le hTensorLeN, add_zero]
        _ ≤ T.rel (evImage ⊔ Y) N := MeasuredSystem2.rel_mono_left _ (h2.trans h3) N
        _ ≤ T.rel evImage N + T.rel Y N := by simpa using MeasuredSystem2.rel_sup_le_add _ evImage N Y N
        _ = T.rel evImage N := by rw [T.rel_eq_zero_of_le hYLeN, add_zero]
    have hEvalAux := EvaluationDefects.rel_scaled_nat_mul_le (T := T) hpure.1.1 hMemC (by positivity : (0 : ℝ) ≤ 2 * R)
      (padicValInt P (s - u))
    calc T.rel I N ≤ _ := t1
      _ ≤ _ := add_le_add hEvalAux t2
      _ = _ := rfl
  have hGrowthNonneg : 0 ≤ 𝔟.growthRate := by rw [← hrk]; exact ENNReal.toReal_nonneg
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have hwPos : 0 < w := by rw [hw]; exact_mod_cast hw1
  set dimMeet := FiniteRankModel.size2 (transformedSub ⊓ LocalModels.productSub fun j : Fin n => U j) with hDimMeetDef
  have hRelNeTop : T.rel evImage N ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add hEvalBound)
  have hRelBound : (T.rel evImage N).toReal ≤ w * (2 * R * 𝔟.growthRate - dimMeet) := by
    have e2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEvalBound
    rw [ENNReal.toReal_add hRelNeTop ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at e2
    have hn' : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
    rw [hDimJet, hn'] at e2
    have h1 := le_max_left (w * dimMeet) 0
    have h2 : max (w * (2 * R * 𝔟.growthRate)) 0 = w * (2 * R * 𝔟.growthRate) := max_eq_left (by positivity)
    rw [h2] at e2
    nlinarith
  have hRatioBound : ∀ e : ℕ, ((T.rel I N).toReal - w * (2 * R * 𝔟.growthRate - dimMeet)) / w ≤
      (T.rel I ((A.placeImage P (𝔟.b e)).map (EvaluationDefects.ev s e) ⊔ T.scale2 (2 * R) I)).toReal := by
    intro e
    have hte : T.rel I ((A.placeImage P (𝔟.b e)).map (EvaluationDefects.ev s e) ⊔ T.scale2 (2 * R) I) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (MeasuredSystem2.rel_anti_right _ _ le_sup_right)
      have h' := EvaluationDefects.rel_add_rel_eq_mul_growth_rate (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I)
        (by positivity : (0 : ℝ) ≤ 2 * R)
      rw [bot_sup_eq, T.rel_eq_zero_of_le bot_le, add_zero] at h'
      rw [h']
      exact ENNReal.ofReal_ne_top
    have hm : (padicValInt P (s - u) : ENNReal) *
        T.rel I ((A.placeImage P (𝔟.b e)).map (EvaluationDefects.ev s e) ⊔ T.scale2 (2 * R) I) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hte
    have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, hRelNeTop⟩) (key e)
    rw [ENNReal.toReal_add hm hRelNeTop, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hk
    rw [div_le_iff₀ hwPos, mul_comm]
    linarith
  have hτ : ((T.rel I N).toReal - w * (2 * R * 𝔟.growthRate - dimMeet)) / w ≤ frobeniusEvaluationDefect P 𝔟 s (2 * R) :=
    le_ciInf hRatioBound
  have hτ' : (T.rel I N).toReal ≤ w * (2 * R * 𝔟.growthRate - dimMeet) + w * frobeniusEvaluationDefect P 𝔟 s (2 * R) := by
    rw [div_le_iff₀ hwPos] at hτ
    linarith [mul_comm (frobeniusEvaluationDefect P 𝔟 s (2 * R)) w]
  have hb : ((R : ℝ) - z.mean2) * (placeBelow : ℝ) * T.growthRate I - (T.rel I N).toReal ≤
      T.heightAt I ((A.pl P).nu2 (placeBelow • z)).pt.1 := EvaluationDefects.first_moment_rel_le_height (A.pl P) hpure.1 z placeBelow (R : ℝ)
  rw [hqr, hrk] at hb
  have hcon : 𝔟.truncatedLocalPairing (shear6 u) z R = dimMeet - R * 𝔟.growthRate := rfl
  show w * (𝔟.truncatedLocalPairing (shear6 u) z R - z.mean2 * 𝔟.growthRate - frobeniusEvaluationDefect P 𝔟 s (2 * R)) ≤
    T.heightAt I ((A.pl P).nu2 (placeBelow • z)).pt.1
  rw [hcon]
  calc w * (dimMeet - R * 𝔟.growthRate - z.mean2 * 𝔟.growthRate - frobeniusEvaluationDefect P 𝔟 s (2 * R))
      = ((R : ℝ) - z.mean2) * w * 𝔟.growthRate -
          (w * (2 * R * 𝔟.growthRate - dimMeet) + w * frobeniusEvaluationDefect P 𝔟 s (2 * R)) := by ring
    _ ≤ ((R : ℝ) - z.mean2) * w * 𝔟.growthRate - (T.rel I N).toReal := by linarith
    _ ≤ _ := hb

theorem evaluationDefect_integrable (c : SaturatedFiltration A.M) (s : ℤ) (E : ℝ) :
    MeasureTheory.Integrable fun a => frobeniusEvaluationDefect P (c.step a) s E := by
  have h := LocalModels.DataLemmas.integrable_step c (fun 𝔟 => frobeniusEvaluationDefect P 𝔟 s E) (evaluationDefect_const_bot P s E)
    (evaluationDefect_const_top P s E)
  simpa using h

theorem corrected_truncated_pairing_le (c : SaturatedFiltration A.M) {s u : ℤ} (hsu : s ≠ u) (hP : ((P : ℕ) : ℤ) ∣ s - u)
    {z : A.M.F} {R : ℕ} (hz : IsIntegerStep z R) :
    c.truncatedLocalPairing (shear6 u) z R - z.mean2 * (c.eval2 ((s : ℚ), 1)).mean2 - ∫ a, frobeniusEvaluationDefect P (c.step a) s (2 * R) ≤
      (A.pl P).b (c.eval2 ((s : ℚ), 1)) ((A.pl P).nu2 z) := by
  classical
  set p : ℚ × ℚ := ((s : ℚ), 1) with hpDef
  have hp : p ≠ 0 := by simp [hpDef, Prod.ext_iff]
  have hSubNeZero3 : s - u ≠ 0 := sub_ne_zero.2 hsu
  have hw1 : 1 ≤ padicValInt P (s - u) := by
    have hd : (P : ℕ) ∣ (s - u).natAbs := Int.natCast_dvd.1 hP
    exact one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.2 hSubNeZero3) hd
  set placeBelow : ℝ≥0 := (padicValInt P (s - u) : ℝ≥0) with hValuationDef
  set w : ℝ := (padicValInt P (s - u) : ℝ) with hw
  have hwPos : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((placeBelow : ℝ≥0) : ℝ) = w := by simp [hValuationDef, hw]
  have hm : mass2 (A.M.Sub Unit) = 1 := AuxiliaryTheory.PrimeCoordinates.mass_sub_eq_one A
  set y := c.eval2 p with hy
  have hStepFiber : ∀ a, y.step a = (c.step a).eval2 p := fun a => IsFiltration.toFiltration_step _ a
  have hRangeFinite : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : SaturatedFamily A.M => 𝔟.eval2 p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (hStepFiber a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := (A.pl P).nu2 (placeBelow • z) with hnNonneg
  have hPlZero : (A.pl P).volume3 n0 = 0 := ((A.pl P).center_properties (placeBelow • z) 0).2.1
  have hg : (shear6 u).det ≠ 0 := by simp [shear6, Matrix.det_fin_two]
  set f : SaturatedFamily A.M → ℝ := fun 𝔟 =>
    𝔟.truncatedLocalPairing (shear6 u) z R - z.mean2 * 𝔟.growthRate - frobeniusEvaluationDefect P 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).truncatedLocalPairing (shear6 u) z R - if a < 0 then z.mean2 else 0 :=
    LocalModels.DataLemmas.integrable_step c (fun 𝔟 => 𝔟.truncatedLocalPairing (shear6 u) z R)
      (by simp only [LocalModels.DataLemmas.truncated_local_pairing_const hg hz, Filtration2.indicator_bot, gram_zero_left4])
      (by simp only [LocalModels.DataLemmas.truncated_local_pairing_const hg hz, Filtration2.inner_indicator_top])
  have hI2 := Filtration2.integrable_val_step_sub y
  have hIntegrand := evaluationDefect_integrable P c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).truncatedLocalPairing (shear6 u) z R - if a < 0 then z.mean2 else 0) -
        z.mean2 * (ValuedLattice.val (y.step a) - if a < 0 then mass2 (A.M.Sub Unit) else 0) -
          frobeniusEvaluationDefect P (c.step a) s (2 * R) := by
    funext a
    rw [hStepFiber a, FiniteRankModel.val_eq_dim, SaturatedFamily.dim_eval_eq_growthRate _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have hIndexJ : MeasureTheory.Integrable fun a =>
      ((c.step a).truncatedLocalPairing (shear6 u) z R - if a < 0 then z.mean2 else 0) -
        z.mean2 * (ValuedLattice.val (y.step a) - if a < 0 then mass2 (A.M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have hIntegralEq : ∫ a, f (c.step a) =
      c.truncatedLocalPairing (shear6 u) z R - z.mean2 * y.mean2 - ∫ a, frobeniusEvaluationDefect P (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub hIndexJ hIntegrand,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← Filtration2.firstMoment_eq_integral]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact hIndexJ.sub hIntegrand
  have hgint : MeasureTheory.Integrable fun a => A.localHeight P ((c.step a).eval2 p) n0 := by
    have h' := LocalModels.DataLemmas.integrable_step c (fun 𝔟 => A.localHeight P (𝔟.eval2 p) n0)
      (by simp only [SaturatedFamily.eval_const2]; exact ArithmeticModel.localHeight_bot P n0)
      (by simp only [SaturatedFamily.eval_const2]; exact ArithmeticModel.localHeight_top_of_volume_zero P hPlZero)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have hPointwise2 : ∀ a, w * f (c.step a) ≤ A.localHeight P ((c.step a).eval2 p) n0 :=
    fun a => valuation_mul_corrected_pairing_le P (c.deg a) hsu hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, A.localHeight P ((c.step a).eval2 p) n0 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint hPointwise2
  rw [MeasureTheory.integral_const_mul, hIntegralEq] at hmono
  have hby : (A.pl P).b y n0 = ∫ a, A.localHeight P ((c.step a).eval2 p) n0 := by
    rw [ArithmeticModel.b_eq_integral_localHeight P hRangeFinite hPlZero]
    simp_rw [hStepFiber]
  rw [← hby] at hmono
  have hBCentered : ∀ n, (A.pl P).b y n = (A.pl P).b y.center2 n := fun n => by
    have h' := (A.pl P).busemann_smul_shift 1 (-y.mean2) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have hNuCentered : ∀ (x : A.M.F) (t : ℝ≥0), (A.pl P).nu2 (t • x) = (A.pl P).nu2 (t • x.center2) := by
    intro x t
    show (A.pl P).lubMap (t • x).center2 = (A.pl P).lubMap (t • x.center2).center2
    rw [Filtration2.truncation_smul, Filtration2.truncation_smul, Filtration2.truncation_idempotent hm]
  have hy0 : y.center2.mean2 = 0 := Filtration2.degree_truncation hm y
  have hx0 : (placeBelow • z.center2).mean2 = 0 := by rw [Filtration2.degree_smul, Filtration2.degree_truncation hm, mul_zero]
  have hOneLeScale : (1 : ℝ≥0) ≤ placeBelow := by rw [hValuationDef]; exact_mod_cast hw1
  have hInvLeOne : placeBelow⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeScale
  have hPlBound := mul_pairing_le_pairing_smul (A.pl P) hy0 hx0 hInvLeOne
  have hScaleNeZero : placeBelow ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hOneLeScale)
  have hInvSmul2 : placeBelow⁻¹ • placeBelow • z.center2 = z.center2 := by rw [smul_smul, inv_mul_cancel₀ hScaleNeZero, one_smul]
  rw [hInvSmul2] at hPlBound
  have e1 : (A.pl P).b y n0 = (A.pl P).b y.center2 ((A.pl P).nu2 (placeBelow • z.center2)) := by
    rw [hBCentered, hnNonneg, hNuCentered]
  have e2 : (A.pl P).b y ((A.pl P).nu2 z) = (A.pl P).b y.center2 ((A.pl P).nu2 z.center2) := by
    rw [hBCentered]
    have h' := hNuCentered z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have hCoeInv : ((placeBelow⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [hCoeInv, ← e1] at hPlBound
  calc _ = 1 / w * (w * (c.truncatedLocalPairing (shear6 u) z R - z.mean2 * y.mean2 -
          ∫ a, frobeniusEvaluationDefect P (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * (A.pl P).b y n0 := by gcongr
    _ ≤ _ := hPlBound

end ZeroEstimates
