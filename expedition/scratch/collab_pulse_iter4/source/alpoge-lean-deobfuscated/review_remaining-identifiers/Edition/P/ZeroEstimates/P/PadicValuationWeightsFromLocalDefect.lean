/- Reading edition
Constructs nonnegative real weights summing to a saturated-family dimension gap whose
p-adic valuation averages are bounded at every prime by the local map defect of an
evaluation row.
-/

module
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.Auxiliary.C.ConeInputHeightAxiomsPart2
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.F.FrobeniusDataAndSymmetricPowerMatrices
public import P.ZeroEstimates.F.FrobeniusLiftDimensionStepRelationBound

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels

theorem exists_weights_padicVal_le_defect {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.IsAdapted (intPairToRat p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.degree2) :
    ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧ ∑ v, c v = FiniteRankModel.size2 (E.shiftPreimageFamily e e) - FiniteRankModel.size2 (E.sectionSubmodule e) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.localMapDefect ℓ (evalRow p e) (E.sectionSubmodule e) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  have key : ∀ m : Multiset (Fin k), ∃ c : Fin k → ℝ, (∀ v, 0 ≤ c v) ∧
      ∑ v, c v = FiniteRankModel.size2 (formSpan2 E.toData2 (d + 1) m (d + 1)) - FiniteRankModel.size2 (E.sectionSubmodule (d + 1)) ∧
      E.sectionSubmodule (d + 1) ≤ formSpan2 E.toData2 (d + 1) m (d + 1) ∧
      ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.placeImage ℓ (formSpan2 E.toData2 (d + 1) m (d + 1))).map (evalRow p (d + 1)))
          ((A.placeImage ℓ (E.sectionSubmodule (d + 1))).map (evalRow p (d + 1))) := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      refine ⟨0, fun _ => le_rfl, ?_, ?_, fun ℓ => ?_⟩
      · simp [formSpan_zero]
      · rw [formSpan_zero]
      · simp
    | cons v m ih =>
      obtain ⟨c, hc0, hcs, hle, hrel⟩ := ih
      have hLeCons : formSpan2 E.toData2 (d + 1) m (d + 1) ≤ formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1) :=
        formSpan_le_cons E.toData2 (by omega) v
      have hlg := FiniteRankModel.dim_mono hLeCons
      set Δ : ℝ := FiniteRankModel.size2 (formSpan2 E.toData2 (d + 1) (v ::ₘ m) (d + 1)) -
        FiniteRankModel.size2 (formSpan2 E.toData2 (d + 1) m (d + 1)) with hΔ
      have hDeltaNonneg : 0 ≤ Δ := by rw [hΔ]; linarith
      refine ⟨fun w => c w + if w = v then Δ else 0, fun w => ?_, ?_, hle.trans hLeCons, fun ℓ => ?_⟩
      · show 0 ≤ c w + (if w = v then Δ else 0)
        split_ifs <;> linarith [hc0 w]
      · rw [Finset.sum_add_distrib, hcs, Finset.sum_ite_eq' Finset.univ v, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ v)), hΔ]
        ring
      · have hAtEll := padicVal_mul_dim_step_le_rel_evalRow E hp hoff ℓ d v m
        have hb01 := ((A.placeImage ℓ).monotone hLeCons)
        have hLiftMono := ((A.placeImage ℓ).monotone hle)
        have hsplit := MeasuredSystem.rel_eq_rel_sup_add_rel_inf (A.pl ℓ).T.toMeasuredSystem
          (SubmoduleModel.Sub.map_mono2 (evalRow p (d + 1)) (hLiftMono.trans hb01))
          ((A.placeImage ℓ (formSpan2 E.toData2 (d + 1) m (d + 1))).map (evalRow p (d + 1)))
        rw [sup_eq_left.2 (SubmoduleModel.Sub.map_mono2 _ hb01), sup_eq_right.2 (SubmoduleModel.Sub.map_mono2 _ hLiftMono),
          inf_eq_right.2 (SubmoduleModel.Sub.map_mono2 _ hb01), inf_eq_left.2 (SubmoduleModel.Sub.map_mono2 _ hLiftMono)] at hsplit
        rw [hsplit]
        have hsum : ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * (c w + if w = v then Δ else 0) =
            (padicValInt ℓ (E.u v p) : ℝ) * Δ + ∑ w, (padicValInt ℓ (E.u w p) : ℝ) * c w := by
          simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq' Finset.univ v,
            Finset.mem_univ, ite_true]
          ring
        rw [hsum]
        exact ENNReal.ofReal_add_le.trans (add_le_add hAtEll (hrel ℓ))
  obtain ⟨c, hc0, hcs, -, hrel⟩ := key (radiusMultiset E.toData2)
  rw [formSpan_radiusMultiset E.toData2 (by omega)] at hcs hrel
  refine ⟨c, hc0, hcs, fun ℓ => (hrel ℓ).trans ?_⟩
  unfold ArithmeticModel.localMapDefect
  apply MeasuredSystem.rel_mono_left (A.pl ℓ).T.toMeasuredSystem
  calc (A.placeImage ℓ (E.shiftPreimageFamily (d + 1) (d + 1))).map (evalRow p (d + 1))
      ≤ A.placeImage ℓ ((E.shiftPreimageFamily (d + 1) (d + 1)).map (intMatrixCast ℚ (evalRow p (d + 1)))) := A.map_frobenius_lift2 ℓ _ _
    _ = A.placeImage ℓ ((E.sectionSubmodule (d + 1)).map (intMatrixCast ℚ (evalRow p (d + 1)))) := by
      rw [IntegralEvaluation.cast_evalRow_rat, ← E.eval_generatedFamily_eq_diagonal (d + 1) hoff.1, E.eval_generatedFamily_off_support (d + 1) hoff]

end ZeroEstimates
