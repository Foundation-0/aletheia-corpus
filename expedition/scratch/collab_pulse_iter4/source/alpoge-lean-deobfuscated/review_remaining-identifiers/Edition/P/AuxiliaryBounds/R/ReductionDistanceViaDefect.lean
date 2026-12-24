/- Reading edition
Shows evaluation rows commute with ring maps and bounds the squared distance between
reduced and residue generic fibers by a multiple of the summed dimension defects.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.ZeroEstimates.J.JetSymmetricPowerMatrixBounds
public import P.ZeroEstimates.R.ReductionOfExtremesAndTensorSums
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.S.SaturatedFamilyJetPairingLimits
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace ReductionDistance
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem evalRow_map2 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (LocalModels.evalRow x e).map φ = LocalModels.evalRow (φ x.1, φ x.2) e := by
  ext i j
  simp [LocalModels.evalRow, map_mul, map_pow]

theorem dim_map_sub_dim_map_le {K : Type} [CommRing K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) {A B : M.Sub ι} (hAB : A ≤ B) :
    FiniteRankModel.size2 (B.map t) - FiniteRankModel.size2 (A.map t) ≤ FiniteRankModel.size2 B - FiniteRankModel.size2 A := by
  have hA := FiniteRankModel.dim_eq_map_add_ker t A
  have hB := FiniteRankModel.dim_eq_map_add_ker t B
  have hK : FiniteRankModel.size2 (A ⊓ SubmoduleModel.Sub.comap2 t ⊥) ≤ FiniteRankModel.size2 (B ⊓ SubmoduleModel.Sub.comap2 t ⊥) :=
    FiniteRankModel.dim_strictMono.monotone (inf_le_inf_right _ hAB)
  linarith

theorem is_adapted_of_reduction {k : ℕ} (E : h.ExpansionData k) (p : Place2 L) (E' : LocalModels.Data2 (h.A.res p.1.P).M k)
    (hE : E.IsReduction p E') (q : 𝓞 L × 𝓞 L) (hq : E'.IsAdapted (p.1.ι q.1, p.1.ι q.2)) :
    E.IsAdapted ((q.1 : L), (q.2 : L)) := by
  obtain ⟨h0, hMemProp⟩ := hq
  refine ⟨fun h' => h0 ?_, fun v hMem => hMemProp v ?_⟩
  · have h1 : (q.1 : L) = 0 := congrArg Prod.fst h'
    have h2 : (q.2 : L) = 0 := congrArg Prod.snd h'
    have hFstZero : q.1 = 0 := by exact_mod_cast h1
    have h2' : q.2 = 0 := by exact_mod_cast h2
    simp [hFstZero, h2']
  · have hc : (((E.mappedLift v 0 0 * q.1 + E.mappedLift v 0 1 * q.2 : 𝓞 L)) : L) = 0 := by
      have := hMem
      simp only [LocalModels.Data2.ratio_scalar_descends, E.cast v, toF, Matrix.map_apply] at this
      push_cast
      exact this
    have hz : E.mappedLift v 0 0 * q.1 + E.mappedLift v 0 1 * q.2 = 0 := by exact_mod_cast hc
    have := congrArg p.1.ι hz
    simp only [LocalModels.Data2.ratio_scalar_descends, hE.1 v, Matrix.map_apply]
    simpa [map_add, map_mul] using this

theorem sq_mul_rel_le_dist_sq {k : ℕ} (E : h.ExpansionData k) (p : Place2 L) (E' : LocalModels.Data2 (h.A.res p.1.P).M k)
    (hE : E.IsReduction p E') (q : 𝓞 L × 𝓞 L) (n : ℕ) :
    ValuedLattice.rel ((E'.sectionSubmodule n).map (LocalModels.evalRow (p.1.ι q.1, p.1.ι q.2) n))
        ((h.res p).red ((E.sectionSubmodule n).map (LocalModels.evalRow ((q.1 : L), (q.2 : L)) n))) ≤
      FiniteRankModel.size2 (E'.sectionSubmodule n) - FiniteRankModel.size2 (E.sectionSubmodule n) := by
  have hRedLam : (h.res p).red (SupportReduction.lam E.z E.R) = SupportReduction.lam E'.z E.R := by
    simp only [SupportReduction.lam, ReductionData6.red_sigmaTensor]
    congr 1
    funext i
    rw [hE.2.1]
    simp only [LocalExpansionData.restrictValue, ReductionData6.restrictValue, Filtration2.step_map]
  have hΓ := product_le_sections_eq_comap (algebraMap (𝓞 L) L) E.toData2 E.mappedLift (fun v => E.cast v) E.one n
  have hReduction := product_le_sections_eq_comap p.1.ι E' E.mappedLift hE.1 E.one n
  rw [hE.2.2] at hReduction
  have hRedLe : (h.res p).red (E.sectionSubmodule n) ≤ E'.sectionSubmodule n := by
    rw [hΓ, hReduction, ← hRedLam]
    exact ReductionData6.red_inf_comap_le (h.res p) _ _
  have hEvalRowCast : toF (LocalModels.evalRow q n) = LocalModels.evalRow ((q.1 : L), (q.2 : L)) n := evalRow_map2 _ q n
  have hEvalRowMap : (LocalModels.evalRow q n).map p.1.ι = LocalModels.evalRow (p.1.ι q.1, p.1.ι q.2) n := evalRow_map2 _ q n
  have hJX : ((h.res p).red (E.sectionSubmodule n)).map (LocalModels.evalRow (p.1.ι q.1, p.1.ι q.2) n) ≤
      (h.res p).red ((E.sectionSubmodule n).map (LocalModels.evalRow ((q.1 : L), (q.2 : L)) n)) := by
    rw [← hEvalRowCast, ← hEvalRowMap]
    exact (h.res p).red_shift_bounds _ _
  have hJY : ((h.res p).red (E.sectionSubmodule n)).map (LocalModels.evalRow (p.1.ι q.1, p.1.ι q.2) n) ≤
      (E'.sectionSubmodule n).map (LocalModels.evalRow (p.1.ι q.1, p.1.ι q.2) n) := SubmoduleModel.Sub.map_mono2 _ hRedLe
  have hlen := dim_map_sub_dim_map_le (LocalModels.evalRow (p.1.ι q.1, p.1.ι q.2) n) hRedLe
  rw [(h.res p).dim_red] at hlen
  have hmono := FiniteRankModel.dim_strictMono.monotone (le_inf hJY hJX)
  simp only [ValuedLattice.rel, FiniteRankModel.val_eq_dim]
  linarith

theorem dist_sq_reduced_fiber_le_defect {k : ℕ} (E : h.ExpansionData k) (p : Place2 L) (E' : LocalModels.Data2 (h.A.res p.1.P).M k)
    (hE : E.IsReduction p E') (q : 𝓞 L × 𝓞 L) (hq : E'.IsAdapted (p.1.ι q.1, p.1.ι q.2)) :
    dist (h.restrictValue p (E.eval2 ((q.1 : L), (q.2 : L)))) (E'.eval2 (p.1.ι q.1, p.1.ι q.2)) ^ 2 ≤
      4 * E.degree2 * ∑ e ∈ Finset.Icc 1 (2 * E.degree2), (FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e)) := by
  have hoff := is_adapted_of_reduction h E p E' hE q hq
  have hRadiusEq : E'.degree2 = E.degree2 := by
    unfold LocalModels.Data2.degree2
    rw [hE.2.2]
  have hidx : ∀ a, E'.stepIndex a = E.stepIndex a := fun a => by
    unfold LocalModels.Data2.stepIndex
    rw [hRadiusEq]
  have hXs : ∀ a, (h.restrictValue p (E.eval2 ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.sectionSubmodule (E.stepIndex a)).map (LocalModels.evalRow ((q.1 : L), (q.2 : L)) (E.stepIndex a))) := fun a => by
    simp only [LocalExpansionData.restrictValue, ReductionData6.restrictValue, Filtration2.step_map]
    rw [E.eval_step_eq_map hoff a]
  have hStepEq : ∀ a, (E'.eval2 (p.1.ι q.1, p.1.ι q.2)).step a =
      (E'.sectionSubmodule (E.stepIndex a)).map (LocalModels.evalRow (p.1.ι q.1, p.1.ι q.2) (E.stepIndex a)) := fun a => by
    rw [E'.eval_step_eq_map hq a, hidx a]
  have hSupported : Filtration2.SupportedIn (E.eval2 ((q.1 : L), (q.2 : L))) E.degree2 := by
    rw [← E.supportFiltration_eval_of_adapted hoff]
    exact LocalModels.supported_in_of_is_integer_step (E.supportFiltration_eval_boundedBy hoff.1)
  have hWY : Filtration2.SupportedIn (E'.eval2 (p.1.ι q.1, p.1.ι q.2)) E.degree2 := by
    rw [← hRadiusEq, ← E'.supportFiltration_eval_of_adapted hq]
    exact LocalModels.supported_in_of_is_integer_step (E'.supportFiltration_eval_boundedBy hq.1)
  have hReducedStep : ∀ a, (h.restrictValue p (E.eval2 ((q.1 : L), (q.2 : L)))).step a =
      (h.res p).red ((E.eval2 ((q.1 : L), (q.2 : L))).step a) := fun a => by
    simp only [LocalExpansionData.restrictValue, ReductionData6.restrictValue, Filtration2.step_map]
  have hReducedSupported : Filtration2.SupportedIn (h.restrictValue p (E.eval2 ((q.1 : L), (q.2 : L)))) E.degree2 := by
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [hReducedStep, hSupported.low a ha, ReductionData6.red_top2]
    · rw [hReducedStep, hSupported.high a ha, ReductionData6.red_bot2]
  have hFirstMomentEq : (E'.eval2 (p.1.ι q.1, p.1.ι q.2)).mean2 = (h.restrictValue p (E.eval2 ((q.1 : L), (q.2 : L)))).mean2 := by
    rw [← E'.supportFiltration_eval_of_adapted hq, E'.supportFiltration_degree_eq_sum hq.1]
    simp only [LocalExpansionData.restrictValue, ReductionData6.restrictValue, Filtration2.degree_map2]
    rw [← E.supportFiltration_eval_of_adapted hoff, E.supportFiltration_degree_eq_sum hoff.1]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hE.2.1 v]
    simp only [LocalExpansionData.restrictValue, ReductionData6.restrictValue, Filtration2.degree_map2]
  set G : ℕ → ℝ := fun n => ValuedLattice.rel ((E'.sectionSubmodule n).map (LocalModels.evalRow (p.1.ι q.1, p.1.ι q.2) n))
    ((h.res p).red ((E.sectionSubmodule n).map (LocalModels.evalRow ((q.1 : L), (q.2 : L)) n))) with hGEq2
  have hG : ∀ a, ValuedLattice.rel ((E'.eval2 (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.restrictValue p (E.eval2 ((q.1 : L), (q.2 : L)))).step a) = G (E.stepIndex a) := fun a => by
    rw [hXs, hStepEq]
  have hint : ∫ a, ValuedLattice.rel ((E'.eval2 (p.1.ι q.1, p.1.ι q.2)).step a)
      ((h.restrictValue p (E.eval2 ((q.1 : L), (q.2 : L)))).step a) =
      1 * ∑ i ∈ Finset.Ioc (-(E.degree2 : ℤ)) E.degree2, G (E.stepIndex ((i : ℝ) * 1)) := by
    rw [integral_eq_sum_ceil_grid one_pos (r := E.degree2)]
    · simp only [hG]
    · intro a
      rw [hG, hG]
      congr 1
      unfold LocalModels.Data2.stepIndex
      simp [Int.ceil_intCast]
    · intro a ha
      have ha' : a ≤ -(E.degree2 : ℝ) := by linarith
      rw [hWY.low a ha', hReducedSupported.low a ha']
      simp [ValuedLattice.rel]
    · intro a ha
      have ha' : a > (E.degree2 : ℝ) := by linarith
      rw [hWY.high a ha']
      simp [ValuedLattice.rel]
  have hEvalInt : ∀ i : ℤ, E.stepIndex ((i : ℝ) * 1) = ((E.degree2 : ℤ) - i + 1).toNat := fun i => by
    unfold LocalModels.Data2.stepIndex
    simp [Int.ceil_intCast]
  have hsum : ∑ i ∈ Finset.Ioc (-(E.degree2 : ℤ)) E.degree2, G (E.stepIndex ((i : ℝ) * 1)) ≤
      ∑ e ∈ Finset.Icc 1 (2 * E.degree2), (FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e)) := by
    calc ∑ i ∈ Finset.Ioc (-(E.degree2 : ℤ)) E.degree2, G (E.stepIndex ((i : ℝ) * 1))
        ≤ ∑ i ∈ Finset.Ioc (-(E.degree2 : ℤ)) E.degree2, (FiniteRankModel.size2 (E'.sectionSubmodule ((E.degree2 : ℤ) - i + 1).toNat) -
            FiniteRankModel.size2 (E.sectionSubmodule ((E.degree2 : ℤ) - i + 1).toNat)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hEvalInt]
          exact sq_mul_rel_le_dist_sq h E p E' hE q _
      _ = ∑ e ∈ Finset.Icc 1 (2 * E.degree2), (FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e)) := by
          refine Finset.sum_nbij' (fun i => ((E.degree2 : ℤ) - i + 1).toNat) (fun e => (E.degree2 : ℤ) + 1 - e)
            ?_ ?_ ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at hi ⊢
            omega
          · intro e he
            simp only [Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_coe] at he ⊢
            omega
          · intro i hi
            simp only [Finset.mem_Ioc, Finset.mem_coe] at hi
            omega
          · intro e he
            simp only [Finset.mem_Icc, Finset.mem_coe] at he
            omega
          · intro i _
            rfl
  have hRadiusNonneg : (0 : ℝ) ≤ E.degree2 := Nat.cast_nonneg _
  rw [dist_comm]
  calc dist (E'.eval2 (p.1.ι q.1, p.1.ι q.2)) (h.restrictValue p (E.eval2 ((q.1 : L), (q.2 : L)))) ^ 2
      ≤ 2 * E.degree2 * ∫ x, |x.1 - x.2| ∂Filtration2.jointMeasure (E'.eval2 (p.1.ι q.1, p.1.ι q.2))
          (h.restrictValue p (E.eval2 ((q.1 : L), (q.2 : L)))) := (Filtration2.dist_sq_and_norm_sq_sub_le hWY hReducedSupported).1
    _ = 2 * E.degree2 * (2 * (1 * ∑ i ∈ Finset.Ioc (-(E.degree2 : ℤ)) E.degree2, G (E.stepIndex ((i : ℝ) * 1)))) := by
      rw [Filtration2.integral_abs_sub_of_degree_eq hFirstMomentEq, hint]
    _ ≤ 2 * E.degree2 * (2 * (1 * ∑ e ∈ Finset.Icc 1 (2 * E.degree2), (FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e)))) := by
      gcongr
    _ = 4 * E.degree2 * ∑ e ∈ Finset.Icc 1 (2 * E.degree2), (FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e)) := by ring

end ReductionDistance

end ZeroEstimates.Field
