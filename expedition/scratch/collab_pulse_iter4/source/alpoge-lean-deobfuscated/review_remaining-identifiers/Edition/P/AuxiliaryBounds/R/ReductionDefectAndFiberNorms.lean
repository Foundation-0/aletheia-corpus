/- Reading edition
Relates reduction of filtrations and subobjects modulo primes, shows the dimension defect
is nonnegative, and expresses the reduced generic fiber norm as the original norm plus
twice the defect.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.ZeroEstimates.J.JetSymmetricPowerMatrixBounds
public import P.AuxiliaryBounds.R.ReductionOfSubobjectsModuloPrimes
public import P.AuxiliaryBounds.R.ReductionDistanceViaDefect
public import P.AuxiliaryBounds.J.JetIndexCountAndLocalEvaluationBounds
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.R.RelativeSizeCalculusDimension

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem res_red_eq_reduceSub (p : Place2 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : h.W.M.Sub κ) :
    (h.res p).red S = h.reduceSub2 p.1.ι S :=
  h.approx9 p S

theorem reduceFiltration_step (p : Place2 L) (y : h.W.M.F) (a : ℝ) : (h.restrictValue p y).step a = (h.res p).red (y.step a) := by
  simp only [LocalExpansionData.restrictValue, ReductionData6.restrictValue, Filtration2.step_map]

theorem reduceSub_sigmaTensor_le {J : Type} [Fintype J] [DecidableEq J] (P : Nat.Primes) (ι : 𝓞 L →+* algClosureZMod P)
    (A : J → h.W.M.Sub Unit) : h.reduceSub2 ι (LocalModels.productSub A) ≤ LocalModels.productSub fun j => h.reduceSub2 ι (A j) := by
  unfold LocalModels.productSub
  refine le_iInf fun j => (h.reduceSub_mono ι (iInf_le _ j)).trans ?_
  have h4 := h.reduceSub_inf_comap_le ι (fun (_ : Unit) (i : J) => if i = j then (1 : 𝓞 L) else 0) (⊤ : h.W.M.Sub J) (A j)
  rw [top_inf_eq] at h4
  convert h4.trans inf_le_right using 3
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, toF, Matrix.map, Matrix.of_apply]
  · congr 1
    ext a b
    by_cases hb : b = j <;> simp [hb, Matrix.map, Matrix.of_apply]

theorem isReduction_unique {k : ℕ} (E : h.ExpansionData k) (p : Place2 L) {E₁ E₂ : LocalModels.Data2 (h.A.res p.1.P).M k}
    (h₁ : E.IsReduction p E₁) (h₂ : E.IsReduction p E₂) : E₁ = E₂ := by
  rcases E₁ with ⟨g, dt, ap, z, R, it⟩
  rcases E₂ with ⟨g', gData, ap', z', R', it'⟩
  obtain ⟨hg1, hZFirst, hR1⟩ := h₁
  obtain ⟨hg2, hz2, hRSecond⟩ := h₂
  have e1 : g = g' := funext fun v => (hg1 v).trans (hg2 v).symm
  have e2 : z = z' := funext fun v => (hZFirst v).trans (hz2 v).symm
  have hREq : R = R' := hR1.trans hRSecond.symm
  subst e1 e2 hREq
  rfl

theorem sum_Icc_one_eq_sum_range_succ (n : ℕ) (f : ℕ → ℝ) : ∑ e ∈ Finset.Icc 1 n, f e = ∑ e ∈ Finset.range n, f (e + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

def dimensionDefect2 {k : ℕ} {K : Type} [Field K] {M' : FiniteRankModel.{0} K} (E : h.ExpansionData k) (E' : LocalModels.Data2 M' k) : ℝ :=
  ∑ e ∈ Finset.Icc 1 (2 * E.degree2), (FiniteRankModel.size2 (E'.sectionSubmodule e) - FiniteRankModel.size2 (E.sectionSubmodule e))

variable {k : ℕ} (E : h.ExpansionData k) (p : Place2 L) (E' : LocalModels.Data2 (h.A.res p.1.P).M k)

theorem red_sections_le (hE : E.IsReduction p E') (e : ℕ) : (h.res p).red (E.sectionSubmodule e) ≤ E'.sectionSubmodule e := by
  obtain ⟨hg, hz, hR⟩ := hE
  have h1 : E.sectionSubmodule e = (SupportReduction.lam E.z E.R).comap2 ((jetSymPowMatrix E.mappedLift E.R e).map (algebraMap (𝓞 L) L)) :=
    product_le_sections_eq_comap (algebraMap (𝓞 L) L) E.toData2 E.mappedLift E.cast E.one e
  have h2 : E'.sectionSubmodule e = (SupportReduction.lam E'.z E'.R).comap2 ((jetSymPowMatrix E.mappedLift E'.R e).map p.1.ι) :=
    product_le_sections_eq_comap p.1.ι E' E.mappedLift hg E.one e
  rw [hR] at h2
  rw [h1, h2, h.res_red_eq_reduceSub]
  have h3 := h.reduceSub_inf_comap_le p.1.ι (jetSymPowMatrix E.mappedLift E.R e) (⊤ : h.W.M.Sub (Fin e)) (SupportReduction.lam E.z E.R)
  rw [top_inf_eq] at h3
  refine h3.trans (inf_le_right.trans (SubmoduleModel.Sub.comap_mono2 _ ?_))
  refine (h.reduceSub_sigmaTensor_le p.1.P p.1.ι _).trans (le_of_eq ?_)
  unfold SupportReduction.lam
  congr 1
  funext i
  rw [← h.res_red_eq_reduceSub, ← h.reduceFiltration_step, hz]

theorem dimensionDefect_nonneg (hE : E.IsReduction p E') : 0 ≤ h.dimensionDefect2 E E' := by
  unfold dimensionDefect2
  refine Finset.sum_nonneg fun e _ => sub_nonneg.2 ?_
  have h1 := FiniteRankModel.dim_mono (h.red_sections_le E p E' hE e)
  rwa [(h.res p).dim_red] at h1

theorem genericFiber_norm_sq_eq_add_defect (hE : E.IsReduction p E') (q : L × L) (q' : algClosureZMod p.1.P × algClosureZMod p.1.P) (hq : q ≠ 0) (hq' : q' ≠ 0) :
    norm2 ((E'.h (h.A.res p.1.P).mass).eval2 q') ^ 2 = norm2 ((E.h h.W.mass).eval2 q) ^ 2 + 2 * h.dimensionDefect2 E E' := by
  obtain ⟨hg, hz, hR⟩ := hE
  have hTotalRadiusEq : E'.degree2 = E.degree2 := by unfold LocalModels.Data2.degree2; rw [hR]
  have s1 := LocalModels.Data2.sum_dim_product_eq_norm_sq E' hq'
  have s2 := LocalModels.Data2.sum_dim_product_eq_norm_sq E.toData2 hq
  have hm : ∀ v, (E'.z v).mean2 = (E.z v).mean2 := fun v => by rw [hz v]; exact (h.degree_reduce p _).1
  have m1 : (h.A.res p.1.P).M.mass2 = 1 := (h.A.res p.1.P).mass
  have hMassEqOne : h.W.M.mass2 = 1 := h.W.mass
  simp only [hm, hTotalRadiusEq, m1] at s1
  rw [hMassEqOne] at s2
  rw [dimensionDefect2, sum_Icc_one_eq_sum_range_succ, Finset.sum_sub_distrib, s1, s2]
  simp only [LocalModels.Data2.h]
  ring

theorem exists_goodReductionBound : ∃ c : ℝ, ∀ supportedSet ≥ c, h.goodReductionBound supportedSet := by
  classical
  obtain ⟨c, hc⟩ := LocalEvaluationBound.exists_weighted_dim_jump_bound h
  refine ⟨max c 0, fun supportedSet index k E => ?_⟩
  let ex : Place2 L → ℝ := fun p =>
    if hx : ∃ E' : LocalModels.Data2 (h.A.res p.1.P).M k, E.IsReduction p E' then h.dimensionDefect2 E hx.choose else 0
  have hex : ∀ p (E' : LocalModels.Data2 (h.A.res p.1.P).M k), E.IsReduction p E' → ex p = h.dimensionDefect2 E E' := by
    intro p E' hE
    have hx : ∃ E'' : LocalModels.Data2 (h.A.res p.1.P).M k, E.IsReduction p E'' := ⟨E', hE⟩
    simp only [ex, dif_pos hx]
    rw [h.isReduction_unique E p hx.choose_spec hE]
  refine ⟨ex, fun p => ?_, fun s => ?_, fun p E' hE => ⟨fun q q' hq hq' => ?_, fun q hq => ?_⟩⟩
  · simp only [ex]
    split_ifs with hx
    · exact h.dimensionDefect_nonneg E p _ hx.choose_spec
    · exact le_rfl
  · have hsub : ∑ p ∈ s, ex p * h.logPrimeWeight p =
        ∑ p ∈ s.filter (fun p => ∃ E' : LocalModels.Data2 (h.A.res p.1.P).M k, E.IsReduction p E'), ex p * h.logPrimeWeight p := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs with hx
      · rfl
      · simp [ex, dif_neg hx]
    rw [hsub]
    refine (hc E _ ex fun p hp => ?_).trans ?_
    · have hx := (Finset.mem_filter.1 hp).2
      exact ⟨hx.choose, hx.choose_spec, by simp only [ex, dif_pos hx]; rfl⟩
    · have hLogProductNonneg : 0 ≤ Real.log (2 * E.H * E.degree2) := by
        rcases Nat.eq_zero_or_pos E.degree2 with h0 | h0
        · simp [h0]
        · apply Real.log_nonneg
          have e1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
          have e2 : (1 : ℝ) ≤ E.degree2 := by exact_mod_cast h0
          nlinarith
      have hcc : c ≤ supportedSet := le_trans (le_max_left _ _) index
      have key : c * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤ supportedSet * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcc (by positivity)) hLogProductNonneg
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hex p E' hE]
    exact h.genericFiber_norm_sq_eq_add_defect E p E' hE q q' hq hq'
  · rw [hex p E' hE]
    exact ReductionDistance.dist_sq_reduced_fiber_le_defect h E p E' hE q hq

end LocalExpansionData

end ZeroEstimates.Field
