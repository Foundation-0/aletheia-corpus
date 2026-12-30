module

public import AbcConjecture.Foundations.JetTheory.Bands.BandSystem
public import AbcConjecture.Foundations.JetTheory.Bands.SharpCurve
import AbcConjecture.Foundations.JetTheory.Bands.OrthogonalMeasure.ProductCalculus
import AbcConjecture.Foundations.JetTheory.Bands.Profile.Ceiling
import AbcConjecture.Foundations.JetTheory.Bands.Star.Legs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
namespace BandSystem
open Member OrthogonalMeasure
variable [IsAlgClosed K] (hM : M.mass = 1) {X : Member a} (B : BandSystem X)
include hM
private theorem unstable_on_cls (γ : BoundedBorelProfile) {A : Set ℝ} (hA : MeasurableSet A) {n : ℤ} (h : A ⊆ γ.cls n) :
    (B.prof (γ.on hA)).Unstable := by
  have band := (B.unstable A (BoundedBorelProfile.id.on hA) fun _ => rfl).zpow_smul hM n
  refine band.congr hM (eqv_symm (B.smul_on fun μ hμ => ?_))
  change A.indicator γ.1 μ = _ * A.indicator Real.toNNReal μ
  by_cases hμA : μ ∈ A
  · rw [Set.indicator_of_mem hμA, Set.indicator_of_mem hμA]
    apply NNReal.coe_injective
    rw [h hμA, NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans hμ.1), mul_comm]
    simp
  · rw [Set.indicator_of_notMem hμA, Set.indicator_of_notMem hμA, mul_zero]
private theorem unstable_on_union (γ : BoundedBorelProfile) {A A' : Set ℝ} (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (h : Disjoint A A') (h₁ : (B.prof (γ.on hA)).Unstable) (h₂ : (B.prof (γ.on hA')).Unstable) :
    (B.prof (γ.on (hA.union hA'))).Unstable := by
  refine Unstable.sum hM (B.add (γ.on hA) (γ.on hA') _ (congrFun (Set.indicator_union_of_disjoint h γ.1))) ?_ h₁ h₂
  rw [B.ip_eq]
  refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  change ((A.indicator γ.1 μ : ℝ≥0) * (A'.indicator γ.1 μ : ℝ≥0) : ℝ) = 0
  by_cases hμ : μ ∈ A
  · simp [Set.indicator_of_notMem (Set.disjoint_left.1 h hμ)]
  · simp [Set.indicator_of_notMem hμ]
private theorem unstable_on_biUnion (γ : BoundedBorelProfile) (s : Finset ℤ) :
    (B.prof (γ.on (s.measurableSet_biUnion fun n _ => γ.measurableSet_cls n))).Unstable := by
  induction s using Finset.induction_on with
  | empty => exact B.unstable_on_cls hM γ _ (n := 0) (by simp)
  | insert n s _ ih =>
    have hs := s.measurableSet_biUnion fun n _ => γ.measurableSet_cls n
    have h := B.unstable_on_union hM γ hs ((γ.measurableSet_cls n).diff hs) Set.disjoint_sdiff_right ih
      (B.unstable_on_cls hM γ _ Set.sdiff_subset)
    simpa only [Finset.set_biUnion_insert, Set.union_sdiff_self, Set.union_comm] using h
omit [IsAlgClosed K] hM in
private theorem lim_on (γ : BoundedBorelProfile) {A : ℕ → Set ℝ} (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∀ᶠ n in atTop, μ ∈ A n) :
    Lim (fun n => B.prof (γ.on (hA n))) (B.prof γ) := by
  have lim : Tendsto (fun n => ∫ μ, ((γ.on (hA n)).1 μ - γ.1 μ : ℝ) ^ 2 ∂B.m) atTop (𝓝 (∫ _, 0 ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) (B.integrable_mul γ γ)
      (fun n => .of_forall fun μ => ?_) (B.ae_mem.mono fun μ hμ => tendsto_const_nhds.congr' ?_)
    · exact (((γ.on (hA n)).2.1.coe_nnreal_real.sub γ.2.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
    · by_cases hμ : μ ∈ A n
      · simp [BoundedBorelProfile.on, hμ, mul_self_nonneg]
      · simp [BoundedBorelProfile.on, hμ, sq]
    · rcases h μ hμ with h | h
      · exact .of_forall fun n => by by_cases hn : μ ∈ A n <;> simp [BoundedBorelProfile.on, hn, h]
      · exact h.mono fun n hn => by simp [BoundedBorelProfile.on, hn]
  have root := lim.sqrt
  rw [integral_zero, Real.sqrt_zero] at root
  constructor <;> refine tendsto_iff_dist_tendsto_zero.2 (root.congr fun n => ?_)
  · rw [← (B.dist_sq _ _).1, Real.sqrt_sq dist_nonneg]
  · rw [← (B.dist_sq _ _).2, Real.sqrt_sq dist_nonneg]
theorem unstable_of_zpow (γ : BoundedBorelProfile) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ = 0 ∨ ∃ n : ℤ, γ.1 μ = μ * (p : ℝ) ^ n) :
    (B.prof γ).Unstable := by
  have lim := B.lim_on γ (fun N : ℕ => (Finset.Icc (-N : ℤ) N).measurableSet_biUnion fun n _ => γ.measurableSet_cls n)
    fun μ hμ => (h μ hμ).imp_right fun ⟨n, hn⟩ => (eventually_ge_atTop n.natAbs).mono fun N hN =>
      Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) hn
  exact Unstable.of_tendsto hM (fun N => B.unstable_on_biUnion hM γ _) lim.1 lim.2
theorem unstable_ceil (γ : BoundedBorelProfile) : (B.prof γ.ceil).Unstable := B.unstable_of_zpow hM _ fun _ => γ.ceil_zpow
theorem star_profile_eq_leg (γ : BoundedBorelProfile) (s) :
    (B.prof γ).star 1 (rat p s) = (B.prof ((γ.omP.add γ.omM).smul 2)).leg s := by
  have smul := fun c (δ : BoundedBorelProfile (p := p)) => B.smul c δ (δ.smul c) fun _ => rfl
  have le : ∀ {c} {δ δ' : BoundedBorelProfile (p := p)}, (∀ μ ∈ Set.Ico (1 : ℝ) p, δ.1 μ ≤ c * δ'.1 μ) →
      MemberLe (B.prof δ) (c • B.prof δ') := fun h => (B.le_of_le (γ' := .smul _ _) h).congr (eqv_refl _) (smul _ _)
  have hW := B.add (γ.smul (p + 1)) (γ.omP.smul 2) (.add _ _) fun _ => rfl
  have hW' : IsSum (B.prof (γ.ceil.smul 2)) (B.prof (γ.omM.smul 2)) _ :=
    B.add_on (γ'' := (γ.smul (p + 1)).add (γ.omP.smul 2)) fun _ => γ.parts
  have orth : ipL (B.prof (γ.omM.smul 2)) (B.prof (γ.omP.smul 2)) = 0 := by
    rw [B.ip_eq]
    refine integral_eq_zero_of_ae (.of_forall fun μ => ?_)
    change ((2 * γ.omM.1 μ : ℝ≥0) * (2 * γ.omP.1 μ : ℝ≥0) : ℝ) = 0
    rw [← NNReal.coe_mul, mul_mul_mul_comm, γ.defectNeg_mul_defectPos, mul_zero, NNReal.coe_zero]
  rw [star_of_parts hM (B.unstable_ceil hM γ) (B.le_of_le fun _ => γ.le_ceil) (le fun _ => γ.ceil_le)
    (le fun _ => γ.two_mul_defectNeg_le) (le fun μ _ => γ.two_mul_defectPos_le μ) (B.compat _ _) orth
    (isSum_congr hW (smul _ _) (eqv_refl _) (eqv_refl _)) (isSum_congr hW' (smul _ _) (eqv_refl _) (eqv_refl _))]
  exact ((B.add _ _ _ fun μ => (mul_add _ _ _).trans (add_comm _ _)).leg s).symm
theorem S_sq_eq_profileDefectIntegral (γ : BoundedBorelProfile) : (B.prof γ).S ^ 2 = γ.profileDefectIntegral B.m := by
  rw [← Member.one_smul (B.prof γ), ← nrm_star hM _ 1 (rat p OnePoint.infty), B.star_profile_eq_leg hM, nrm_leg_sq,
    ← memberInner_self, B.ip_eq, ← integral_div]
  refine B.integral_congr_on fun μ hμ => ?_
  rw [← γ.defectPos_add_defectNeg_sq hμ]
  change ((2 * (γ.omP.1 μ + γ.omM.1 μ) : ℝ≥0) * (2 * (γ.omP.1 μ + γ.omM.1 μ) : ℝ≥0) : ℝ) / 2 = _
  push_cast
  ring
private theorem isP_prof_of_sq_eq {γ δ : BoundedBorelProfile} (hδ : (B.prof δ).Unstable) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p,
    ((p + 1) * γ.1 μ / 2 - δ.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - BoundedBorelProfile.ceilAt p (γ.1 μ) μ) ^ 2) :
    IsUnstablePart (B.prof γ) (B.prof δ) := by
  refine ⟨B.compat γ δ, hδ, (sq_eq_sq₀ (nrm_nonneg _) dist_nonneg).1 ?_⟩
  change (B.prof γ).S ^ 2 = gap _ _ ^ 2
  have e : γ.profileDefectIntegral B.m = (∫ μ, ((p + 1) * γ.1 μ - 2 * δ.1 μ : ℝ) ^ 2 ∂B.m) / 2 := by
    rw [← integral_div]
    exact B.integral_congr_on fun μ hμ => by rw [← h μ hμ]; ring
  rw [B.S_sq_eq_profileDefectIntegral hM, gap_sq (B.compat γ δ), e, integral_comb_sq, memberInner_self, memberInner_self]
  ring
theorem isP_prof_ceil (γ : BoundedBorelProfile) : IsUnstablePart (B.prof γ) (B.prof γ.ceil) :=
  B.isP_prof_of_sq_eq hM (B.unstable_ceil hM γ) fun _ hμ => by rw [γ.coe_ceil hμ]
set_option linter.unusedSectionVars false in
theorem norm_lev_defect_sq (γ : BoundedBorelProfile) (i) : nrm (B.lev γ.omP γ.omM i) ^ 2 = γ.profileDefectIntegral B.m / 2 := by
  rw [nrm_lev_sq, BoundedBorelProfile.profileDefectIntegral, ← integral_div]
  exact B.integral_congr_on fun μ hμ => by rw [← γ.defectNeg_sub_defectPos hμ]; ring
theorem isP_ceil_const_ceil_const {l l' : ℝ≥0} (h0 : 0 < l) (h : l < l') (h' : l' < p * l) :
    IsUnstablePart (B.prof (BoundedBorelProfile.const l).ceil) (B.prof (BoundedBorelProfile.const l').ceil) := by
  refine B.isP_prof_of_sq_eq hM (B.unstable_ceil hM _) fun μ hμ => ?_
  have hμ0 := one_pos.trans_le hμ.1
  rw [BoundedBorelProfile.coe_ceil _ hμ, BoundedBorelProfile.coe_ceil _ hμ]
  simp only [BoundedBorelProfile.const]
  rw [BoundedBorelProfile.ceilAt_ceilAt (t := l) h0 hμ0]
  rcases BoundedBorelProfile.ceilAt_of_lt (p := p) (t := l) (t' := l') h0 hμ0 h h' with e | e
  · rw [e]
  · rw [e]
    ring
theorem star_sq (l : ℝ≥0) (hl : 0 < l) : nrm (X.star l OnePoint.infty) ^ 2 =
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  rw [nrm_star hM, ← (B.profile_const_eqv_smul l).S hM, B.S_sq_eq_profileDefectIntegral hM]
  simp only [BoundedBorelProfile.profileDefectIntegral, BoundedBorelProfile.const, BoundedBorelProfile.ceilAt, NNReal.coe_eq_zero, hl.ne', ↓reduceIte]
end BandSystem

end AbcFoundations.JetTheory
