/- Reading edition
Defines frame data for imported models and proves coordinate transfer, new local
directions, relation pullbacks and fibre exclusions, culminating in contradictions showing
no unbounded family persists without algebraic relations.
-/

import P.AdditionalResults.C.ConditionalUnimodularChartBound
import P.AdditionalResults.F.FrameSpecTransferProperties
import P.AdditionalResults.R.ReductionStepProofs
import P.AdditionalResults.M.ModularMainTheoremReduction
import P.Siegel.E.ExponentialChartGermCounting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace Siegel2.Count2.D

noncomputable section

open Filter Topology ModularFiniteness.F ModularFiniteness.PointCountReduction ModularFiniteness.PointCountReduction.FrameTransferLemmas ModularFiniteness.PointCountReduction.ReductionStepProofs

def hasAlgebraicDeformation (M : ImportedModel) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ d₀ : M.ι → ℤ, M.TaggedIndex m d₀ p ∧ Siegel2.Count2.Germ (M.UniformPowerComparison m) d₀ p

def IsRegularResolution (M : ImportedModel) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) : Prop :=
  On2 S (fun m x => M.TaggedIndex m (g m x) x.1 ∧ ¬ hasAlgebraicDeformation M m x.1)

structure ModelCompatibility (M : ImportedModel) : Prop where
  eval_relations_eq_zero : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.UniformPowerComparison m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.TaggedIndex m d ζ → M.TaggedIndex m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (hBoxCompat d') (M.R l m ζ) = 0) → M.TaggedIndex m d' ζ

structure FrameData {M : ImportedModel} (Frame2 : ReductionData2 M) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (Frame2.emb m) (S m : Set (X M.K 0))
  base : Base T (Frame2.xLeft S)
  filtration3 : ∀ i, isModelledFunction T (Frame2.xLeft S) (Frame2.f i)
  definable : ∀ i, On2 (Frame2.xLeft S) (fun m x => Frame2.f i m x = 0)
  embedding2 : ∀ e, ∃ i, ∀ m x, Frame2.f i m x = MvPolynomial.eval (Frame2.basePoint11 m x) (Pm e m)
  firstMem : ∀ m, ∀ x ∈ S m, Frame2.basePoint11 m (Frame2.emb m x) = hBoxCompat (g m x)
  decompMem : ∀ m, ∀ x ∈ S m, Frame2.zeta m (Frame2.emb m x) = x.1
  egInjective : Function.Injective Frame2.eg
  applyEq : ∀ m x (e : M.ι), Frame2.basePoint11 m x e = (Frame2.hStepAux5 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (Frame2.eg e)
  cardLe3 : ∃ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ (zeta7 : Fin M.K → ℂ) (projMap3 : X Frame2.bigN Frame2.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, Frame2.zeta m x = zeta7 + projMap3 x) ∧ ∀ x, ‖projMap3 x‖ ≤ T m ^ C * ‖x‖
  coeff_operator_eigen_eq : ∀ m x, x.2 = fun i => ∑ j, ((Frame2.SymplecticGrowth i j : ℚ) : ℂ) * Frame2.zeta m x j
  finrank_add_eq : Frame2.ℓ + Module.finrank ℚ Λ = M.K
  linearComboNotMem : ∀ κ : Fin Frame2.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • Frame2.SymplecticGrowth i) ∉ Λ
  rankLe : Frame2.numRelations ≤ Frame2.ℓ
  separated2 : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ Frame2.xLeft S m, ∀ x' ∈ Frame2.xLeft S m, Frame2.h m x = Frame2.h m x'
  encode : ∀ᶠ m in PointCountHypotheses, ∀ x₀ ∈ Frame2.xLeft S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Frame2.f i m x = 0) →
    Frame2.h m x = Frame2.h m x₀ → M.UniformPowerComparison m (Frame2.basePoint11 m x) (Frame2.zeta m x)
  torsion_card_eq_of_base_change : ∀ᶠ m in PointCountHypotheses, ∀ x₀ ∈ Frame2.xLeft S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Frame2.f i m x = 0) →
    Frame2.h m x = Frame2.h m x₀ → Frame2.basePoint11 m x = Frame2.basePoint11 m x₀ → Frame2.zeta m x = Frame2.zeta m x₀ → x = x₀

def frameExistence2 (M : ImportedModel) (T : ℕ → ℝ) : Prop :=
  ∀ (S : SetSequence M.K 0) (g : IntegerMatrixFamily M), ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution M S g → EventuallyPowerLowerBound T S → ModularFiniteness.GL.isLocStable T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, On2 S (fun m x => MvPolynomial.eval (hBoxCompat (g m x)) (Pm e m) = 0)) →
    ∃ (S' : SetSequence M.K 0) (Frame2 : ReductionData2 M), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ FrameData Frame2 T S' g (ModularFiniteness.GL.Loc T S) Pm

def coordinatesTransferProperties : Prop :=
  ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M),
    ModularFiniteness.GL.baseMultiplicity T → FrameData Frame2 T S g Λ Pm →
    (EventuallyPowerLowerBound T S → EventuallyPowerLowerBound T (Frame2.xLeft S)) ∧
    (∀ (k : ℕ) (indices : Fin k → M.ι), On2 (Frame2.xLeft S) (isScaledIntegral T (Frame2.eg ∘ indices))) ∧
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → EventuallyPowerLowerBound T S' →
      boundedSubdatumEmbedding (Frame2.pull S S') S ∧ EventuallyPowerLowerBound T (Frame2.pull S S')

def characterGivesNewLocDirection : Prop :=
  ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M),
    ModularFiniteness.GL.baseMultiplicity T → FrameData Frame2 T S g Λ Pm → ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → hasConcentratedCharacter T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ ModularFiniteness.GL.Loc T (Frame2.pull S S')

def coordRelationPullsBack : Prop :=
  ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M),
    ModularFiniteness.GL.baseMultiplicity T → FrameData Frame2 T S g Λ Pm → ∀ (k : ℕ) (indices : Fin k → M.ι), Function.Injective indices →
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) →
    (∃ Dg : ℕ, ∀ᶠ m in PointCountHypotheses, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (Frame2.eg (indices i))) G = 0) →
    HasDegreeBound (Frame2.pull S S') g (Finset.univ.image indices)

def hTwoLeShift : Prop :=
  ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M), FrameData Frame2 T S g Λ Pm →
    ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, M.TaggedIndex m (g m x) x.1 → ∀ y : ℂ → X Frame2.bigN Frame2.ℓ, AnalyticAt ℂ y 0 → y 0 = Frame2.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧ Frame2.h m (y s) = Frame2.h m (Frame2.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), Frame2.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![Frame2.basePoint11 m (y s) e, Frame2.basePoint11 m (y s) e'] H = 0) →
      hasAlgebraicDeformation M m x.1

def NoBadSubdatum : Prop :=
  hTwoLeShift → ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M) (k : ℕ) (indices : Fin k → M.ι),
    ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution M S g → FrameData Frame2 T S g Λ Pm → leadingPartsNonvanishing S g Pm (Finset.univ.image indices) →
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → EventuallyPowerLowerBound T S' →
      On2 S' (ModularFiniteness.GL.hasFibreCurve Frame2.f Frame2.h (Frame2.eg ∘ indices)) → False

def SubdatumPullback : Prop :=
  ModularFiniteness.B.primeCountBound → hTwoLeShift → pigeonholeLargeSubfamily → ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (Frame2 : ReductionData2 M) (k : ℕ)
    (indices : Fin k → M.ι) (δ : ℕ), ModelCompatibility M → 1 ≤ k → Function.Injective indices → ModularFiniteness.GL.baseMultiplicity T →
    IsRegularResolution M S g → FrameData Frame2 T S g Λ Pm → leadingPartsNonvanishing S g Pm (Finset.univ.image indices) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : SetSequence Frame2.bigN Frame2.ℓ, boundedSubdatumEmbedding S' (Frame2.xLeft S) → EventuallyPowerLowerBound T S' →
      On2 S' (ModularFiniteness.GL.hasSliceParametrization Frame2.f Frame2.h (Frame2.eg ∘ indices)) →
      ∃ (S'' : SetSequence M.K 0) (g' : IntegerMatrixFamily M), boundedSubdatumEmbedding S'' (Frame2.pull S S') ∧ EventuallyPowerLowerBound T S'' ∧
        IsRegularResolution M S'' g' ∧ eventuallyConstantMatrices S'' g'

def relationOrLeadingPartsDichotomy : Prop :=
  pigeonholeLargeSubfamily → ∀ (M : ImportedModel) (T : ℕ → ℝ) (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (k : ℕ) (hJ8 : Finset M.ι),
    ModularFiniteness.GL.baseMultiplicity T → IsRegularResolution M S g → EventuallyPowerLowerBound T S → relationsOnAllSubsets S g k → hJ8.card = k →
    ∃ S' : SetSequence M.K 0, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ (HasDegreeBound S' g hJ8 ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, On2 S' (fun m x => MvPolynomial.eval (hBoxCompat (g m x)) (Pm e m) = 0)) ∧
        leadingPartsNonvanishing S' g Pm hJ8)

section frame

variable {M : ImportedModel} {T : ℕ → ℝ} {S : SetSequence M.K 0} {g : IntegerMatrixFamily M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {Frame2 : ReductionData2 M}

theorem card_coord_image_eq (hF : FrameData Frame2 T S g Λ Pm) (m : ℕ) : (Frame2.xLeft S m).card = (S m).card := by
  classical
  unfold ReductionData2.xLeft
  convert Finset.card_image_of_injOn (hF.inj m)

theorem int_coord_eq_of_spec (hF : FrameData Frame2 T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    hBoxCompat (g m x) e = (Frame2.hStepAux5 m e : ℂ) + ((T m : ℝ) : ℂ) * (Frame2.emb m x).1 (Frame2.eg e) := by
  rw [← hF.firstMem m x hx]
  exact hF.applyEq m _ e

theorem complement_coord_eq_of_spec (hF : FrameData Frame2 T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin Frame2.ℓ) :
    (Frame2.emb m x).2 i = ∑ j, ((Frame2.SymplecticGrowth i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.coeff_operator_eigen_eq m (Frame2.emb m x), hF.decompMem m x hx]

end frame

theorem coordinatesTransferProperties_holds : coordinatesTransferProperties := by
  intro M T S g Λ Pm Frame2 hT hF
  refine ⟨fun hB => ?_, fun k indices => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (mem_pull_iff3.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [card_coord_image_eq hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_coord_image_iff2.mp hy
    intro i
    refine ⟨g m x (indices i) - Frame2.hStepAux5 m (indices i), ?_⟩
    have h1 := int_coord_eq_of_spec hF hx (indices i)
    have h2 : hBoxCompat (g m x) (indices i) = ((g m x (indices i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast card_le_card_pull hS' m

theorem characterGivesNewLocDirection_holds : characterGivesNewLocDirection := by
  intro M T S g Λ Pm Frame2 hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • Frame2.SymplecticGrowth i, hF.linearComboNotMem κ hκ, ?_⟩
  rw [mem_loc_iff]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, hxVanish2⟩ := mem_pull_iff3.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (Frame2.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • Frame2.SymplecticGrowth i) j : ℚ) : ℂ) * x.1 j := by
    simp only [complement_coord_eq_of_spec hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ hxVanish2
  rw [e1, im_rat_linear_comb] at h3
  exact h3.trans (log_sq_le_rpow_of_one_le (hT.2 m) hη)

theorem coordRelationPullsBack_holds : coordRelationPullsBack := by
  intro M T S g Λ Pm Frame2 hT hF k indices hIndexJ S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, hGCondition, hGSpec, hGBound⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (indices i) - MvPolynomial.C ((Frame2.hStepAux5 m (indices i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (indices i) - ((Frame2.hStepAux5 m (indices i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hGCondition
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend indices
      (fun i => ((Frame2.hStepAux5 m (indices i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [eval_bind1, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, hIndexJ.extend_apply, hcan]
  · intro v hWitness
    have h1 := MvPolynomial.vars_bind₁ σ G hWitness
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := vars_shifted_scaled_X_subset (indices i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (total_degree_bind1_le σ (fun i => total_degree_shifted_scaled_X_le _ _ _) G).trans hGSpec
  · intro x hx
    obtain ⟨hxS, hxVanish2⟩ := mem_pull_iff3.mp hx
    rw [eval_bind1, ← hGBound _ hxVanish2]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, int_coord_eq_of_spec hF hxS, hcan]

theorem shifted_bound : hTwoLeShift := by
  intro M T S g Λ Pm Frame2 hF
  obtain ⟨C, hz⟩ := hF.cardLe3
  filter_upwards [hF.encode, hz] with m hInj5 hFirstMoment
  obtain ⟨zeta7, projMap3, hζ, -⟩ := hFirstMoment
  intro x hx hgd y hy hy0 hEventually29 hnc hH
  have hx' : Frame2.emb m x ∈ Frame2.xLeft S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (Frame2.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨g m x, hgd, fun s => Frame2.basePoint11 m (y s), fun s => Frame2.zeta m (y s), ?_, ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => Frame2.basePoint11 m (y s) e) = fun s =>
        (Frame2.hStepAux5 m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (Frame2.eg e) :=
      funext fun s => hF.applyEq m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (analyticAt_fst_coord _ hy))
  · have e1 : (fun s => Frame2.zeta m (y s)) = fun s => zeta7 + projMap3 (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (analyticAt_linear_comp projMap3 hy)
  · show Frame2.zeta m (y 0) = x.1
    rw [hy0, hF.decompMem m x hx]
  · show Frame2.basePoint11 m (y 0) = hBoxCompat (g m x)
    rw [hy0, hF.firstMem m x hx]
  · filter_upwards [ht.eventually (hInj5 _ hx'), hEventually29] with s h1 h2
    exact h1 h2.1 h2.2

section frame

variable {M : ImportedModel} {T : ℕ → ℝ} {S : SetSequence M.K 0} {g : IntegerMatrixFamily M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {Frame2 : ReductionData2 M}

theorem analyticAt_transport {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : FrameData Frame2 T S g Λ Pm)
    (m : ℕ) {u : W → X Frame2.bigN Frame2.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => Frame2.basePoint11 m (u s) e) w := by
  have hFrameCoordAffine : (fun s => Frame2.basePoint11 m (u s) e) =
      fun s => (Frame2.hStepAux5 m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (Frame2.eg e) :=
    funext fun s => hF.applyEq m _ e
  rw [hFrameCoordAffine]
  exact analyticAt_const.add (analyticAt_const.mul (analyticAt_coord_apply_of_normed _ hu))

theorem curve_eq_emb_of_fibre_const (hF : FrameData Frame2 T S g Λ Pm) :
    ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∀ y : ℂ → X Frame2.bigN Frame2.ℓ, ContinuousAt y 0 → y 0 = Frame2.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧ Frame2.h m (y s) = Frame2.h m (Frame2.emb m x) ∧
        Frame2.basePoint11 m (y s) = Frame2.basePoint11 m (Frame2.emb m x) ∧ Frame2.zeta m (y s) = Frame2.zeta m (Frame2.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = Frame2.emb m x := by
  filter_upwards [hF.torsion_card_eq_of_base_change] with m hm
  intro x hx y hy hy0 hEventually29
  have hx' : Frame2.emb m x ∈ Frame2.xLeft S m := by
    unfold ReductionData2.xLeft
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (Frame2.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), hEventually29] with s hs1 hSqrtLe4
  exact hs1 hSqrtLe4.1 hSqrtLe4.2.1 hSqrtLe4.2.2.1 hSqrtLe4.2.2.2

theorem exists_algebraic_relation_in_param (hF : FrameData Frame2 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (indices : Fin k → M.ι) (hinj : Function.Injective indices) (y : ℂ → X Frame2.bigN Frame2.ℓ)
    (v : Fin k → ℂ)
    (hEventually4 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (Frame2.eg (indices i)) = (Frame2.emb m x).1 (Frame2.eg (indices i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image indices → (Pm j m).vars ⊆ insert j (Finset.univ.image indices) ∧
      MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, Frame2.basePoint11 m (y s) e] P = 0 := by
  classical
  set hJ8 := Finset.univ.image indices with hJNonneg
  set c := Frame2.basePoint11 m (Frame2.emb m x) with hc
  have hcx : c = hBoxCompat (g m x) := by rw [hc, hF.firstMem m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, indices i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (indices i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', indices i' = indices i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have hIndexJ : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ hJ8, Frame2.basePoint11 m (y s) e' = c e' + β e' * s := by
    filter_upwards [hEventually4] with s hs
    intro e' hMemVars
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hMemVars
    rw [hc, hF.applyEq, hF.applyEq, hs.2 i, hβ]
    ring
  by_cases he : e ∈ hJ8
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [hIndexJ] with s hs
      simp [hs e he]
  · obtain ⟨hVarsSub2, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [aeval_aeval_comp3, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← coeff_degreeOf_aeval_eq_eval_leading, h1, Polynomial.coeff_zero]
    · filter_upwards [hEventually4, hIndexJ] with s hs hJs
      rw [eval_aeval_comp2]
      obtain ⟨i0, hEmbed6⟩ := hF.embedding2 e
      rw [← hs.1 i0, hEmbed6]
      apply eval_eq_of_eq_on_vars2
      intro e' hMemVars
      rcases Finset.mem_insert.1 (hVarsSub2 hMemVars) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem zeta_eventually_const_of_not_growth (hF : FrameData Frame2 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (indices : Fin k → M.ι) (hinj : Function.Injective indices) (Θ : (Fin k → ℂ) → X Frame2.bigN Frame2.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (hThetaZero2 : Θ 0 = Frame2.emb m x)
    (hThetaEventually : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Frame2.f i m (Θ v) = 0) ∧
      Frame2.h m (Θ v) = Frame2.h m (Frame2.emb m x) ∧
      ∀ i, (Θ v).1 (Frame2.eg (indices i)) = (Frame2.emb m x).1 (Frame2.eg (indices i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image indices → (Pm j m).vars ⊆ insert j (Finset.univ.image indices) ∧
      MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (Pm j m)) ≠ 0)
    (hDecomp12 : ∃ (zeta7 : Fin M.K → ℂ) (projMap3 : X Frame2.bigN Frame2.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, Frame2.zeta m x = zeta7 + projMap3 x)
    (hLocalLift : ∀ y : ℂ → X Frame2.bigN Frame2.ℓ, AnalyticAt ℂ y 0 → y 0 = Frame2.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧ Frame2.h m (y s) = Frame2.h m (Frame2.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), Frame2.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![Frame2.basePoint11 m (y s) e, Frame2.basePoint11 m (y s) e'] H = 0) →
      hasAlgebraicDeformation M m x.1)
    (hnA : ¬ hasAlgebraicDeformation M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), Frame2.zeta m (Θ v) = x.1 := by
  obtain ⟨zeta7, projMap3, hζ⟩ := hDecomp12
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and hThetaEventually)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), Frame2.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, hWitness, hVectorSpec⟩ := hex
  let y : ℂ → X Frame2.bigN Frame2.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs hWitness ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = Frame2.emb m x := by simp [y, hThetaZero2]
  have hSmulTendstoZero : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have hEventually4 := hSmulTendstoZero.eventually hThetaEventually
  have hZeroMemBall : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine hLocalLift y (hyA 0 hZeroMemBall) hy0 (hEventually4.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro hZetaEq7
    have hZetaAnalytic : AnalyticOnNhd ℂ (fun s => Frame2.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => Frame2.zeta m (y s)) = fun s => zeta7 + projMap3 (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (analyticAt_linearMap_comp projMap3 (hyA s hs))
    have hZetaEqOn := hZetaAnalytic.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected hZeroMemBall hZetaEq7
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply hVectorSpec
    have := hZetaEqOn h1
    simpa [y] using this
  · intro e e'
    have hEventuallyEquations : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, Frame2.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (Frame2.eg (indices i)) = (Frame2.emb m x).1 (Frame2.eg (indices i)) + s * v i := by
      filter_upwards [hEventually4] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := exists_algebraic_relation_in_param hF m x hx k indices hinj y v hEventuallyEquations hLc e
    obtain ⟨Q, hQ, hQe⟩ := exists_algebraic_relation_in_param hF m x hx k indices hinj y v hEventuallyEquations hLc e'
    exact exists_relation_of_algebraic_germs (analyticAt_transport hF m (hyA 0 hZeroMemBall) e) (analyticAt_transport hF m (hyA 0 hZeroMemBall) e') hP hQ hPe hQe

theorem germ_ideal_kernel_props (hM : ModelCompatibility M) (hF : FrameData Frame2 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (indices : Fin k → M.ι) (hinj : Function.Injective indices) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X Frame2.bigN Frame2.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (hThetaZero2 : Θ 0 = Frame2.emb m x)
    (hThetaEventually : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Frame2.f i m (Θ v) = 0) ∧
      Frame2.h m (Θ v) = Frame2.h m (Frame2.emb m x) ∧
      ∀ i, (Θ v).1 (Frame2.eg (indices i)) = (Frame2.emb m x).1 (Frame2.eg (indices i)) + v i)
    (hZetaEq7 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), Frame2.zeta m (Θ v) = x.1)
    (hInj5 : ∀ᶠ x'' in 𝓝 (Frame2.emb m x), (∀ i, Frame2.f i m x'' = 0) →
      Frame2.h m x'' = Frame2.h m (Frame2.emb m x) → M.UniformPowerComparison m (Frame2.basePoint11 m x'') (Frame2.zeta m x'')) :
    (germVanishingIdeal (fun v => Frame2.basePoint11 m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ germVanishingIdeal (fun v => Frame2.basePoint11 m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image indices →
      F ∈ germVanishingIdeal (fun v => Frame2.basePoint11 m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ germVanishingIdeal (fun v => Frame2.basePoint11 m (Θ v)) 0) ∧
    (∀ F ∈ germVanishingIdeal (fun v => Frame2.basePoint11 m (Θ v)) 0,
      MvPolynomial.eval (hBoxCompat (g m x)) F = 0) := by
  refine ⟨germVanishingIdeal_isPrime fun e => analyticAt_transport hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, hEmbed6⟩ := hF.embedding2 e
    rw [mem_germVanishingIdeal_iff]
    filter_upwards [hThetaEventually] with v hWitness
    show MvPolynomial.eval (Frame2.basePoint11 m (Θ v)) (Pm e m) = 0
    rw [← hEmbed6]
    exact hWitness.1 i0
  · intro F hEvalZero39 hVars
    refine eq_zero_of_vanishing_on_affine_param hTm hinj (fun e => (Frame2.hStepAux5 m e : ℂ)) (fun e => (Frame2.emb m x).1 (Frame2.eg e))
      ?_ hEvalZero39 hVars
    filter_upwards [hThetaEventually] with v hWitness
    intro i
    show Frame2.basePoint11 m (Θ v) (indices i) = (Frame2.hStepAux5 m (indices i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((Frame2.emb m x).1 (Frame2.eg (indices i)) + v i)
    rw [hF.applyEq, hWitness.2.2 i]
  · intro l
    rw [mem_germVanishingIdeal_iff]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (Frame2.emb m x)) := by
      rw [← hThetaZero2]
      exact hΘ.continuousAt.tendsto
    filter_upwards [hThetaEventually, hZetaEq7, ht.eventually hInj5] with v hWitness hz hA
    have hR := hM.eval_relations_eq_zero m _ _ (hA hWitness.1 hWitness.2.1) l
    rw [hz] at hR
    exact hR
  · intro F hVars
    have h0 : MvPolynomial.eval (Frame2.basePoint11 m (Θ 0)) F = 0 := (mem_germVanishingIdeal_iff.1 hVars).self_of_nhds
    rw [hThetaZero2, hF.firstMem m x hx] at h0
    exact h0

end frame

theorem no_bad_subdatum_holds : NoBadSubdatum := by
  intro hMain27 M T S g Λ Pm Frame2 k indices hT hTendsto17 hF hLc S' hS' hSpecialLinear2 hExistsE
  set hJ8 := Finset.univ.image indices with hJNonneg
  have hEventuallyVars : ∀ᶠ m in PointCountHypotheses, ∀ j : M.ι, j ∉ hJ8 → ((Pm j m).vars ⊆ insert j hJ8 ∧
      ∀ x ∈ S m, MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ hJ8
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := hSpecialLinear2
  obtain ⟨m, h1, h2, h3, h4, h5, h6⟩ := ((hMain27 M T S g Λ Pm Frame2 hF).and (hTendsto17.and (hEventuallyVars.and
    (hExistsE.and (hcard.and (curve_eq_emb_of_fibre_const hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have hMem67 := hS' m hx'
  unfold ReductionData2.xLeft at hMem67
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 hMem67
  obtain ⟨y, hyA, hy0, hYCondition, hEventually4⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := Frame2.basePoint11 m (Frame2.emb m x) with hc
  have hcx : c = hBoxCompat (g m x) := by rw [hc, hF.firstMem m x hx]
  have hEventuallyCoordsOnJ : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ hJ8, Frame2.basePoint11 m (y u) e = c e := by
    filter_upwards [hEventually4] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.applyEq, hF.applyEq]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have hCoordEventuallyEq : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), Frame2.basePoint11 m (y u) e = c e := by
    intro e
    by_cases he : e ∈ hJ8
    · exact hEventuallyCoordsOnJ.mono fun u hu => hu e he
    · obtain ⟨hVarsSub2, hlc⟩ := h3 e he
      have hLeadingCoeff := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with hQDef
      have hQ : Q ≠ 0 := by
        intro h0
        apply hLeadingCoeff
        rw [← hcx, ← coeff_degreeOf_aeval_eq_eval_leading, ← hQDef, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => Frame2.basePoint11 m (y u) e) 0 := by
        have : (fun u => Frame2.basePoint11 m (y u) e) =
            fun u => (Frame2.hStepAux5 m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (Frame2.eg e) :=
          funext fun u => hF.applyEq m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have hEventuallyRoot : ∀ᶠ u in 𝓝 (0 : ℂ), Frame2.basePoint11 m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [hEventually4, hEventuallyCoordsOnJ] with u hu hIndexJ
        obtain ⟨i0, hEmbed6⟩ := hF.embedding2 e
        have h0 : MvPolynomial.eval (Frame2.basePoint11 m (y u)) (Pm e m) = 0 := by
          rw [← hEmbed6]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, hQDef, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply eval_eq_of_eq_on_vars2
        intro i hi
        rcases Finset.mem_insert.1 (hVarsSub2 hi) with h | h
        · subst h
          simp
        · by_cases hEq37 : i = e
          · subst hEq37
            simp
          · simp only [if_neg hEq37, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (hIndexJ i h).symm
      have := eventually_eq_of_finite_values hφc (Polynomial.finite_setOfPred_isRoot hQ) hEventuallyRoot
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have hEventuallyFrameEq : ∀ᶠ u in 𝓝 (0 : ℂ), Frame2.basePoint11 m (y u) = Frame2.basePoint11 m (Frame2.emb m x) := by
    filter_upwards [Filter.eventually_all.2 hCoordEventuallyEq] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx (h2 x hx).1 y hyA hy0 ?_ ?_ ?_
  · exact hEventually4.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have hCurveConclusion := h6 x hx y hyc hy0 ((hEventually4.and (hEventuallyFrameEq.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.decompMem m x hx]⟩)
    apply hYCondition
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => Frame2.emb m x) hCurveConclusion]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, hEventuallyFrameEq.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem polynomial_relations_on_subdatum_holds : relationOrLeadingPartsDichotomy := by
  intro hFiniteCover M T S g k hJ8 hT hTendsto17 hSpecialLinear2 hPointCondition hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := hPointCondition
  let polyCondition : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j hJ8 ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (hBoxCompat (g m x)) G = 0
  let coordPoly : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ hJ8 ∧ ∃ G, polyCondition j m G then h.2.choose else 0
  have hEventuallyPolyCondition : ∀ j, j ∉ hJ8 → ∀ᶠ m in PointCountHypotheses, polyCondition j m (coordPoly j m) := by
    intro j hj
    have hIndexJ : hasRelationOfDegree δ S g (insert j hJ8) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine hIndexJ.mono fun m hm => ?_
    have hh : j ∉ hJ8 ∧ ∃ G, polyCondition j m G := ⟨hj, hm⟩
    simp only [coordPoly, dif_pos hh]
    exact hh.2.choose_spec
  have hDegBound22 : ∀ e m, (coordPoly e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ hJ8 ∧ ∃ G, polyCondition e m G
    · simp only [coordPoly, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [coordPoly, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → FinsetSequence (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ hJ8 →
        MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (coordPoly j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ hJ8 ∧
        MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (coordPoly j m)) = 0
  have hcov : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ hJ8 → MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (coordPoly j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, hSubsetGrowth, hF⟩ := hFiniteCover (X M.K 0) T hT.1 S (Option M.ι) F hSpecialLinear2 hcov
  refine ⟨S', hsub, hSubsetGrowth, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨coordPoly, δ, hδ, hDegBound22, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ hJ8
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ hJ8 ∧ ∃ G, polyCondition e m G) := fun h => h.1 he
        simp only [coordPoly, dif_neg hh, map_zero]
      · exact (hEventuallyPolyCondition e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (hEventuallyPolyCondition j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ hJ8
    · exfalso
      have hSubsetEmpty : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [hSubsetEmpty] at hSubsetGrowth
      exact not_largeFamily_empty T hT.1 hSubsetGrowth
    · refine ⟨δ, (hEventuallyPolyCondition j hj).mono fun m hm => ?_⟩
      refine ⟨leadingPartIn j (coordPoly j m), leadingPart_ne_zero j hm.1, ?_, (leadingPart_totalDegree_le j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := leadingPart_vars_subset_erase j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem subdatum_pullback_holds : SubdatumPullback := by
  intro hC hMain27 hFiniteCover M T S g Λ Pm Frame2 k indices δ hM hk hinj hT hTendsto17 hF hLc hδ hDegBound22 S' hS' hSpecialLinear2 hExistsE
  classical
  set hJ8 := Finset.univ.image indices with hJNonneg
  have hEventuallyVars : ∀ᶠ m in PointCountHypotheses, ∀ j : M.ι, j ∉ hJ8 → ((Pm j m).vars ⊆ insert j hJ8 ∧
      ∀ x ∈ S m, MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ hJ8
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.cardLe3
  have hz' : ∀ᶠ m in PointCountHypotheses, ∃ (zeta7 : Fin M.K → ℂ) (projMap3 : X Frame2.bigN Frame2.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, Frame2.zeta m x = zeta7 + projMap3 x :=
    hz.mono fun m hm => by
      obtain ⟨zeta7, projMap3, h1, -⟩ := hm
      exact ⟨zeta7, projMap3, h1⟩
  let shiftMap : ℕ → X Frame2.bigN Frame2.ℓ → (Fin k → ℂ) → X Frame2.bigN Frame2.ℓ := fun m x' =>
    if h : ModularFiniteness.GL.hasSliceParametrization Frame2.f Frame2.h (Frame2.eg ∘ indices) m x' then h.choose else fun _ => x'
  let pc : ℕ → X Frame2.bigN Frame2.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    germVanishingIdeal (fun v => Frame2.basePoint11 m (shiftMap m x' v)) 0
  have hPullSubsetS : boundedSubdatumEmbedding (Frame2.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have hEventuallyPullCondition : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ Frame2.pull S S' m,
      (pc m (Frame2.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (Frame2.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ hJ8 → F ∈ pc m (Frame2.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (Frame2.emb m x)) ∧
      (∀ F ∈ pc m (Frame2.emb m x), MvPolynomial.eval (hBoxCompat (g m x)) F = 0) := by
    filter_upwards [hMain27 M T S g Λ Pm Frame2 hF, hTendsto17, hEventuallyVars, hExistsE, hF.encode, hz'] with m h1 h2 h3 h4 h5 h6
    intro x hx
    obtain ⟨hxS, hxVanish2⟩ := Finset.mem_filter.1 hx
    have hEmbeddedPointCondition : ModularFiniteness.GL.hasSliceParametrization Frame2.f Frame2.h (Frame2.eg ∘ indices) m (Frame2.emb m x) := h4 _ hxVanish2
    have hΘ : shiftMap m (Frame2.emb m x) = hEmbeddedPointCondition.choose := by simp only [shiftMap, dif_pos hEmbeddedPointCondition]
    have hs := hEmbeddedPointCondition.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, hShiftCondition, hShiftSpec⟩ := hs
    have hEventuallyShiftEquations : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, Frame2.f i m (shiftMap m (Frame2.emb m x) v) = 0) ∧
        Frame2.h m (shiftMap m (Frame2.emb m x) v) = Frame2.h m (Frame2.emb m x) ∧
        ∀ i, (shiftMap m (Frame2.emb m x) v).1 (Frame2.eg (indices i)) = (Frame2.emb m x).1 (Frame2.eg (indices i)) + v i :=
      hShiftSpec.mono fun v hWitness => ⟨hWitness.1, hWitness.2.1, fun i => by
        have := congrFun hWitness.2.2 i
        simpa using this⟩
    have hPolyVarsAndCoeff : ∀ j, j ∉ hJ8 → (Pm j m).vars ⊆ insert j hJ8 ∧
        MvPolynomial.eval (hBoxCompat (g m x)) (leadingPartIn j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have hZetaEq7 := zeta_eventually_const_of_not_growth hF m x hxS k indices hinj (shiftMap m (Frame2.emb m x)) hA hShiftCondition hEventuallyShiftEquations hPolyVarsAndCoeff h6
      (h1 x hxS (h2 x hxS).1) (h2 x hxS).2
    have hx' : Frame2.emb m x ∈ Frame2.xLeft S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact germ_ideal_kernel_props hM hF m x hxS k indices hinj hTm (shiftMap m (Frame2.emb m x)) hA hShiftCondition hEventuallyShiftEquations hZetaEq7
      (h5 _ hx')
  have hne' : ∀ᶠ m in PointCountHypotheses, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := hSpecialLinear2
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (Frame2.pull S S' m).image fun x => pc m (Frame2.emb m x)
  have hcard : ∀ᶠ m in PointCountHypotheses, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [hEventuallyPullCondition, hEventuallyVars, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have hMem67 := hS' m hx'
    unfold ReductionData2.xLeft at hMem67
    obtain ⟨x0, hxZeroMem, -⟩ := Finset.mem_image.1 hMem67
    refine prime_count_le_degree_pow hC hJ8 δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, hDegBound22 j m⟩
      intro h0
      have hPolyZero : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 hxZeroMem
      rw [hPolyZero]
      simp [leadingPartIn]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F hEvalZero39 hVars => hp3 F hEvalZero39 hVars⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (Frame2.emb m x))) K
  let colorClass : Fin (K + 1) → FinsetSequence (X M.K 0) := fun i m =>
    (Frame2.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in PointCountHypotheses, ∀ x ∈ Frame2.pull S S' m, ∃ i, x ∈ colorClass i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have hPullGrowth : EventuallyPowerLowerBound T (Frame2.pull S S') := by
    obtain ⟨η, hη, hc⟩ := hSpecialLinear2
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (Frame2.pull S S' m).image (Frame2.emb m) := by
      intro x' hx'
      have hMem67 := hS' m hx'
      unfold ReductionData2.xLeft at hMem67
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 hMem67
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, hColorGrowth, hFi⟩ :=
    hFiniteCover (X M.K 0) T hT.1 (Frame2.pull S S') (Fin (K + 1)) colorClass hPullGrowth hcov
  have hEventuallyNonempty : ∀ᶠ m in PointCountHypotheses, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := hColorGrowth
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, hColorGrowth, ?_, ?_⟩
  · filter_upwards [hEventuallyPullCondition, hTendsto17, hcard, hEventuallyNonempty] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have hpZeroMemPull := hsub m hp0
    have hxS := hPullSubsetS m hxP
    have hpZeroMemS := hPullSubsetS m hpZeroMemPull
    have hPcMemList : pc m (Frame2.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (Frame2.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hpZeroMemPull)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ hPcMemList), min_eq_left (hlt _ hm0)] at c1 c2
    have hPcEqBase : pc m (Frame2.emb m x) = pc m (Frame2.emb m (p0 m)) :=
      (List.idxOf_inj hPcMemList).1 (c1.trans c2.symm)
    obtain ⟨hBaseRCondition, -⟩ := hR _ hpZeroMemS
    obtain ⟨hXRCondition, hRSpec⟩ := hR x hxS
    refine ⟨?_, hRSpec⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 hXRCondition hBaseRCondition fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [hPcEqBase] at hmem
    exact (hm _ hpZeroMemPull).2.2.2.2 _ hmem
  · filter_upwards [hEventuallyNonempty] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem eventually_constant_of_shrinking_pull {M : ImportedModel} {T : ℕ → ℝ} {S : SetSequence M.K 0} {g : IntegerMatrixFamily M}
    {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {Frame2 : ReductionData2 M}
    (hT : ModularFiniteness.GL.baseMultiplicity T) (hF : FrameData Frame2 T S g Λ Pm) (S' : SetSequence Frame2.bigN Frame2.ℓ)
    (hConcentrated : ∀ C : ℝ, ∀ᶠ m in PointCountHypotheses, ∃ t0 : Fin Frame2.bigN → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) :
    eventuallyConstantMatrices (Frame2.pull S S') g := by
  filter_upwards [hConcentrated 2, hT.1.eventually_ge_atTop 3] with m hm h3
  obtain ⟨t0, hTLowerBound⟩ := hm
  have hTmPos : 0 < T m := by linarith
  have key : ∀ x ∈ Frame2.pull S S' m, ∀ x' ∈ Frame2.pull S S' m, g m x = g m x' := by
    intro x hx x' hx'
    obtain ⟨h1, h2⟩ := mem_pull_iff3.mp hx
    obtain ⟨hOtherPointCondition, h2'⟩ := mem_pull_iff3.mp hx'
    funext e
    have e1 := int_coord_eq_of_spec hF h1 e
    have e2 := int_coord_eq_of_spec hF hOtherPointCondition e
    have hCoordNormLe := (norm_le_pi_norm _ (Frame2.eg e)).trans (hTLowerBound _ h2)
    have hOtherCoordNormLe := (norm_le_pi_norm _ (Frame2.eg e)).trans (hTLowerBound _ h2')
    have hCastDiffEq : (((g m x e - g m x' e : ℤ)) : ℂ) = ((T m : ℝ) : ℂ) *
        (((Frame2.emb m x).1 - t0) (Frame2.eg e) - ((Frame2.emb m x').1 - t0) (Frame2.eg e)) := by
      simp only [hBoxCompat] at e1 e2
      simp only [Pi.sub_apply]
      push_cast
      linear_combination e1 - e2
    have hNegTwoPowEqInv : T m ^ (-(2 : ℝ)) = (T m * T m)⁻¹ := by
      rw [Real.rpow_neg hTmPos.le, Real.rpow_two, sq]
    have hCastDiffNormLtOne : ‖(((g m x e - g m x' e : ℤ)) : ℂ)‖ < 1 := by
      rw [hCastDiffEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hTmPos]
      have := (norm_sub_le _ _).trans (add_le_add hCoordNormLe hOtherCoordNormLe)
      rw [hNegTwoPowEqInv] at this
      calc T m * _ ≤ T m * ((T m * T m)⁻¹ + (T m * T m)⁻¹) := mul_le_mul_of_nonneg_left this hTmPos.le
        _ = 2 / T m := by field_simp; ring
        _ < 1 := by rw [div_lt_one hTmPos]; linarith
    rw [Complex.norm_intCast] at hCastDiffNormLtOne
    have hAbsDiffLtOne : |g m x e - g m x' e| < 1 := by exact_mod_cast hCastDiffNormLtOne
    have := Int.abs_lt_one_iff.mp hAbsDiffLtOne
    omega
  by_cases hn : (Frame2.pull S S' m).Nonempty
  · obtain ⟨x0, hx0⟩ := hn
    exact ⟨g m x0, fun x hx => key x hx x0 hx0⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩

def NoEventuallyConstantFamilies (M : ImportedModel) (T : ℕ → ℝ) : Prop :=
  ∀ (S : SetSequence M.K 0) (g : IntegerMatrixFamily M), IsRegularResolution M S g → EventuallyPowerLowerBound T S → eventuallyConstantMatrices S g → False

theorem exists_refined_resolution (M : ImportedModel) (T : ℕ → ℝ) (hM : ModelCompatibility M) (fr : frameExistence2 M T) (kill : NoEventuallyConstantFamilies M T)
    (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (hJ8 : Finset M.ι) (hT : ModularFiniteness.GL.baseMultiplicity T) (hR : IsRegularResolution M S g)
    (hB : EventuallyPowerLowerBound T S) (hK : relationsOnAllSubsets S g hJ8.card) :
    ∃ S' : SetSequence M.K 0, boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ HasDegreeBound S' g hJ8 := by
  classical
  have pf := ModularFiniteness.F.CharacterToolkit.pigeonholeLargeSubfamily_holds
  obtain ⟨S1, hs1, hB1, hc1⟩ := polynomial_relations_on_subdatum_holds pf M T S g hJ8.card hJ8 hT hR hB hK rfl
  have hR1 : IsRegularResolution M S1 g := eventuallyOn_of_subfamily hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, hDegBound22, hDegLe29, hlc⟩
  · exact ⟨S1, hs1, hB1, hrel⟩
  obtain ⟨placesFour, hSAux, hBSq, hMFourth⟩ := ModularFiniteness.GL.ModularMainReduction.exists_subdatum_maximal_loc_rank M.K T S1 hB1
  have hRFour : IsRegularResolution M placesFour g := eventuallyOn_of_subfamily hR1 hSAux
  obtain ⟨refinedSet2, Frame2, hRefinedSubset, hSixthIterBound, hF⟩ := fr placesFour g hT hRFour hBSq hMFourth Pm δ hDegBound22
    (fun e => eventuallyOn_of_subfamily (hDegLe29 e) hSAux)
  have hRRefined : IsRegularResolution M refinedSet2 g := eventuallyOn_of_subfamily hRFour hRefinedSubset
  have hRefinedSubsetSOne : boundedSubdatumEmbedding refinedSet2 S1 := subfamily_trans hRefinedSubset hSAux
  have hRefinedSubsetS : boundedSubdatumEmbedding refinedSet2 S := subfamily_trans hRefinedSubsetSOne hs1
  let indices : Fin hJ8.card → M.ι := fun i => ((hJ8.equivFin.symm i : hJ8) : M.ι)
  have hJi : Function.Injective indices := Subtype.val_injective.comp hJ8.equivFin.symm.injective
  have hIndicesImageEq : Finset.univ.image indices = hJ8 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (hJ8.equivFin.symm i).2
    · intro he
      exact ⟨hJ8.equivFin ⟨e, he⟩, by simp [indices]⟩
  have hPolyRelationOnImage : leadingPartsNonvanishing refinedSet2 g Pm (Finset.univ.image indices) := by
    rw [hIndicesImageEq]
    exact leadingPartsNonvanishing_mono hlc hRefinedSubsetSOne
  obtain ⟨hFrameCondition, hInt, hPullSpec⟩ := coordinatesTransferProperties_holds M T refinedSet2 g (ModularFiniteness.GL.Loc T placesFour) Pm Frame2 hT hF
  obtain ⟨S', hs', hB', hex⟩ := ModularFiniteness.AlgIndependence.unimodular_chart_bound_holds Frame2.bigN Frame2.ℓ Frame2.add7 Frame2.numRelations hJ8.card T hT.1
    (Frame2.xLeft refinedSet2) (hFrameCondition hSixthIterBound)
    hF.base Frame2.f hF.filtration3 hF.definable Frame2.h hF.rankLe (Frame2.eg ∘ indices) (hF.egInjective.comp hJi)
    (hInt hJ8.card indices)
  obtain ⟨hps, hPullBound⟩ := hPullSpec S' hs' hB'
  have hpS : boundedSubdatumEmbedding (Frame2.pull refinedSet2 S') S := subfamily_trans hps hRefinedSubsetS
  rcases hex with hw | ⟨hRel15, hrel⟩ | ⟨-, -, hConcentrated⟩ | h4 | ⟨hRel15, h5⟩
  · obtain ⟨v, hVectorCondition, hWitness⟩ := characterGivesNewLocDirection_holds M T refinedSet2 g (ModularFiniteness.GL.Loc T placesFour) Pm Frame2 hT hF S' hs' hw
    rw [hMFourth _ (subfamily_trans hps hRefinedSubset) hPullBound] at hWitness
    exact (hVectorCondition hWitness).elim
  · refine ⟨Frame2.pull refinedSet2 S', hpS, hPullBound, ?_⟩
    have h2 := coordRelationPullsBack_holds M T refinedSet2 g (ModularFiniteness.GL.Loc T placesFour) Pm Frame2 hT hF hJ8.card indices hJi S' hs' hrel
    rwa [hIndicesImageEq] at h2
  · exact (kill _ g (eventuallyOn_of_subfamily hR hpS) hPullBound (eventually_constant_of_shrinking_pull hT hF S' hConcentrated)).elim
  · exact (no_bad_subdatum_holds shifted_bound M T refinedSet2 g (ModularFiniteness.GL.Loc T placesFour) Pm Frame2 hJ8.card indices hT hRRefined hF hPolyRelationOnImage S' hs'
      hB' h4).elim
  · obtain ⟨S'', g', -, hSubsetBound, hR'', hC''⟩ := subdatum_pullback_holds ModularFiniteness.B.Base2.prime_count_bound shifted_bound pf M T refinedSet2
      g (ModularFiniteness.GL.Loc T placesFour) Pm Frame2 hJ8.card indices δ hM hRel15 hJi hT hRRefined hF hPolyRelationOnImage hδ hDegBound22 S' hs' hB' h5
    exact (kill S'' g' hR'' hSubsetBound hC'').elim

theorem dual_apply_sum_mul_eval (M : ImportedModel) (T : ℕ → ℝ) (hM : ModelCompatibility M) (fr : frameExistence2 M T) (kill : NoEventuallyConstantFamilies M T)
    (S : SetSequence M.K 0) (g : IntegerMatrixFamily M) (hT : ModularFiniteness.GL.baseMultiplicity T) (hR : IsRegularResolution M S g) (hB : EventuallyPowerLowerBound T S) : False := by
  classical
  have key : ∀ (k : ℕ) (S : SetSequence M.K 0), IsRegularResolution M S g → EventuallyPowerLowerBound T S → relationsOnAllSubsets S g k → False := by
    intro k
    induction k with
    | zero =>
      intro S hR hB hK
      obtain ⟨S', -, hB', h⟩ := exists_refined_resolution M T hM fr kill S g ∅ hT hR hB hK
      exact not_hasAlgebraicRelation_empty hT hB' h
    | succ k ih =>
      intro S hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : SetSequence M.K 0) (δ : ℕ), boundedSubdatumEmbedding S' S ∧ EventuallyPowerLowerBound T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, hasRelationOfDegree δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, subfamily_refl S, hB, le_rfl, by simp⟩
        · intro J hJNotMem _ ih2 hc
          obtain ⟨S1, deltaOne, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨refinedSet, hSqrtLe4, hRefinedBound, hRefinedDelta, hrel⟩ := exists_refined_resolution M T hM fr kill S1 g J hT (eventuallyOn_of_subfamily hR hs1) hB1
            (by rw [hc J (Finset.mem_insert_self J hJNotMem)]; exact relationsOnAllSubsets_mono hK hs1)
          refine ⟨refinedSet, max deltaOne hRefinedDelta, subfamily_trans hSqrtLe4 hs1, hRefinedBound, le_max_of_le_left hδ1, ?_⟩
          intro J' hJ'
          rcases Finset.mem_insert.mp hJ' with rfl | hJ'
          · exact hasRelationOfDegree_degree_mono hrel (le_max_right _ _)
          · exact hasRelationOfDegree_degree_mono (hasRelationOfDegree_mono (hr1 J' hJ') hSqrtLe4) (le_max_left _ _)
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J hIndexJ => (Finset.mem_powersetCard.mp hIndexJ).2)
      exact ih S' (eventuallyOn_of_subfamily hR hs') hB'
        ⟨δ, hδ, fun J hIndexJ => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIndexJ⟩)⟩
  exact key (Fintype.card M.ι) S hR hB (ModularFiniteness.PointCountReduction.relationsOnAllSubsets_top S g)

end

end Siegel2.Count2.D
