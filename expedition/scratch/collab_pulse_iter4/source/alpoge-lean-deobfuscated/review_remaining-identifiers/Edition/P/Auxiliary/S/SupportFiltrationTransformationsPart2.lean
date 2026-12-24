/- Reading edition
Shows how the support filtration of finite data behaves under embedding reindexing with
integer translations, change of coordinates by invertible matrices, monotone step changes,
dimension-preserving maps, endomorphisms and cancellation conditions.
-/

module
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.S.SectionFamilyTransformations
import P.Auxiliary.P.ProjectionStepsForScaledFiltrations
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem support_step_reindex_translate {k' : ℕ} (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translate2 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.supportFiltration.step (a + (∑ v, q v : ℤ)) = D.supportFiltration.step a := by
  let R₁ : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R₂ : Fin k' → ℕ := Function.extend e (fun v => ((R₁ v : ℤ) + q v).toNat) 0
  have h₁ : ∀ v, IsIntegerStep (D.z v) (R₁ v) := fun v => (D.int v).mono (Nat.le_add_right _ _)
  have hR : ∀ v, (R₂ (e v) : ℤ) = R₁ v + q v := fun v => by
    simp only [R₂, R₁, e.injective.extend_apply]
    omega
  have hoff : ∀ w ∉ Set.range e, R₂ w = 0 := fun w hw =>
    Function.extend_apply' _ _ _ (by simpa using hw)
  have h₂ : ∀ w, IsIntegerStep (D'.z w) (R₂ w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      refine hz v ▸ ((D.int v).translate2 (q v)).mono ?_
      have := hR v
      simp only [R₁] at this ⊢
      omega
    · exact h0 w hw ▸ hoff w hw ▸ IsIntegerStep.topPath
  have hShiftEqAddSum : ((BoundedSubmoduleSystem.withBounds D' R₂ h₂).degree2 : ℤ) = (BoundedSubmoduleSystem.withBounds D R₁ h₁).degree2 + ∑ v, q v := by
    change ((∑ w, R₂ w : ℕ) : ℤ) = ((∑ v, R₁ v : ℕ) : ℤ) + ∑ v, q v
    push_cast
    rw [← Finset.sum_add_distrib]
    exact (Fintype.sum_of_injective e e.injective _ _ (by simpa using hoff) fun v => (hR v).symm).symm
  rw [← BoundedSubmoduleSystem.step_with_bounds D' R₂ h₂, ← BoundedSubmoduleSystem.step_with_bounds D R₁ h₁]
  exact BoundedSubmoduleSystem.supportFiltration_shift (BoundedSubmoduleSystem.product_embed_eq (D := BoundedSubmoduleSystem.withBounds D R₁ h₁)
    (D' := BoundedSubmoduleSystem.withBounds D' R₂ h₂) hg hz h0 hR hoff) hShiftEqAddSum a

theorem support_genericFiber_reindex_translate {k' : ℕ} (D : Data2 M k) (D' : Data2 M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).translate2 (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.supportFiltration.eval2 (c • p) = (D.supportFiltration.eval2 p).translate2 (∑ v, q v : ℤ) := by
  refine Filtration2.ext (funext fun b => ?_)
  change (D'.supportFiltration.step b).eval2 (c • p) = (D.supportFiltration.step (b - (∑ v, q v : ℤ))).eval2 p
  rw [SaturatedFamily.eval_smul_of_ne_zero _ _ hc, ← support_step_reindex_translate D D' e q hg hz h0, sub_add_cancel]

theorem support_step_mono (D D' : Data2 M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.supportFiltration.step a ≤ D'.supportFiltration.step a :=
  SaturatedFamily.le_iff_pointwise.2 fun e => by
    simpa only [SubmoduleModel.Sub.mapEnd_one] using BoundedSubmoduleSystem.supportFiltration_endo_le (f := 1) hg.symm
      (fun v b => by simpa only [SubmoduleModel.Sub.mapEnd_one] using hz v b) a e

theorem support_step_changeCoordinates (D D' : Data2 M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.supportFiltration.step a = (D.supportFiltration.step a).changeCoordinates γ := by
  have h : ∀ v, IsIntegerStep (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← BoundedSubmoduleSystem.step_with_bounds D' D.R h a]
  exact BoundedSubmoduleSystem.generatedFamily_changeCoordinates (D := D) (D' := BoundedSubmoduleSystem.withBounds D' D.R h) γ hg hz rfl (D.stepIndex a)

theorem support_genericFiber_changeCoordinates (D D' : Data2 M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.supportFiltration.eval2 p = D.supportFiltration.eval2 (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) := by
  refine Filtration2.ext (funext fun a => ?_)
  change (D'.supportFiltration.step a).eval2 p = (D.supportFiltration.step a).eval2 _
  rw [support_step_changeCoordinates D D' (Matrix.nonsingInvUnit γ (isUnit_iff_ne_zero.2 hγ)) hg hz a, SaturatedFamily.generic_fiber_change_coordinates]
  rfl

theorem support_step_map_le {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (D : Data2 M k) (D' : Data2 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteRankModel.mapFiltration φ hφ (D.z v)) (a : ℝ) :
    D'.supportFiltration.step a = (D.supportFiltration.step a).hom φ := by
  obtain ⟨R, hR, hR'⟩ := BoundedSubmoduleSystem.exists_common_bounds D D'
  rw [← BoundedSubmoduleSystem.step_with_bounds D' R hR' a, ← BoundedSubmoduleSystem.step_with_bounds D R hR a]
  exact SaturatedFamily.ext (funext fun e => BoundedSubmoduleSystem.saturatedFamily_hom_map (D := BoundedSubmoduleSystem.withBounds D R hR)
    (D' := BoundedSubmoduleSystem.withBounds D' R hR') (dim_app_eq φ hφ) hg (fun v b => hz v ▸ rfl) rfl
    ((BoundedSubmoduleSystem.withBounds D R hR).stepIndex a) e)

theorem support_genericFiber_map_le {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (D : Data2 M k) (D' : Data2 N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteRankModel.mapFiltration φ hφ (D.z v)) (p : K × K) :
    D'.supportFiltration.eval2 p = FiniteRankModel.mapFiltration φ hφ (D.supportFiltration.eval2 p) := by
  refine Filtration2.ext (funext fun a => ?_)
  change (D'.supportFiltration.step a).eval2 p = φ.app Unit ((D.supportFiltration.step a).eval2 p)
  rw [support_step_map_le φ hφ D D' hg hz a, SaturatedFamily.generic_fiber_hom _ φ hφ]

theorem norm_support_genericFiber_le_of_map {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.toFiltration3 (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    norm2 (D.supportFiltration.eval2 p) ≤ norm2 (D'.supportFiltration.eval2 p') := by
  obtain ⟨R, hR, hR'⟩ := BoundedSubmoduleSystem.exists_common_bounds D D'
  set E := BoundedSubmoduleSystem.withBounds D R hR
  set E' := BoundedSubmoduleSystem.withBounds D' R hR'
  have hE := E.sum_dim_product_eq_norm_sq hp
  have hEPrime := E'.sum_dim_product_eq_norm_sq hp'
  rw [BoundedSubmoduleSystem.eval_with_bounds] at hE hEPrime
  have hm : ∑ v, (E'.z v).mean2 = ∑ v, (E.z v).mean2 :=
    Finset.sum_congr rfl fun v _ => (congrArg Filtration2.mean2 (hz v)).trans (d.transfer_preserves_degree _)
  rw [show E'.degree2 = E.degree2 from rfl, hm, d.mass2] at hEPrime
  have hs := Finset.sum_le_sum (s := Finset.range (2 * E.degree2)) fun e _ =>
    (d.rank_split_eq _ _).symm.trans_le (FiniteRankModel.dim_mono (map_product_le_sections d E E' hg rfl hz (e + 1)))
  nlinarith [normOf_nonneg (D.supportFiltration.eval2 p), normOf_nonneg (D'.supportFiltration.eval2 p')]

theorem endo_preserves_sections_and_fibers (D : Data2 M k) (f : M.toSubmoduleModel.endomorphismAlgebra) (hf : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D.z v).step a) :
    (∀ e, (D.sectionSubmodule e).mapEnd f ≤ D.sectionSubmodule e) ∧ (∀ e e', (D.shiftPreimageFamily e e').mapEnd f ≤ D.shiftPreimageFamily e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.supportFiltration.eval2 p).step a).mapEnd f ≤ (D.supportFiltration.eval2 p).step a := by
  have h₂ : ∀ e e', (D.shiftPreimageFamily e e').mapEnd f ≤ D.shiftPreimageFamily e e' := fun e e' => BoundedSubmoduleSystem.saturatedFamily_endo_le rfl rfl hf e e'
  refine ⟨fun e => BoundedSubmoduleSystem.product_endo_le rfl rfl hf e, h₂, fun p _ a => ?_⟩
  rw [Data2.supportFiltration_eval_step]
  exact BoundedSubmoduleSystem.genericFiber_endo_le (𝔟 := D.generatedFamily (D.stepIndex a)) (otherFamily4 := D.generatedFamily (D.stepIndex a)) (h₂ _) p

theorem cancelsOnSteps_support_genericFiber (n n' : M.F) (hn : Filtration2.IsOpposite n n') (D : Data2 M k) (hk : ∀ v, Filtration2.CancelsOnSteps n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : Filtration2.CancelsOnSteps n n' (D.supportFiltration.eval2 p) := fun a => by
  have hw := (D.word_saturatedFamily_and_sections (𝒰 := {S | Filtration2.IsCellSplit n n' S}) (fun v b => .gen (hk v b)) (D.stepIndex a) (D.stepIndex a)).1
  have h := FiniteRankModel.compatible_of_generated hn (fun U hU => hU) (hw.map (evalRow p _))
  rwa [FiniteRankModel.filtration_pow_unit, FiniteRankModel.filtration_pow_unit, ← D.eval_generatedFamily_eq_diagonal _ hp, ← Data2.supportFiltration_eval_step] at h

theorem support_genericFiber_box_sum (c : CellDecomposition M) (D D' : Data2 M k) (hg : D'.g = D.g)
    (hk : ∀ v, Filtration2.CancelsOnSteps c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.supportFiltration.eval2 p = D.supportFiltration.eval2 p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, hTraceZeroOnRealSpan, total, hCommutantBound, steps, -, hEvalPairingCancels⟩ := c.exists_idempotent_of_opposite
  refine (Filtration2.box_eq_of_step_and_firstMoment_le (fun α β => BoundedSubmoduleSystem.inf_smul_step_le_step_add (n := ∑ v, a v) hTraceZeroOnRealSpan total steps
    (fun m α => ?_) α β) ?_).symm
  ·
    let shiftedData : Data2 M k := ⟨D.g, D.det, D.pairwise_first_rows_independent, fun v => (D.z v).translate2 (a v * m : ℤ),
      fun v => D.R v + (a v * m : ℤ).natAbs, fun v => (D.int v).translate2 _⟩
    have hs := support_step_reindex_translate D shiftedData (Function.Embedding.refl _) (fun v => (a v * m : ℤ))
      (fun v => ⟨1, (one_smul K _).symm⟩) (fun v => rfl) (fun w hw => absurd ⟨w, rfl⟩ hw) α
    have hb : α + ((∑ v, a v : ℕ) : ℝ) * m = α + ((∑ v, (a v * m : ℤ) : ℤ) : ℝ) := by
      push_cast [Finset.sum_mul]
      rfl
    change ((D.supportFiltration.step α).eval2 p).mapEnd (π m) ≤ (D'.supportFiltration.step (α + ((∑ v, a v : ℕ) : ℝ) * m)).eval2 p
    rw [hb, ← hs]
    exact BoundedSubmoduleSystem.genericFiber_endo_le (fun e => BoundedSubmoduleSystem.supportFiltration_endo_le (D := shiftedData) hg (fun v b => by
      rw [hz v]; exact BoundedSubmoduleSystem.proj_translate_step_le_add_smul hCommutantBound (fun b m => (hEvalPairingCancels _).1 (hk v b) m) (a v) m b) _ e) p
  · rw [Data2.supportFiltration_degree_eq_sum _ hp, Data2.supportFiltration_degree_eq_sum _ hp]
    simp only [hz, Filtration2.degree_box, Filtration2.degree_smul, Finset.sum_add_distrib]
    push_cast [Finset.sum_mul]
    rfl

end LocalModels
end AuxiliaryTheory
