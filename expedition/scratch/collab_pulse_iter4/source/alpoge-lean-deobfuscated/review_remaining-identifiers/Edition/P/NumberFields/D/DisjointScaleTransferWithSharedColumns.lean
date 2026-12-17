/- Reading edition
Combines frame preservation for duplicated weights with shared columns and a √2 scaling
identity for duplicated weight vectors to establish disjoint scale transfer.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.W.WittCoordinateLawAssembly
import P.PrimeCoordinates.R.RenamingSupportsAndConjugation

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.PrimeCoordinates
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace DisjointScaleTransfer

private theorem weight_bound_sum_self_zero {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] (a : σ × Fin n → ℝ≥0) :
    hRelation3 S (sumWeightVector a a) 0 = √2 * hRelation3 S a 0 := by
  unfold hRelation3 blockMinGramForm
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, sumWeightVector, blockMinGram]
  ring

private theorem adapted_self_zero {τ : Type} [Fintype τ] (Z : τ → IntegerObservable) : IsAdapted Z Z 0 := by
  simp [IsAdapted, PrimeCoordinates.prob]

private theorem compatible_sum_of_compatible2 {A : LocalExpansionData} {𝒜 𝒜' σ σ' : Type} (P : A.pairConsistencyIndicator) (w : σ → 𝒜 → A.CoordPolynomial)
    (w' : σ' → 𝒜' → A.CoordPolynomial) (hw : IsFrameAtPrime P w) (hw' : IsFrameAtPrime P w') : IsFrameAtPrime P (blockDiagWeights w w') := by
  unfold IsFrameAtPrime IsFrame2 at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (PrimeCoordinates.PrimeFieldClosure (P.1 : ℕ))
    (PrimeCoordinates.PrimeFieldClosure (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, blockDiagWeights]

private theorem shared_weights_restrict_inr {R 𝒮 𝒜 σ : Type} [Zero R] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    (fun α => splitDoubledWeights w α ∘ Sum.inr) =
      blockDiagWeights (fun α => w α ∘ Sum.inr) (fun α => w α ∘ Sum.inr) := by
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> rfl

private theorem is_frame_shared_weights_restrict_inr {A : LocalExpansionData} {𝒮 𝒜 σ : Type} (P : A.pairConsistencyIndicator) (w : σ → 𝒮 ⊕ 𝒜 → A.CoordPolynomial)
    (h : IsFrameAtPrime P fun α => w α ∘ Sum.inr) : IsFrameAtPrime P fun α => splitDoubledWeights w α ∘ Sum.inr := by
  rw [shared_weights_restrict_inr]
  exact compatible_sum_of_compatible2 P _ _ h h

private theorem is_frame_shared_weights {A : LocalExpansionData} {𝒮 𝒜 σ : Type} (P : A.pairConsistencyIndicator) (w : σ → 𝒮 ⊕ 𝒜 → A.CoordPolynomial)
    (h : IsFrameAtPrime P fun α => w α ∘ Sum.inr) : IsFrameAtPrime P (splitDoubledWeights w) := by
  have h2 := is_frame_shared_weights_restrict_inr P w h
  unfold IsFrameAtPrime IsFrame2 at h2 ⊢
  exact LinearIndependent.of_comp
    (LinearMap.funLeft (PrimeCoordinates.PrimeFieldClosure (P.1 : ℕ)) (PrimeCoordinates.PrimeFieldClosure (P.1 : ℕ)) (Sum.inr : 𝒜 ⊕ 𝒜 → 𝒮 ⊕ 𝒜 ⊕ 𝒜)) h2

private theorem compatible_first_copy_projection {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    IsRowFormPullback (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
      w (splitDoubledWeights w ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim (fun α => u (.inr α)) 0), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [tripleForm, Fintype.sum_sum_type, splitDoubledWeights]

private theorem compatible_second_copy_projection {R 𝒮 𝒜 σ : Type} [CommRing R] [Fintype 𝒮] [Fintype 𝒜] (w : σ → 𝒮 ⊕ 𝒜 → R) :
    IsRowFormPullback (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
      w (splitDoubledWeights w ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => ?_, fun u => ⟨Sum.elim (fun s => u (.inl s)) (Sum.elim 0 (fun α => u (.inr α))), ?_⟩⟩,
    fun α v => ?_⟩
  · funext l; rcases l with l | l <;> rfl
  · funext l; rcases l with l | l <;> rfl
  · simp [tripleForm, Fintype.sum_sum_type, splitDoubledWeights]

end DisjointScaleTransfer

theorem disjoint_scale_transfer_reduction : heightTransferConsequence2 := by
  intro hSlopeInput transfer hSlopeBase hSlopeStep hFiltrationLaws A n K hK 𝒮 𝒜 σ _ _ _ _ _ _ Z₀ Z z₀ z I₀ I w a y e i c
    hDataZ hConeMeasurable hSumNonneg21 hZProp4 hPScale hy hc
  obtain ⟨hyMem, hrep⟩ := hy
  obtain ⟨hComp, -, -, -, -, -, -, hCoordLaw, hCoordLawNext, -, -, hCompat26, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  obtain ⟨V, I'', hDisjNew, hV⟩ := hCoordLaw (I₀ ∪ I) z
  have hDependsOn : ∀ β, DependsOn (Sum.elim Z₀ Z β) ((I₀ ∪ I : Finset CoordSlot) : Set CoordSlot) := by
    rintro (s | α)
    · exact (hSumNonneg21 s).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (hZProp4 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have hBaseRel : JointLawApproximation (Sum.elim Z₀ (Sum.elim Z V)) (Sum.elim z₀ (Sum.elim z z)) 0 := by
    have h := hCoordLawNext (Sum.elim Z₀ Z) (Sum.elim z₀ z) 0 0 V (fun _ _ => 0) z (fun _ => 0) (I₀ ∪ I) I''
      hV hDisjNew (fun _ => (dependsOn_const (0 : ℤ)).mono (Set.empty_subset _)) hDependsOn hDataZ (fun _ => le_rfl)
      (by simp [prob])
    have h2 : JointLawApproximation (Sum.elim (Sum.elim Z₀ Z) V) (Sum.elim (Sum.elim z₀ z) z) 0 := by simpa using h
    have h3 := hComp _ _ _ h2 (Equiv.sumAssoc 𝒮 𝒜 𝒜).symm.toEmbedding
    convert h3 using 1 <;> funext x <;> rcases x with s | α | α <;> first | rfl | simp [Equiv.sumAssoc]
  have hZc : JointLawApproximation Z z 0 := hComp _ _ _ hDataZ Function.Embedding.inr
  obtain ⟨g, hgSpec, hoff⟩ := hCompat26 Z V (I ∪ I'') 0
    (fun α => (hZProp4 α).mono (Finset.coe_subset.2 Finset.subset_union_left))
    (fun α => (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right))
    (by rw [hV.2]; exact hZc.2)
  have hDisjoint18 : Disjoint I₀ (I ∪ I'') :=
    Finset.disjoint_union_right.2 ⟨hConeMeasurable, hDisjNew.mono_left Finset.subset_union_left⟩
  have hRenameFix : CancelsOnSteps I₀ g :=
    PrimeCoordinates.Renaming.rename_eq_of_disjoint hgSpec hDisjoint18.symm (PrimeCoordinates.Locality.restrict_dependsOn I₀)
  have hFixBase : ∀ s, rename2 g (Z₀ s) = Z₀ s := fun s => PrimeCoordinates.Renaming.rename_eq_of_disjoint hgSpec hDisjoint18.symm (hSumNonneg21 s)
  have hDepends7 : ∀ α, DependsOn (Sum.elim Z V α) ((I ∪ I'' : Finset CoordSlot) : Set CoordSlot) := by
    rintro (α | α)
    · exact (hZProp4 α).mono (Finset.coe_subset.2 Finset.subset_union_left)
    · exact (hV.1 α).mono (Finset.coe_subset.2 Finset.subset_union_right)
  have hOneApply : ∀ {τ : Type} [Fintype τ] (X : τ → IntegerObservable), renameFamily2 1 X = X :=
    fun X => funext fun _ => PrimeCoordinates.RenamingInvariance.rename_one _
  have hQ : c ≤ K.Q ^ 200 := by
    have hPowLe : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hK.Q_lower_bound]) (by norm_num)
    omega
  have hLaws := hFiltrationLaws K hK
  have hGY : K.HasScaledBounds c (g • y) := (hLaws.mv g y hyMem.1).2.2.1 c hyMem
  have ht := transfer K.S y (g • y) (hLaws.low c y hyMem hQ) (hLaws.low c (g • y) hGY hQ)
  refine ⟨g, V, I ∪ I'', hRenameFix, hDisjoint18, hDepends7, fun P => DisjointScaleTransfer.is_frame_shared_weights_restrict_inr P w (hPScale P), hBaseRel, ⟨?_, ?_⟩,
    DisjointScaleTransfer.weight_bound_sum_self_zero K.S a⟩
  · have h := hLaws.box c c y (g • y) hyMem hGY (by omega)
    rwa [show c + c + 1 = 2 * c + 1 by omega] at h
  · refine (hSlopeInput K.S).mono ((hSlopeInput K.S).and hrep ht.2.2) ?_ ?_
    · push_cast
      nlinarith [hK.exceptionalPrimeBound_le_mu, hK.mu_nonneg]
    · rintro P hP ⟨hR, -, hd, -⟩
      have hF := DisjointScaleTransfer.is_frame_shared_weights P w (hPScale P)
      have mk := hSlopeStep K.S P (Sum.elim Z₀ Z) w a y e (i * K.π) hP hR
      have hl : K.S.IsFrameApproximationAtPrime P (Sum.elim Z₀ (Sum.elim Z V)) (splitDoubledWeights w ∘ Sum.inl) a y e (i * K.π) := by
        have happ : map_mem2 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inl α))))
            (Sum.elim Z₀ (Sum.elim Z V)) = Sum.elim Z₀ Z := by
          funext β ω; rcases β with s | α <;> rfl
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ 1 0 hDataZ.1
          (by rw [hOneApply, happ]; exact DisjointScaleTransfer.adapted_self_zero _) (DisjointScaleTransfer.compatible_first_copy_projection w)
        simpa only [one_smul, sub_zero] using this
      have hr : K.S.IsFrameApproximationAtPrime P (Sum.elim Z₀ (Sum.elim Z V)) (splitDoubledWeights w ∘ Sum.inr) a (g • y) e (i * K.π) := by
        have hRenamedEq : IsAdapted (renameFamily2 g (Sum.elim Z₀ Z))
            (map_mem2 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
              (Sum.elim Z₀ (Sum.elim Z V))) 0 := by
          have hFunEq : (fun ω => ∃ β, renameFamily2 g (Sum.elim Z₀ Z) β ω ≠
              map_mem2 (fun v : 𝒮 ⊕ 𝒜 ⊕ 𝒜 → ℤ => Sum.elim (fun s => v (.inl s)) (fun α => v (.inr (.inr α))))
                (Sum.elim Z₀ (Sum.elim Z V)) β ω) = fun ω => ∃ α, renameFamily2 g Z α ω ≠ V α ω := by
            funext ω
            apply propext
            constructor
            · rintro ⟨s | α, h⟩
              · exact (h (congrFun (hFixBase s) ω)).elim
              · exact ⟨α, h⟩
            · rintro ⟨α, h⟩
              exact ⟨.inr α, h⟩
          unfold IsAdapted
          rw [hFunEq]
          exact hoff
        have := mk.carry (Sum.elim Z₀ (Sum.elim Z V)) _ _ g 0 hDataZ.1 hRenamedEq (DisjointScaleTransfer.compatible_second_copy_projection w)
        simpa only [sub_zero] using this
      have hL : K.S.IsFrameApproximationAtPrime P (Sum.elim Z₀ (Sum.elim Z V)) (splitDoubledWeights w)
          (sumWeightVector a (0 : σ × Fin n → ℝ≥0)) y e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((hSlopeBase K.S P (splitDoubledWeights w) E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
          (fun _ _ => rfl) ?_).2]
        · exact hl.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · exact absurd ⟨α, rfl⟩ hx
          · rfl
      have hR' : K.S.IsFrameApproximationAtPrime P (Sum.elim Z₀ (Sum.elim Z V)) (splitDoubledWeights w)
          (sumWeightVector (0 : σ × Fin n → ℝ≥0) a) (g • y) e (i * K.π) := by
        refine ⟨hF, fun E hE => ?_⟩
        rw [((hSlopeBase K.S P (splitDoubledWeights w) E hP hF hE.1).sub Sum.inr _ a Sum.inr_injective
          (fun _ _ => rfl) ?_).2]
        · exact hr.2 E hE
        · rintro ⟨α | α, j⟩ hx
          · rfl
          · exact absurd ⟨α, rfl⟩ hx
      have hsum := (hSlopeStep K.S P _ _ _ y e (i * K.π) hP hL).box _ (g • y) e K.S.translateWitt hR' hd
      have hw : sumWeightVector a (0 : σ × Fin n → ℝ≥0) + sumWeightVector 0 a = sumWeightVector a a := by
        funext x
        rcases x with ⟨α | α, j⟩ <;> simp [sumWeightVector]
      rw [hw] at hsum
      exact (hSlopeStep K.S P _ _ _ _ _ _ hP hsum).controlled_approx_of_same_point _ _ _
        (by rw [dist_self]; linarith [hK.threshold_le_one]) le_rfl

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
