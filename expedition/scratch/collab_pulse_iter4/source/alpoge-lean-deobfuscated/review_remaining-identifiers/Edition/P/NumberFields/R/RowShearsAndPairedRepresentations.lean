/- Reading edition
Proves that separated row additions preserve local frames and combines representation
transfers, paired weight comparisons and exponential estimates to establish shear and
renaming reductions.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 SeparatedByPoints)

namespace ValueRepresentation

theorem linear_independent_row_add {K V σ B : Type} [Field K] [AddCommGroup V] [Module K V] [Finite σ]
    [DecidableEq σ] [Fintype B] {top bot : B → σ} (hsep : SeparatedByPoints top bot) (t : B → K) {v : σ → V}
    (hWitness : LinearIndependent K v) :
    LinearIndependent K fun α => v α + ∑ β, if top β = α then t β • v (bot β) else 0 := by
  have := Fintype.ofFinite σ
  rw [Fintype.linearIndependent_iff] at hWitness ⊢
  intro g hg
  set g' : σ → K := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * t β else 0 with hg'
  have e1 : ∑ α, g α • (v α + ∑ β, if top β = α then t β • v (bot β) else 0) =
      ∑ α, g α • v α + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_ite, _root_.smul_zero]
    congr 1
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ γ, g' γ • v γ = ∑ γ, g γ • v γ + ∑ β, g (top β) • t β • v (bot β) := by
    simp only [hg', add_smul, Finset.sum_add_distrib, Finset.sum_smul, ite_smul, _root_.zero_smul]
    congr 1
    rw [Finset.sum_comm]
    simp [mul_smul]
  have h0 := hWitness g' (by rw [e2, ← e1, hg])
  have htop : ∀ β, g (top β) = 0 := by
    intro β
    have hSepNe : ∀ β', ¬bot β' = top β := fun β' h => hsep.2 β β' h.symm
    simpa [hg', hSepNe] using h0 (top β)
  intro γ
  simpa [hg', htop] using h0 γ

theorem row_add_neg_cancel {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hsep : SeparatedByPoints top bot) (c : B → R) (w : σ → 𝒜 → R) :
    addRowsWithCoefficients top bot (-c) (addRowsWithCoefficients top bot c w) = w := by
  funext α l
  have hb : ∀ β, addRowsWithCoefficients top bot c w (bot β) l = w (bot β) l := fun β => by
    simp [addRowsWithCoefficients, hsep.2 _ β]
  simp only [addRowsWithCoefficients] at hb ⊢
  simp only [hb, Pi.neg_apply]
  rw [add_assoc, ← Finset.sum_add_distrib, add_eq_left]
  exact Finset.sum_eq_zero fun β _ => by split_ifs <;> ring

theorem compatible_row_add_of_separated {A : LocalExpansionData} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B] (P : A.pairConsistencyIndicator)
    {top bot : B → σ} (hsep : SeparatedByPoints top bot) (c : B → A.CoordPolynomial) {w : σ → 𝒜 → A.CoordPolynomial} (h : IsFrameAtPrime P w) :
    IsFrameAtPrime P (addRowsWithCoefficients top bot c w) := by
  unfold IsFrameAtPrime IsFrame2 at h ⊢
  convert linear_independent_row_add hsep (fun β => (P.2 (c β)).coeff 0) h using 1
  funext α l
  simp only [Matrix.of_apply, addRowsWithCoefficients, map_add, map_sum, Finset.sum_apply, Pi.add_apply]
  rw [← WittVector.constantCoeff_apply, map_add, map_sum]
  simp only [apply_ite, map_mul, map_zero, WittVector.constantCoeff_apply, ite_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul]

theorem local_frame_row_add_iff {A : LocalExpansionData} {𝒜 σ B : Type} [Finite σ] [DecidableEq σ] [Fintype B]
    (P : A.pairConsistencyIndicator) {top bot : B → σ} (hsep : SeparatedByPoints top bot) (c : B → A.CoordPolynomial) (w : σ → 𝒜 → A.CoordPolynomial) :
    IsFrameAtPrime P (addRowsWithCoefficients top bot c w) ↔ IsFrameAtPrime P w := by
  refine ⟨fun h => ?_, compatible_row_add_of_separated P hsep c⟩
  simpa [row_add_neg_cancel hsep c w] using compatible_row_add_of_separated P hsep (-c) h

theorem adapted_inverse_rename_of_left_inverse {𝒜 : Type} {Z : 𝒜 → IntegerObservable} {φ ψ : (𝒜 → ℤ) → 𝒜 → ℤ} {g : finiteRenamingGroup} {π : ℝ}
    (hoff : IsAdapted (renameFamily2 g Z) (map_mem2 φ Z) π) (hψ : ∀ v, ψ (φ v) = v) : IsAdapted (renameFamily2 g⁻¹ Z) (map_mem2 ψ Z) π := by
  let e : SampleDomain ≃ᵐ SampleDomain :=
    { toEquiv := g.1, measurable_toFun := measurable_renaming g, measurable_invFun := measurable_renaming g⁻¹ }
  have hP : uniformProductMeasure.map e = uniformProductMeasure := map_renaming_eq_self g
  unfold IsAdapted PrimeCoordinates.prob at hoff ⊢
  refine le_trans (measureReal_mono (s₂ := e ⁻¹' {ω | ∃ α, renameFamily2 g Z α ω ≠ map_mem2 φ Z α ω})
    fun ω hω => ?_) (le_of_eq_of_le ?_ hoff)
  · obtain ⟨β, hβ⟩ := hω
    by_contra hc
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hc
    have hWitness : (fun α => Z α ω) = φ fun α => Z α (g.1 ω) := funext fun α => by
      simpa [renameFamily2, map_mem2, e] using hc α
    apply hβ
    change Z β (g.1 ω) = ψ (fun α => Z α ω) β
    rw [hWitness, hψ]
  · simp only [Measure.real]
    rw [← e.map_apply, hP]

theorem mono_error_antitone_parameter {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.pairConsistencyIndicator} {Z : 𝒜 → IntegerObservable} {w : σ → 𝒜 → A.CoordPolynomial} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' p p' : ℝ} (h : S.IsFrameApproximationAtPrime P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.IsFrameApproximationAtPrime P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem zero_weights_zero_target {A : LocalExpansionData} {n : ℕ} (S : IntervalDimensionModel A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] {P : A.pairConsistencyIndicator} (hP : P ∈ S.W) (Z : 𝒜 → IntegerObservable) {w : σ → 𝒜 → A.CoordPolynomial} (hw : IsFrameAtPrime P w)
    (p : ℝ) : S.IsFrameApproximationAtPrime P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hξ := (S.cont P hP).spanningFamily.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
  have hr := LocalExpansionData.reduce_smul P (0 : ℝ≥0) (0 : A.M.F)
  rw [_root_.smul_zero] at hξ
  simp only [MetricCone.zero_smul'] at hr hξ
  have hXiZero : S.point2 w 0 P E = 0 := hξ
  rw [hr, hXiZero, dist_self]

end ValueRepresentation

open ValueRepresentation in
theorem value_representation_reduction : transferInputReduction := by
  intro hPrimeDensity transfer point move hSwitch hStep A n K hN 𝒜 σ _ _ _ _ Z w
  have hL := hStep K hN
  have hM := hPrimeDensity K.S
  have hπ : 0 < K.π := hN.piBound2.1
  have hMuBound : K.S.levelBounds3 ≤ K.μ := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 20 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.Q_lower_bound] : 1 ≤ K.Q))
    nlinarith [hN.levelBounds3.1, hN.levelBounds3.2.1]
  have hμ : 0 ≤ K.μ := hN.levelBounds3.1.trans hMuBound
  have hSmall : K.S.translateWitt ≤ 1 := by
    have hQ : (1 : ℝ) ≤ (K.Q : ℝ) ^ 60 :=
      one_le_pow₀ (by exact_mod_cast (by linarith [hN.Q_lower_bound] : 1 ≤ K.Q))
    exact hN.tr.1.trans (div_le_one_of_le₀ hQ (by positivity))
  refine
    { mono := ?_, carry := ?_, back := ?_, box := ?_, smul := ?_, hCardBound4 := ?_, zero := ?_,
      shearMatrix := ?_, shift_compat := ?_ }
  · intro a y e e' i i' c c' h he hi hc
    refine ⟨hL.mono c c' y h.1 hc, hM.mono h.2
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hμ) fun P _ hq => mono_error_antitone_parameter K.S hq he
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hπ.le)⟩
  · intro 𝒜' _ _ Z' φ w' g a y e i i' c hloc hoff hCompat34 h
    refine ⟨(hL.mv g y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z' φ w' g _ hloc hoff hCompat34
    have hc : ((i + i' : ℕ) : ℝ) * K.π - i' * K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro φ ψ w' g a y e i c hloc hoff hψ hCompat34 h
    refine ⟨(hL.mv g⁻¹ y h.1.1).2.2.1 c h.1, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).carry Z ψ w' g⁻¹ _ hloc (adapted_inverse_rename_of_left_inverse hoff hψ) hCompat34
    have hc : ((i + 1 : ℕ) : ℝ) * K.π - K.π = i * K.π := by push_cast; ring
    rwa [hc] at h'
  · intro a b y y' e e' i c c' h h' hcc
    have hQPow : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by linarith [hN.Q_lower_bound]) (by norm_num)
    have hlo : K.S.ActiveKeysBounded y := hL.low c y h.1 ((Nat.le_add_right c c').trans (hcc.trans hQPow))
    have hLow : K.S.ActiveKeysBounded y' := hL.low c' y' h'.1 ((Nat.le_add_left c' c).trans (hcc.trans hQPow))
    refine ⟨hL.box c c' y y' h.1 h'.1 hcc, hM.mono (hM.and (hM.and h.2 h'.2)
      (transfer K.S y y' hlo hLow).2.2) ?_ fun P hP hq => ?_⟩
    · push_cast
      linarith
    · exact mono_error_antitone_parameter K.S ((move K.S P Z w a y e _ hP hq.1.1).box b y' e' _ hq.1.2 hq.2.2.1)
        (by linarith) le_rfl
  · intro a y e i c N h
    refine ⟨hL.mono (N * c) ((N + 1) * c) _ (hL.smul N c y h.1)
      (Nat.mul_le_mul_right c (Nat.le_succ N)), hM.mono h.2 ?_ fun P hP hq => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ hμ
      exact_mod_cast Nat.le_mul_of_pos_left c (Nat.succ_pos N)
    · have h' := (move K.S P Z w a y e _ hP hq).smul (N : ℝ≥0)
      rwa [NNReal.coe_natCast] at h'
  · intro a y e i hs h
    refine ⟨hL.hCardBound4 y hs, hM.mono h.2 le_rfl fun P hP hq => ?_⟩
    have h' := (move K.S P Z w a y e _ hP hq).smul (K.k : ℝ≥0)
    rwa [NNReal.coe_natCast] at h'
  · intro i hw
    refine ⟨hL.zero, ?_⟩
    have h0 := hM.of_forall (q := fun P => K.S.IsFrameApproximationAtPrime P Z w 0 0 0 (i * K.π))
      fun P hP => zero_weights_zero_target K.S hP Z (hw P) _
    simpa [IntervalDimensionModel.IsWittRepresentation] using h0
  · intro B _ top bot c a y e i m hsep hc
    refine and_congr Iff.rfl ⟨fun h => hM.mono h le_rfl fun P hP hq => ?_,
      fun h => hM.mono h le_rfl fun P hP hq => ?_⟩
    · have hw : IsFrameAtPrime P w := (local_frame_row_add_iff P hsep c w).1 hq.1
      refine ⟨hw, fun E hE => ?_⟩
      rw [← ((point K.S P w E hP hw hE.1).shearMatrix top bot c hsep).2 a hc]
      exact hq.2 E hE
    · refine ⟨compatible_row_add_of_separated P hsep c hq.1, fun E hE => ?_⟩
      rw [((point K.S P w E hP hq.1 hE.1).shearMatrix top bot c hsep).2 a hc]
      exact hq.2 E hE
  · intro a y e i c h
    exact (hSwitch K.S Z).rep w a y e _ _ h.2

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace PairedRepresentation

private theorem adapted_prod_reindex_zero {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → IntegerObservable) (p : ℝ) :
    IsAdapted (renameFamily2 1 (Z ∘ Prod.map f id)) (map_mem2 (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, renameFamily2 1 (Z ∘ Prod.map f id) x ω ≠ map_mem2 (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [renameFamily2, map_mem2, PrimeCoordinates.rename_eq_self_iff.mpr (one_mem _)]
    rfl
  simp only [IsAdapted, Nat.cast_zero, zero_mul]
  exact (PrimeCoordinates.Locality.prob_eq_zero h).le

end PairedRepresentation

theorem paired_representation_reduction : transferChainReduction := by
  intro hSlopeInput hSlopeBase hFirstConsequence hStageInput A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c hDataZ hf hint hab
    hZeroOffDiag hrep
  have hrows := (hStageInput K).1 σ
  have hsub : K.WittRepresentable Z (K.indexedBlockRow σ ∘ f) b y e i c := by
    have h := (hFirstConsequence K hK (Z ∘ Prod.map f id) (K.indexedBlockRow τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.indexedBlockRow σ ∘ f) 1 b y e i 0 c (fun _ => hDataZ _) (PairedRepresentation.adapted_prod_reindex_zero f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (hSlopeInput K.S).mono hsub.2 le_rfl fun P hP hPExtra => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((hSlopeBase K.S P (K.indexedBlockRow σ) E hP (hrows.frame P) hE.1).sub f a b hf hab hZeroOffDiag).2]
  exact hPExtra.2 E hE

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E.InfiniteDepthScaling (SeparatedByPoints)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem paired_rows_separated {ι : Type} {dep : ι → ℕ} :
    SeparatedByPoints (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep)) fun β => (β, true) :=
  ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩

private theorem paired_weight_comparison_of_le {ι : Type} {dep : ι → ℕ} {n : ℕ} (s t : SignedDigitExpansion dep → ℝ≥0)
    (ξ : ℝ≥0) (β : SignedDigitExpansion dep) (hst : s β ≤ t β) (l : ℕ) :
    tailWeight (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, false), j)) l ≤
      tailWeight (fun j : Fin n => (ξ • G.wt (n := n) dep s t) ((β, true), j)) l := by
  unfold tailWeight
  have hmul : ξ * s β ≤ ξ * t β := by gcongr
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt, Bool.false_eq_true, ite_true, ite_false]
  split_ifs <;> simp [hmul]

theorem paired_weight_shear_reduction : PairedWeightShearReduction := by
  intro hHyp _ A n K hK ι _ _ dep F z z' s t ξ y e i m hst h
  have hfr : shearedCoordinateRows K dep z' = addRowsWithCoefficients (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep))
      (fun β => (β, true)) (fun β => K.val (z' (G.SignedDigitExpansion.slot β)) - K.val (z (G.SignedDigitExpansion.slot β)))
      (shearedCoordinateRows K dep z) := by
    funext α x
    rcases α with ⟨β, _ | _⟩
    · simp only [shearedCoordinateRows, G.survives, addRowsWithCoefficients]
      simp
      ring
    · simp [shearedCoordinateRows, G.survives, addRowsWithCoefficients]
  rw [hfr]
  refine ((hHyp K hK F (shearedCoordinateRows K dep z)).shearMatrix (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep))
    (fun β => (β, true)) _ _ y e i m paired_rows_separated fun β => ?_).2 h
  rcases hst β with hle | heq
  · exact Or.inr (paired_weight_comparison_of_le s t ξ β hle)
  · exact Or.inl (by rw [heq, sub_self])

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2 SeparatedByPoints)

namespace ProfileRenaming

variable {A : LocalExpansionData} {n : ℕ}

theorem graded_family_mono19 {S : IntervalDimensionModel A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → IntegerObservable}
    {p p' : ℝ} (h : S.StructuralData Z p) (hp : p ≤ p') : S.StructuralData Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem free_coordinate_cost_nonneg {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ freeCoordinateCost x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold freeCoordinateCost
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem free_coordinate_cost_empty {r : ℕ} (x : ℝ) : freeCoordinateCost x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [freeCoordinateCost]

theorem card_prod_value_coordinates (K : ValueContext A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem frame_error_le_quarter_pi {K : ValueContext A n} (h : K.Admissible6) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.logP2 - K.hXAux) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.logP2 - K.hXAux)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.hundred_mul_pow_le_pow (i := 60) (j := 80) (by norm_num), h.prime_pow_real_pos 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.logP2 - K.hXAux) * 4 = 8 * c * Real.exp (n * K.S.logP2 - K.hXAux) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.logP2 - K.hXAux) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux) := by ring
    _ ≤ K.π := h.piBound2.2

theorem shift_error_le_pi_div_q_pow {K : ValueContext A n} (h : K.Admissible6) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.hXAux) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.logP2 := mul_nonneg (Nat.cast_nonneg n) h.xs2.2.1
  have he : Real.exp (-K.hXAux) ≤ Real.exp (n * K.S.logP2 - K.hXAux) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.hXAux)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.hundred_mul_pow_le_pow (i := 35) (j := 80) (by norm_num), h.prime_pow_real_pos 35]
  rw [le_div_iff₀ (h.prime_pow_real_pos 20)]
  calc 2 * c * Real.exp (-K.hXAux) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.logP2 - K.hXAux) * (K.Q : ℝ) ^ 20 := by
          have := h.prime_pow_real_pos 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.logP2 - K.hXAux) := by ring
    _ ≤ K.π := h.piBound2.2

theorem pi_div_q_pow_le_quarter_pi {K : ValueContext A n} (h : K.Admissible6) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.piBound2.1.le (by norm_num)
    (by linarith [h.hundred_mul_pow_le_pow (i := 0) (j := 20) (by norm_num)])

end ProfileRenaming

open ProfileRenaming in
theorem profile_renaming_reduction : laminationConsequence := by
  intro hB A n K hK
  have hSumBound : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → IntegerObservable) (z : 𝒜 → ℝ) (i : ℕ),
      JointLawApproximation Z z 0 → (∀ α, K.hXAux ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.StructuralData Z (i * K.π) ∧ K.S.StructuralData Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i hDataZ hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := graded_family_mono19 ((hB Z z K.hXAux hDataZ).1 K.S hz) (frame_error_le_quarter_pi hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨graded_family_mono19 h4 ?_, h4⟩
    nlinarith [hK.piBound2.1]
  refine ⟨hSumBound, ?_⟩
  intro σ _ _ Z z hDataZ hσ
  have hx := hK.xs2.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_prod_value_coordinates]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (hSumBound Z (K.shiftedHeight z) i hDataZ (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (free_coordinate_cost_nonneg hx l.2))
  · rw [card_prod_value_coordinates]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.Q_lower_bound]) (by norm_num)))
  · intro α γ u hαγ hu
    have hCoordinateDependence : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have hZeroOffDiag : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have hExpBound37 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.shiftedHeight z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.shiftedHeight z l - K.hXAux) := by
      intro v hWitness l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := hWitness (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.shiftedHeight z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.hXAux) * Real.exp (freeCoordinateCost K.x l.2 - K.hXAux) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [ValueContext.shiftedHeight]; ring
          _ ≤ Real.exp (z α) * Real.exp (freeCoordinateCost K.x l.2 - K.hXAux) := by gcongr
          _ = Real.exp (K.shiftedHeight z l - K.hXAux) := by
              rw [← Real.exp_add]; congr 1; simp only [ValueContext.shiftedHeight, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.shiftedHeight z) K.hXAux hDataZ).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) hCoordinateDependence hZeroOffDiag hExpBound37
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        hSumEstimate4 (addCoordinateMultiple α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [hSumEstimate4, addCoordinateMultiple]
      · simp [hSumEstimate4, addCoordinateMultiple, hl]
    rw [he] at hg
    exact hg.trans (shift_error_le_pi_div_q_pow hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have hCoordinateDependence : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have hExpBound37 : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.shiftedHeight z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.shiftedHeight z l - K.hXAux) := by
      intro v hWitness l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := hWitness (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : freeCoordinateCost K.x (∅ : K.C) ≤ 2 * K.x * K.r + freeCoordinateCost K.x l.2 := by
          rw [free_coordinate_cost_empty]; linarith [free_coordinate_cost_nonneg hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.shiftedHeight z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.hXAux +
                (freeCoordinateCost K.x l.2 - K.hXAux)) := by
              gcongr; simp only [ValueContext.shiftedHeight]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.hXAux) *
                Real.exp (freeCoordinateCost K.x l.2 - K.hXAux) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (freeCoordinateCost K.x l.2 - K.hXAux) := by gcongr
          _ = Real.exp (K.shiftedHeight z l - K.hXAux) := by
              rw [← Real.exp_add]; congr 1; simp only [ValueContext.shiftedHeight, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.shiftedHeight z) K.hXAux hDataZ).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) hCoordinateDependence
      (fun v l hl => hnone v l hl) hExpBound37
    exact ⟨g, hg.trans ((shift_error_le_pi_div_q_pow hK hcard).trans (pi_div_q_pow_le_quarter_pi hK))⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
