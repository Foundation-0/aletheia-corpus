/- Reading edition
Proves that 1/(n+1) tends to zero along the hyperfilter and constructs extensions with
step fibers whose pairings against rounding points are controlled. These yield equalities
at regular rounding levels and perturbation statements.
-/

module

public import P.PrimeCoordinates.A.AffineWeightedSystemTransport
public import P.PrimeCoordinates.D.DualStepFibreGramComparisons
public import P.PrimeCoordinates.U.UltrapowerLimitsOfFiltrationPairs
import P.PrimeCoordinates.S.StepFiberDefectEstimates
import P.PrimeCoordinates.P.ProfileMixingAndUniformBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open EquivariantFiltrationPair ProfileRealizations WeightedCopies
private theorem tendsto_inv_succ_hyperfilter : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) (hyperfilter ℕ) (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
theorem exists_extension_step_fiber_gram_le (S : admissibleDefect K (finitaryGL p)) {X : EquivariantFiltrationPair S.src.a} {X' : EquivariantFiltrationPair S.tgt.a}
    (hX : S.d.AffineCompatible X X')
    (z : S.tgt.M.F) (hz : Filtration2.CancelsOnSteps X'.V X'.V' z) :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext S T) (Φ : EquivariantFamilyData (X.transfer3 E.i) 0) (Ψ : EquivariantFamilyData (X.transfer3 E.i).dualValuation 0),
      Φ.Good E.i ∧ pairing2 (T.d.toFiltration3 (T.src.a.toFiltration3 (swapCoords p 0 1) Ψ.sig)) (E.i'.toFiltration3 z) ≤
        pairing2 (T.d.toFiltration3 Φ.sig) (E.i'.toFiltration3 z) := by
  choose Φ Ψ pos var _ _ le using fun n : ℕ =>
    exists_step_fibers_map_gram_bound S.src.one S.d hX z hz (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrapower_extension (hyperfilter ℕ) S
  obtain ⟨Φ', -, ⟨hPhiLimitSpec, hΦ⟩, -, hpos, hPhiLimitAux⟩ := EquivariantFamilyData.exists_limit_of_cauchy E tendsto_inv_succ_hyperfilter Φ
  obtain ⟨psiLimit, -, ⟨hPsiLimitSpec, hΨ⟩, -⟩ := EquivariantFamilyData.exists_limit_of_cauchy (E.upper_companion (tau2 p)) tendsto_inv_succ_hyperfilter Ψ
  refine ⟨T, E.toExt, Φ', ?_⟩
  rw [← transfer_dual]
  refine ⟨psiLimit, ⟨fun Z => hpos Z (pos · Z), fun Y => hPhiLimitAux Y (var · Y)⟩, ?_⟩
  have hPsiSigHyperfilter : IsFlatAt (hyperfilter ℕ) fun n => S.src.a.toFiltration3 (swapCoords p 0 1) (Ψ n).sig :=
    hPsiLimitSpec.of_eventually_measure_eq fun n => FiniteRankModel.isoTransfer_preserves_total _ _ _
  have lim : ∀ {x : ℕ → S.src.M.F}, IsFlatAt (hyperfilter ℕ) x →
      Tendsto (fun n => pairing2 (S.d.toFiltration3 (x n)) z) (hyperfilter ℕ)
        (𝓝 (pairing2 (T.d.toFiltration3 (E.U.lim x)) (E.i'.toFiltration3 z))) :=
    fun hx => by
      rw [E.dimension_map_lim hx, E.target_embedding_eq_lim_const]
      exact E.U'.tendsto_scaled_inner (fun _ => S.tgt.one) (hx.of_eventually_measure_eq fun n => law_toFiltration _ _) (IsFlatAt.const z)
  have L := (lim hPsiSigHyperfilter).sub tendsto_inv_succ_hyperfilter
  rw [sub_zero, ← E.action_ultralimitFiltration _ hPsiLimitSpec] at L
  erw [hΦ, hΨ]
  exact le_of_tendsto_of_tendsto' L (lim hPhiLimitSpec) le
namespace AffineWeightedSystem
variable (σ : AffineWeightedSystem K p)
theorem sq_eq_rounding_error_integral {Y γ} (h : σ.Has2 Y γ) : Y.S ^ 2 = γ.roundingErrorIntegral σ.B.m := by
  have hc : ∀ i k, Compatible3 (![Y, σ.X] i) (![Y, σ.X] k) := by
    simp [Fin.forall_fin_two, h.compat, h.compat.symm, EquivariantFiltrationPair.compatible_refl]
  choose Φ _ _ admissibleMultiplicityFamilies _ using fun n : ℕ =>
    exists_step_fibers_with_defect_bounds σ.S.src.one ![Y, σ.X] hc 0 (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrapower_extension (hyperfilter ℕ) σ.S
  obtain ⟨Φ', -, -, hK, -⟩ := EquivariantFamilyData.exists_limit_of_cauchy E tendsto_inv_succ_hyperfilter Φ
  have sq := (σ.push E.toExt).size_sq_eq_weight_of_defect_nonpos (h.push E.toExt) Φ' (hK σ.X (admissibleMultiplicityFamilies · 1) 2 le_rfl)
  rwa [transfer_S σ.S.src.one, ProfileRealization.map_measure] at sq
private theorem mapped_shift_eq_rounding_of_gram_le {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) (Φ : EquivariantFamilyData (l • σ.X) 0)
    (Ψ : EquivariantFamilyData (l • σ.dualValuation.X) 0)
    (h : pairing2 (σ.S.d.toFiltration3 (σ.S.src.a.toFiltration3 (swapCoords p 0 1) Ψ.sig))
        (σ.B.level2 (GaloisWeightFamily.const l).roundingDeficit (GaloisWeightFamily.const l).extendedProfile3 0) ≤
      pairing2 (σ.S.d.toFiltration3 Φ.sig) (σ.B.level2 (GaloisWeightFamily.const l).roundingDeficit (GaloisWeightFamily.const l).extendedProfile3 0)) :
    σ.S.d.toFiltration3 Φ.shiftedVertexProduct = σ.B.level2 (GaloisWeightFamily.const l).roundingDeficit (GaloisWeightFamily.const l).extendedProfile3 0 := by
  obtain ⟨n1, -, -, hPhiLow, hPhiSpec⟩ := σ.constant_weight_fiber_decomposition hl Φ
  obtain ⟨-, -, -, hPsiLow, hPsiSpec⟩ := σ.dualValuation.constant_weight_fiber_decomposition (by simpa using hl) Ψ
  set γ := GaloisWeightFamily.const (p := p) l
  have hRoundingZeroNeOne := isolatedAt_principal_of_ne σ.B γ.roundingDeficit γ.extendedProfile3 zero_ne_one
  have hDualCongruenceEq : σ.dualValuation.B.level2 γ.extendedProfile3 γ.roundingDeficit 1 = σ.B.level2 γ.roundingDeficit γ.extendedProfile3 1 := by
    simp only [ProfileRealization.level2, ProfileRealization.dual_realize, dual_f, dual_h]
    exact box_comm _ _
  have e1 := (σ.B.profile_difference_opposite_swap γ.extendedProfile3 γ.roundingDeficit 1).inner_box_left_of_compatible (IsOrthogonalWithZeroGram.level2 (fun δ => hPhiSpec δ 1 le_rfl) _ _).1
    (hRoundingZeroNeOne.level2 _ _).1
  rw [← hPhiLow, (hRoundingZeroNeOne.level2 _ _).2, add_zero] at e1
  rw [EquivariantDimensionMap.toFiltration_equivariant] at h
  change pairing2 (σ.S.tgt.a.toFiltration3 _ (σ.dualValuation.S.d.toFiltration3 Ψ.sig)) _ ≤ _ at h
  rw [hPsiLow, hDualCongruenceEq, action_box, transfer_principal_one_zero] at h
  refine eq_of_norm_le_and_sq_le_gram (le_of_eq ?_) ?_
  · rw [EquivariantDimensionMap.toFiltration3, norm_toFiltration, n1, σ.sq_eq_rounding_error_integral (σ.smul_const_weight l), ← σ.B.rounding_difference_norm_sq σ.S.tgt.one γ 0,
      ProfileRealization.profile_difference_norm_sq_eq, ProfileRealization.profile_difference_norm_sq_eq]
    congr 1
    ext
    ring
  · rw [inner_comm, ← e1, inner_comm]
    refine le_trans ?_ h
    rw [inner_comm]
    refine le_trans (le_of_eq ?_) (inner_box_left_of_compatible _ _ _)
    rw [inner_self, ← sub_eq_iff_eq_add, sub_self, eq_comm, ← transfer_principal_one_zero, gram_action2, inner_comm, ← hDualCongruenceEq]
    exact (IsOrthogonalWithZeroGram.level2 (B := σ.dualValuation.B) (fun δ => hPsiSpec δ 1 le_rfl) _ _).2
theorem exists_regular_rounding_step_fiber {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) :
    ∃ (T : admissibleDefect K (finitaryGL p)) (E : Ext σ.S T) (Φ : EquivariantFamilyData ((l • σ.X).transfer3 E.i) 0), Φ.Good E.i ∧
      T.d.toFiltration3 Φ.shiftedVertexProduct = (σ.push E).B.level2 (GaloisWeightFamily.const l).roundingDeficit (GaloisWeightFamily.const l).extendedProfile3 0 := by
  set γ := GaloisWeightFamily.const (p := p) l
  have hc := fun δ => (σ.B.realizations_compatible δ γ).congr ⟨rfl, rfl⟩ (σ.B.realize_const_eqv_smul l)
  obtain ⟨T, E, Φ, Ψ, good, le⟩ := exists_extension_step_fiber_gram_le σ.S (σ.isActiveSlot.smul l) (σ.B.level2 γ.roundingDeficit γ.extendedProfile3 0)
    ((l • σ.X').opposite_V.compatible_box
      (by simpa [projectiveVector, EquivariantFiltrationPair.f] using ((hc γ.roundingDeficit).cancels_plane_projective_values (0 : ZMod p)).2.1)
      ((hc γ.extendedProfile3).cancels_plane_projective_values OnePoint.infty).2.2)
  obtain ⟨Φ₁, s₁, b₁⟩ := stepFiber_transport_of_eq (transfer_smul3 E.i l σ.X) Φ
  obtain ⟨Ψ₁, s₂, -⟩ :=
    stepFiber_transport_of_eq ((congrArg EquivariantFiltrationPair.dualValuation (transfer_smul3 E.i l σ.X)).trans (dual_smul l _)) Ψ
  have level2 : (σ.push E).B.level2 γ.roundingDeficit γ.extendedProfile3 0 = E.i'.toFiltration3 (σ.B.level2 γ.roundingDeficit γ.extendedProfile3 0) := by
    rw [ProfileRealization.level2, ProfileRealization.level2, ProfileRealization.map_realize, ProfileRealization.map_realize]
    exact (isoTransfer_add _ _ _ _).symm
  refine ⟨T, E, Φ, good, ?_⟩
  rw [← b₁]
  exact (σ.push E).mapped_shift_eq_rounding_of_gram_le (by simpa using hl) Φ₁ Ψ₁ (by rw [s₁, s₂, level2]; exact le)
private theorem eventually_exists_sum_and_diff_certificates {l : ℝ≥0} (hl : 0 < l) {G γ} (h : σ.Has2 G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ≥0), ∃ Y₁ Y₂, IsCompatibleSum (l • σ.X) (ε • G) Y₁ ∧ IsCompatibleSum (ε • G) Y₂ (l • σ.X) ∧
      σ.Has2 Y₁ ((GaloisWeightFamily.const l).add (γ.smul ε)) ∧ σ.Has2 Y₂ ((GaloisWeightFamily.const l).weightTruncatedSub (γ.smul ε)) := by
  obtain ⟨R, hR⟩ := PrimeWeights.finite_bddAbove γ
  filter_upwards [nhdsWithin_le_nhds
    (((show Continuous fun ε : ℝ≥0 => ε * (C + R) by fun_prop).tendsto' 0 0 (zero_mul _)).eventually
      (gt_mem_nhds hl))] with ε hε
  have hX := (σ.smul_const_weight l).compat.symm
  have hG' : Compatible3 (ε • G) σ.X := by simpa only [EquivariantFiltrationPair.one_smul3] using h.compat.symm.smul ε 1
  have hc := h.compat.smul l ε
  have cG : σ.S.d.AffineCompatible (ε • G) (σ.B.weight3 (γ.smul ε)) := by
    have e := σ.B.smul ε γ (γ.smul ε) fun _ => rfl
    exact (h.isActiveSlot.smul ε).congr ⟨rfl, rfl⟩ ⟨e.1.symm, e.2.symm⟩
  have hProductLeEps := (mul_le_mul_of_nonneg_left le_self_add zero_le').trans hε.le
  obtain ⟨Y₂, hYTransport⟩ :=
    (hG.smul ε).trans (by rw [EquivariantFiltrationPair.smul_smul2]; exact EquivariantFiltrationPair.le_smul σ.X hProductLeEps) hc.symm
  refine ⟨_, Y₂, is_sum_box hc, hYTransport, ⟨((is_sum_box hc).realizations_compatible hX hG').symm, ?_⟩,
    ⟨(hYTransport.compatible_right_of_sum hG' hX).symm, ?_⟩⟩
  · exact (σ.smul_const_weight l).isActiveSlot.sum2 cG (is_sum_box hc) (σ.B.add _ _ _ fun _ => rfl)
  · exact cG.cancel_left2 (σ.smul_const_weight l).isActiveSlot hYTransport (σ.B.realize_add_on_interval fun μ hμ => (add_tsub_cancel_of_le
    ((mul_le_mul_of_nonneg_left ((hR μ hμ).trans le_add_self) zero_le').trans hε.le)).symm)
theorem has_defect_bound_of_regular_rounding {l : ℝ≥0} (hl : IsRegularRoundingLevel p σ.B.m l) {G γ} (h : σ.Has2 G γ) {C : ℝ≥0}
    (hG : Le G (C • σ.X)) {N : FiniteRankModel.{0} K} {a' : GroupAction2 (finitaryGL p) N} (i : EquivariantEmbedding σ.S.src.a a')
    (Φ : EquivariantFamilyData ((l • σ.X).transfer3 i) 0) (hΦ : Φ.Good i) :
    Φ.HasDefectBound (G.transfer3 i) 0 := by
  have hN : N.mass2 = 1 := (mass_eq_of_dimensionMap i.pushforward2.toDimensionPreservingMap).trans σ.S.src.one
  have hc : Compatible3 (G.transfer3 i) ((l • σ.X).transfer3 i) :=
    (transfer_compatible_iff i).2 (by simpa only [EquivariantFiltrationPair.one_smul3] using h.compat.symm.smul 1 l)
  have := σ.B.fin
  have c0 : 2 * ((p : ℝ) + 1) * sectionMassDefect ((G.transfer3 i).f 0) ((G.transfer3 i).h 0) Φ.H₀ ≤ 0 := by
    refine nonpos_of_small_linear_bound (D := 4 * ((p + 1) * norm2 ((G.transfer3 i).f 0)) ^ 2)
      (profile_estimate_at_regular_level σ.B.m σ.B.supp hl γ) ?_
    filter_upwards [σ.eventually_exists_sum_and_diff_certificates hl.1 h hG] with ε ⟨Y₁, Y₂, s₁, s₂, h₁, h₂⟩
    have b := sum_certificate_energy_bound hN (sumCertificate_transfer s₁ i) (sumCertificate_transfer s₂ i) (hΦ.2 Y₁) (hΦ.2 Y₂)
    rw [transfer_S σ.S.src.one, transfer_S σ.S.src.one, transfer_S σ.S.src.one, σ.sq_eq_rounding_error_integral h₁, σ.sq_eq_rounding_error_integral h₂,
      σ.sq_eq_rounding_error_integral (σ.smul_const_weight l), transfer_smul3 i ε G, sectionMassDefect, EquivariantFiltrationPair.f, EquivariantFiltrationPair.h, smul_F, smul_H,
      inner_smul_right2, inner_smul_right2, normOf_smul] at b
    rw [sectionMassDefect, EquivariantFiltrationPair.f, EquivariantFiltrationPair.h]
    nlinarith [b]
  have zero := nonpos_of_mul_nonpos_right c0 (by positivity)
  have h2 := cancels_at_two_H0_of_compatible hc (hΦ.1 (G.f 2)) (hΦ.1 (G.h 2))
  have hV := cancels_on_steps_H_zero hc (by rw [(transfer_filtrations G i).1]; exact hΦ.1 G.V)
    (by rw [(transfer_filtrations G i).2]; exact hΦ.1 G.V')
  have o := isOpposite_f_h (G.transfer3 i) 0
  have h1 :=
    cancels_at_one_of_zero_and_steps ((o.compatible_iff_inner_add_eq_zero _).2 (le_antisymm (o.inner_add_inner_nonpos _) (by rw [sectionMassDefect] at zero; linarith))) hV
  intro j hj
  interval_cases j
  · exact zero
  · exact defect_nonpos_of_cancels_at h1
  · exact defect_nonpos_of_cancels_at h2
end AffineWeightedSystem

end AuxiliaryTheory.PrimeCoordinates
