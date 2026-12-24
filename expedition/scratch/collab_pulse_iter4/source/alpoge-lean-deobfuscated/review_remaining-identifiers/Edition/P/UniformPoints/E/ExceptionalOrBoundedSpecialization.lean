/- Reading edition
Combines regular ratio constructions and projective height estimates to show that a
specialization is exceptional on selected coordinates or has uniformly bounded coordinate
heights.
-/

import P.UniformPoints.H.HeightDichotomyFromRecursiveStep
import P.UniformPoints.R.RegularRatiosAndEffectiveHeightTools

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.EffectiveHeightBounds.Y
open MvPolynomial IntermediateField Set GT UniformBounds2 Module NumberField ArithmeticCore.HeightTransfer2
theorem exceptional_or_coordinate_height_bound (hDualDerivations : DualDerivationsAndJacobianChange) (hAdaptedBasisProps : adaptedBasisProperties) (sub : GeneralTypeStableUnderBaseChange) (V : CertificateWiring.generalTypeRatiosGenerate) {G : ℕ → ℕ} (mono : Monotone G) (Lv : ArithmeticCore.ProjectiveHeights2.importedProjectiveLevelWith G)
    {g m M n : ℕ} (l : 2 ^ 2 ^ (g + 12) ≤ m) {K : Type} [Field K] [CharZero K] (hMLe25 : M ≤ g) (x : Fin M → K) (T : Fin n → Fin M)
    (top : adjoin ℚ (range x) = ⊤) (tb : IsTranscendenceBasis ℚ (x ∘ T)) (sz : ∀ b, EffectiveAlgebra.Vojta.AlgOfSize2 g (x ∘ T) (x b)) (gt : GeneralType2 ℚ K)
    (F : Type) [Field F] [NumberField F] (y : Fin M → F) (dg : finrank ℚ F ≤ g) (hDiscLe6 : (discr F).natAbs ≤ g) (sp : BoundContext.defectIdeal ℚ x ≤ BoundContext.defectIdeal ℚ y) :
    EffectiveAlgebra.Vojta.Exceptional2 (G (m + (g + 1) + g) * (g + 1)) (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ (G (m + (g + 1) + g) * (g + 1) : ℕ) := by
  have hnLeM : n ≤ M := by simpa using Fintype.card_le_of_injective T tb.1.injective.of_comp
  have l' : 2 ^ 2 ^ (n + 12) ≤ m := (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.add_le_add_right (hnLeM.trans hMLe25) 12))).trans l
  have m0 : 0 < m := (Nat.two_pow_pos _).trans_le l
  obtain ⟨D, hD, f, r, ind⟩ := exists_regular_independent_ratios hDualDerivations sub V tb gt l'
  clear l l'
  obtain ⟨B, hB⟩ := exists_basis_eq_derivations hD
  let X : ImportedHeightTransferSite M :=
    { K := K, n := n, x := Fin.cons 1 x, T := fun i => (T i).succ, D := B, one := rfl
      top := top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩)))
      basis := tb
      dual := fun i j => by rw [hB]; exact hD.dual i j }
  have size : X.Size2 (m + (g + 1)) := fun b => by
    refine Fin.cases ?_ (fun b => ?_) b
    · exact exceptional_mono2 (algOfSize_one (x ∘ T)) (by omega)
    · exact exceptional_mono2 (sz b) (by omega)
  have sec : ∀ i, X.CoordinateDomination (fun _ : Fin 1 => 1) m 0 (f i) := fun i O b hPlace _ _ => by
    obtain ⟨-, hCoordSpec, w, -, h⟩ := hPlace
    obtain ⟨u, p, q, c⟩ := exists_unit_coords_regular_quotient (r i).2 (r i).1 m0 (valuation_condition_of_residue_rank hAdaptedBasisProps gt.1 (r := n - 1) w tb (by omega) hCoordSpec h)
    have e : X.determinantValue u = BoundContext.logJacobianDet2 D u := (Matrix.det_transpose _).symm.trans (congrArg Matrix.det (Matrix.ext fun i j => by
      show B i (u j) / u j = D i (u j) / u j
      rw [hB]))
    refine ⟨u, e.trans_ne p, ?_, fun _ => c⟩
    rw [e, pow_zero, one_mul]
    exact q
  have c0 : count2 (fun _ : Fin 1 => 1) (fun _ => 0) (Fin.cons 1 y : Fin (M + 1) → F) = 0 := by
    unfold ArithmeticCore.HeightTransfer2.count2
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    refine hFixedPair fun h => ?_
    obtain ⟨b, h⟩ := h 0
    simp at h
  refine (Lv (m + (g + 1)) M 1 m (fun _ => 1) (fun _ => 0) X f ⟨by omega, fun _ => ⟨isHomogeneous_one _ _, bounded_one2 _⟩, fun i => i.elim0⟩ size m0
    (by omega) ⟨0, by rw [map_one]; exact one_ne_zero⟩ sec ind F (Fin.cons 1 y) fun P e => (aeval_dehomogenize_one y P).symm.trans
      (RingHom.mem_ker.1 (sp (RingHom.mem_ker.2 ((aeval_dehomogenize_one x P).trans e))))).imp (fun h => ?_) fun h i => le_mul_succ_of_log_abs_bound hDiscLe6 ((ht_le_of_forall_valuation_le y i).trans (h.trans ?_))
  · exact exceptional_mono2 (t := y ∘ T) h ((mono (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ g.succ_pos))
  · rw [c0, mul_zero, zero_add]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (Nat.add_le_add_left dg _))) (add_nonneg zero_le_one ?_)
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
theorem specialization_height_dichotomy (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) : UniformPoints2.Y.HeightDichotomyFromRecursion := fun V Lv =>
  ⟨fun g => ack 19 (2 ^ 2 ^ (g + 12) + (g + 1) + g + 5) * (g + 1), bound, fun _ _ _ _ _ hMLe25 _ x T top tb sz gt F _ _ y dg hDiscLe6 sp =>
    exceptional_or_coordinate_height_bound hDualDerivations hAdaptedBasisProps sub V (G := fun g => ack 19 (g + 5)) (fun _ _ h => ack_mono_right 19 (Nat.add_le_add_right h 5)) Lv le_rfl hMLe25 x T top tb sz gt F y dg hDiscLe6 sp⟩
end UniformPoints2.EffectiveHeightBounds.Y
