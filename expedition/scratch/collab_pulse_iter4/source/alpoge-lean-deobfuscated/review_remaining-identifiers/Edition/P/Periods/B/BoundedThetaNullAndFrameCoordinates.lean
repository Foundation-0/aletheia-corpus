/- Reading edition
Combines finiteness of coordinate changes, Fourier estimates and norm bounds to construct
a finite coordinate system representing theta constants and scaled fourth powers of frame
determinants.
-/

import P.Periods.T.ThetaFrameNormLowerBound
import P.Periods.W.WeightedThetaFrameSystems

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 HeightConstants

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem finite_criteria_card_le (hM : M ≠ 0) (p : CharacteristicPermutation g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → LayeredIndex (Fin g) M → LayeredIndex (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.hPhasePow b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| CharacteristicPermutation.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (LayeredIndex (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_phase_eq_one (hM : M ≠ 0) (s : CharacteristicPermutation g M) (b c : LayeredIndex (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖thetaCharacteristicPhase c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.hPhasePow b) (by positivity), norm_eq_one_of_pow_eq_one (theta_phase_pow_eq_one2 c) (by positivity)⟩

private theorem norm_null_eq_norm_thetaChar (hM : M ≠ 0) (s : CharacteristicPermutation g M) (h : CellAssignment Ω) (b : LayeredIndex (Fin g) M) :
    ‖s.null Ω b‖ = ‖thetaChar Ω (point2 (s.map b))‖ := by
  rw [CharacteristicPermutation.null, theta_constant_eq_phase_mul_char h.1, norm_mul, norm_mul, (norm_phase_eq_one hM s b b).1,
    (norm_phase_eq_one hM s b _).2, one_mul, one_mul]

private theorem norm_tripleForm_eq_jetDeterminant_pow (hM : M ≠ 0) (s : CharacteristicPermutation g M) (h : CellAssignment Ω) (f : Frame g M) :
    ‖s.tripleForm Ω f‖ = ‖quadraticThetaJetDeterminant Ω fun i => point2 (s.map (f i))‖ ^ 4 := by
  rw [CharacteristicPermutation.tripleForm, frame_det_eq_phase_prod_mul_jet_det h, norm_pow, norm_mul, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun i _ => (norm_phase_eq_one hM s (f i) (f i)).1,
    Finset.prod_eq_one fun i _ => (norm_phase_eq_one hM s (f i) _).2, one_mul, one_mul]
  rfl

private theorem exists_scalar_thetaNull_tripleForm_relation {s t : CharacteristicPermutation g M} {W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.AffineCompatible Ω W)
    (ht : t.AffineCompatible Ω Z) (n : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z ∧
      n • s.tripleForm W = c ^ (4 * thetaFrameExponent g) • n • t.tripleForm Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := hs
  obtain ⟨d, hd, k₁, k₂⟩ := ht
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · rw [smul_comm, mul_pow, mul_smul, ← k₂, h₂, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc)]

private theorem bounded_fourier_scaled_theta_jet (b : LayeredIndex (Fin g) M) (t : Option (SymmetricIndex g)) :
    HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} (M ^ 2 + 2 + 2 * g) fun ξ =>
      M ^ 2 * quadraticThetaJet (periodMatrixOfCoords M ξ) (point2 b) t := by
  have key := hasBoundedFourierExpansion_weightedThetaSum (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => characteristicShift (point2 b) l q.1.1 * characteristicShift (point2 b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact key.congr fun ξ _ => by simp only [quadratic_jet_eq_tsum, mul_assoc, tsum_mul_left]
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (summable_monomial_mul_term h.2 (point2 b) []).of_norm
    | some q => simpa using (summable_monomial_mul_term h.2 (point2 b) [q.1.1, q.1.2]).of_norm

private theorem isOfFinOrder_thetaCharacteristicPhase (hM : M ≠ 0) (b : LayeredIndex (Fin g) M) : IsOfFinOrder (thetaCharacteristicPhase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, theta_phase_pow_eq_one2 b⟩

private theorem isOfFinOrder_phase2 (hM : M ≠ 0) (s : CharacteristicPermutation g M) (b : LayeredIndex (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.hPhasePow b⟩

private theorem card_option_symmetricIndex (g : ℕ) : Fintype.card (Option (SymmetricIndex g)) = triangularNumberSucc g := by
  rw [Fintype.card_option, card_symmetricIndex, triangularNumberSucc]

private theorem card_sym2_fin_le (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem hasBoundedFourierExpansion_null_explicit (hM : M ≠ 0) (s : CharacteristicPermutation g M) (b : LayeredIndex (Fin g) M) :
    HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} (fourierCoefficientBound g M) fun ξ => s.null (periodMatrixOfCoords M ξ) b := by
  refine ((((bounded_theta_coordinate_expansion g M (s.map b) none).root_of_unity_mul (isOfFinOrder_thetaCharacteristicPhase hM (s.map b))).root_of_unity_mul
    (isOfFinOrder_phase2 hM s b)).congr fun ξ hξ => ?_).mono (le_trans ?_
      (show (triangularNumberSucc g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold fourierCoefficientBound; omega))
  · rw [CharacteristicPermutation.null, theta_constant_eq_phase_mul_char hξ.1, jets_none_eq_theta hξ.1, Option.elim_none, one_mul]
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem bounded_fourier_scaled_frame_form (hM : M ≠ 0) (s : CharacteristicPermutation g M) (f : Frame g M) :
    HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} (fourierCoefficientBound g M) fun ξ =>
      (M ^ (8 * triangularNumberSucc g) : ℕ) * s.tripleForm (periodMatrixOfCoords M ξ) f := by
  have hDetEq := HasBoundedFourierExpansion.det (F := fun ξ => of fun i j => M ^ 2 * quadraticThetaJet (periodMatrixOfCoords M ξ) (point2 (s.map (f i))) j)
    fun i j => bounded_fourier_scaled_theta_jet (s.map (f i)) j
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => isOfFinOrder_phase2 hM s _
  have h2 : IsOfFinOrder (∏ i, thetaCharacteristicPhase (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => isOfFinOrder_thetaCharacteristicPhase hM _
  refine ((((hDetEq.root_of_unity_mul h2).root_of_unity_mul h1).pow 4).congr fun ξ hξ => ?_).mono (le_trans ?_
    (show 4 * ((triangularNumberSucc g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (triangularNumberSucc g).factorial) ≤ _ by
      unfold fourierCoefficientBound; omega))
  · have e : (of fun i j => (M : ℂ) ^ 2 * quadraticThetaJet (periodMatrixOfCoords M ξ) (point2 (s.map (f i))) j) =
        (M : ℂ) ^ 2 • of fun i j => quadraticThetaJet (periodMatrixOfCoords M ξ) (point2 (s.map (f i))) j := rfl
    rw [e, det_smul, CharacteristicPermutation.tripleForm, frame_det_eq_phase_prod_mul_jet_det hξ, quadraticThetaJetDeterminant, card_option_symmetricIndex]
    simp only [Function.comp]
    push_cast
    ring
  · rw [card_option_symmetricIndex]
    nlinarith [card_sym2_fin_le g, Nat.mul_le_mul_left (triangularNumberSucc g) (card_sym2_fin_le g), Nat.zero_le (M ^ 2)]

private theorem theta_null_and_frame_norm_bounds (hM : M ≠ 0) (s : CharacteristicPermutation g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : ImaginaryPartLowerBound (1 / (4 * (g + 1).factorial : ℕ)) (periodMatrixOfCoords M ξ)) :
    (∀ b, ‖s.null (periodMatrixOfCoords M ξ) b‖ ≤ fourierCoefficientBound g M) ∧
      ∀ f, ‖(((M ^ (8 * triangularNumberSucc g) : ℕ) : ℂ) • s.tripleForm (periodMatrixOfCoords M ξ)) f‖ ≤ fourierCoefficientBound g M := by
  have hFactNe2 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.isSiegel_of_lowerBound (by positivity)
  generalize periodMatrixOfCoords M ξ = Ω at h k ⊢
  have hCoeffBound : ∀ a t, ‖quadraticThetaJet Ω a t‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := fun a t =>
    (norm_quadratic_jet_le hFactNe2 h a t).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])
  have le : M ^ (8 * triangularNumberSucc g) * ((triangularNumberSucc g).factorial *
      (12 ^ (4 * (g + 1).factorial * g)) ^ triangularNumberSucc g) ^ 4 ≤ fourierCoefficientBound g M := by
    unfold fourierCoefficientBound
    omega
  have hWittNe : triangularNumberSucc g ≠ 0 := Nat.succ_ne_zero _
  generalize 12 ^ (4 * (g + 1).factorial * g) = C at hCoeffBound le
  generalize fourierCoefficientBound g M = A at le ⊢
  refine ⟨fun b => ?_, fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
  · rw [norm_null_eq_norm_thetaChar hM _ k, ← quadratic_jet_none_eq_theta_char k.1]
    exact (hCoeffBound _ _).trans (Nat.cast_le.2 (le_trans ((((Nat.le_self_pow hWittNe C).trans
      (Nat.le_mul_of_pos_left _ (triangularNumberSucc g).factorial_pos)).trans (Nat.le_self_pow four_ne_zero _)).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hM.bot_lt _))) le))
  · rw [Pi.smul_apply, norm_smul, norm_tripleForm_eq_jetDeterminant_pow hM _ k, Complex.norm_natCast]
    have d : ‖quadraticThetaJetDeterminant Ω fun i => point2 (s.map (f i))‖ ≤ ((triangularNumberSucc g).factorial * C ^ triangularNumberSucc g : ℕ) :=
      (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => hCoeffBound _ _).trans_eq (by
        rw [card_option_symmetricIndex, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow])
    rw [Nat.cast_mul, Nat.cast_pow _ 4]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d 4) (Nat.cast_nonneg _)

theorem exists_bounded_theta_frame_system (hL : thetaFrameLevelThreshold g ≤ M) (h₂ : Even M) : ∃ (S : Type) (_ : Fintype S)
    (X : BihomogeneousSystem (Sym2 (Fin g)) (LayeredIndex (Fin g) M) Unit (Frame g M) S (4 * thetaFrameExponent g) 0),
      X.Sized2 (fourierCoefficientBound g M) ∧ (∀ χ, IsCharacteristicCover2 χ → X.HasBaseDecay χ (Real.pi / (32 * (g + 1).factorial))) ∧
      X.HasExponentialLowerBound (16 * Real.pi * triangularNumberSucc g * g ^ 2 / M ^ 2) ∧ ∃ (s : S) (n : ℂ), ∀ Ω, CellAssignment Ω → ∃ ξ ∈ X.domain,
        X.base s ξ = thetaConstant M Ω ∧ X.fibre s ξ = 1 ∧ X.form s ξ = fun f => n * thetaFrameDeterminant M Ω f ^ 4 := by
  have low := fun Ω => exists_frame_with_norm_lower_bound hL (Ω := Ω)
  replace hL : reductionConstant g ≤ M := le_trans (Nat.le_add_right _ _) hL
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  obtain ⟨fin, card⟩ := finite_criteria_card_le (g := g) hM CharacteristicPermutation.IsBiTotal
  let := Fintype.ofFinite {s : CharacteristicPermutation g M // s.IsBiTotal}
  have hFactNe2 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, IsSiegelReduced3 Ω → ImaginaryPartLowerBound (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (theta_reduction_domain_explicit g).hReduced17
  have two : (g + 1) ^ 2 ≤ fourierCoefficientBound g M :=
    le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      (show (triangularNumberSucc g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold fourierCoefficientBound; omega)
  have one : (1 : ℝ) ≤ fourierCoefficientBound g M := Nat.one_le_cast.2 (le_trans (Nat.one_le_pow _ _ g.succ_pos) two)
  have unit : ∀ B, HasBoundedFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)} B fun ξ => fourierMonomial (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 := fun B =>
    ((HasBoundedFourierExpansion.const IsOfFinOrder.one).congr fun ξ _ => by simp [fourierMonomial]).mono B.zero_le
  let X : BihomogeneousSystem (Sym2 (Fin g)) (LayeredIndex (Fin g) M) Unit (Frame g M) {s : CharacteristicPermutation g M // s.IsBiTotal}
      (4 * thetaFrameExponent g) 0 :=
    { domain := {ξ | CellAssignment (periodMatrixOfCoords M ξ)}
      reduced := {ξ | IsSiegelReduced3 (periodMatrixOfCoords M ξ)}
      base := fun s ξ => s.1.null (periodMatrixOfCoords M ξ)
      fibre := fun _ _ => 1
      form := fun s ξ => ((M ^ (8 * triangularNumberSucc g) : ℕ) : ℂ) • s.1.tripleForm (periodMatrixOfCoords M ξ)
      denominator := 0
      size := fun ξ => imaginaryTrace2 (periodMatrixOfCoords M ξ)
      isOpen := isOpen_siegel_coords2
      isPreconnected := isPreconnected_siegel_coords
      hSiegel4 := fun ξ hξ => IsSiegelReduced3.siegelProof hξ
      hPeriodShift := fun ξ hξ t ht => siegel_add_const hξ ht
      leftFourier := fun s b => ⟨_, hasBoundedFourierExpansion_null_explicit hM s.1 b⟩
      rightFourier := fun _ _ => ⟨0, unit 0⟩
      hasBoundedFourierExpansion_frame := fun s f => ⟨_, (bounded_fourier_scaled_frame_form hM s.1 f).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨compositeMap, rfl⟩ := exists_period_coords_of_is_symm hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := exists_scalar_thetaNull_tripleForm_relation h₃ k₃ (M ^ (8 * triangularNumberSucc g) : ℕ)
        exact ⟨compositeMap, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := exists_reduced_reachable h₁
        obtain ⟨t, k₃, k₄⟩ := exists_affine_compatible_system hM h₂ h₁ k₂
        obtain ⟨compositeMap, rfl⟩ := exists_period_coords_of_is_symm hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := exists_scalar_thetaNull_tripleForm_relation h₃ k₄ (M ^ (8 * triangularNumberSucc g) : ℕ)
        exact ⟨⟨t, k₃⟩, compositeMap, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), fourierCoefficientBound g M,
        {ξ | ImaginaryPartLowerBound (1 / (4 * (g + 1).factorial : ℕ)) (periodMatrixOfCoords M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => ImaginaryPartLowerBound.isSiegel_of_lowerBound (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift hFactNe2 hB ht,
        fun s ξ hξ => ⟨(theta_null_and_frame_norm_bounds hM s.1 hξ).1, fun _ => norm_one.trans_le one,
          (theta_null_and_frame_norm_bounds hM s.1 hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := IsSiegelReduced3.exists_char_theta_norm_ge_half hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨⟨a, hb.trans_eq (norm_null_eq_norm_thetaChar hM _ (IsSiegelReduced3.siegelProof hξ) a).symm⟩, (), by norm_num⟩
      compact := fun t => ⟨_, is_compact_period_preimage hM (isCompact_reduced_bounded_trace g t), fun ξ hξ => hξ.1.siegelProof,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      phaseBound := fun s ξ hξ u _ v hd _ => by
        refine eq_zero_of_period_matrix_eq_zero hM (IsSiegelReduced3.eq_zero_of_product_deriv_proportional hξ hL (period_matrix_is_symm v) (c := u) fun b => ?_)
        obtain ⟨a, rfl⟩ := s.1.surjective b
        have p := norm_phase_eq_one hM s.1 a (s.1.map a)
        have p0 : s.1.phase a * thetaCharacteristicPhase (s.1.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (s.1.phase a * thetaCharacteristicPhase (s.1.map a))⁻¹
        simp only [CharacteristicPermutation.null, theta_constant_eq_phase_mul_char (period_matrix_is_symm _), ← mul_assoc (s.1.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [period_matrix_add_smul] using k }
  have c₂ : Fintype.card (LayeredIndex (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * triangularNumberSucc g) :=
    Nat.pow_le_pow_right hM.bot_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have sized : X.Sized2 (fourierCoefficientBound g M) :=
    { card := ⟨(card_sym2_fin_le g).trans two, by unfold fourierCoefficientBound; omega, Nat.one_le_cast.1 one, by
        rw [Fintype.card_fun, card_option_symmetricIndex, show Fintype.card (ThetaCharacteristic g M) = _ from c₂, ← pow_mul, fourierCoefficientBound]
        omega, by rw [← Nat.card_eq_fintype_card, fourierCoefficientBound]; omega⟩
      degree := by simp [X]
      base := fun s a => hasBoundedFourierExpansion_null_explicit hM s.1 a
      fibre := fun _ _ => unit _
      form := fun s f => (bounded_fourier_scaled_frame_form hM s.1 f).congr fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift hFactNe2 (le_trans (by unfold fourierCoefficientBound; omega) hB) ht
        exact ⟨ImaginaryPartLowerBound.isSiegel_of_lowerBound (by positivity) k, fun s => ⟨(theta_null_and_frame_norm_bounds hM s.1 k).1,
          fun _ => norm_one.trans_le one, (theta_null_and_frame_norm_bounds hM s.1 k).2⟩⟩ }
  obtain ⟨s, s₁, s₂⟩ := CharacteristicPermutation.exists_identity_change (g := g) (M := M)
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨(1 / 2 * (1 / M ^ 2) ^ triangularNumberSucc g) ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, (M ^ (8 * triangularNumberSucc g) : ℕ), fun Ω hOmega => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.rowSupportSize χ hχ (scaledShiftPoint 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_null_eq_norm_thetaChar hM _ (IsSiegelReduced3.siegelProof hξ) _).trans_le (IsSiegelReduced3.theta_norm_le_of_quarter_class hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ * Real.exp (-(_ * imaginaryTrace2 (periodMatrixOfCoords M ξ))) ≤ ‖((M ^ (8 * triangularNumberSucc g) : ℕ) : ℂ) • t.1.tripleForm (periodMatrixOfCoords M ξ) f‖
    rw [norm_smul, norm_tripleForm_eq_jetDeterminant_pow hM _ (IsSiegelReduced3.siegelProof hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (pow_pos hM.bot_lt _)))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow _ (Real.exp _), ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := exists_period_coords_of_is_symm hM hOmega.1
    exact ⟨ξ, hOmega, (s₂ _).1, rfl, congrArg (((M ^ (8 * triangularNumberSucc g) : ℕ) : ℂ) • ·) (s₂ _).2⟩

end PeriodLatticeRealization
