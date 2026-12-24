/- Reading edition
Constructs weighted systems of theta constants and fourth powers of frame forms with decay
and scale bounds at sufficiently large even levels.
-/

import P.AdditionalResults.W.WeightedFourierSystemsAndMonomials
import P.Periods.T.ThetaChangesAlongPeriodTransformations
import P.Periods.T.ThetaJetDeterminantLowerBound
import P.Periods.T.ThetaFourierExpansionBounds
import P.Periods.S.SymmetricPeriodDomainGeometry
import P.Periods.E.ExplicitThetaReductionParameters

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 HeightConstants

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem finite_theta_changes (hM : M ≠ 0) : Finite (CharacteristicPermutation g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (LayeredIndex (Fin g) M → LayeredIndex (Fin g) M) ×
    (LayeredIndex (Fin g) M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)))
    (fun s => (s.map, fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.hPhasePow b)⟩)) fun s t e => ?_
  exact CharacteristicPermutation.ext (congrArg Prod.fst e) (funext fun b => congrArg Subtype.val (congrFun (congrArg Prod.snd e) b))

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

theorem exists_weighted_theta_frame_system (g : ℕ) {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ M, N ≤ M → Even M →
    ∃ (S : Type) (_ : Fintype S) (X : WeightedSystem2 (Sym2 (Fin g)) (LayeredIndex (Fin g) M) (Frame g M) S (4 * thetaFrameExponent g)),
      (∀ χ, IsCharacteristicCover2 χ → X.HasBaseDecay χ (Real.pi / (32 * (g + 1).factorial))) ∧ X.HasExponentialLowerBound (fun f _ z => z f) r ∧
      ∃ (s : S) (n : ℕ), n ≠ 0 ∧ ∀ Ω, CellAssignment Ω → ∃ ξ ∈ X.domain, X.null s ξ = thetaConstant M Ω ∧
        X.form s ξ = fun f => n * thetaFrameDeterminant M Ω f ^ 4 := by
  obtain ⟨N, hN⟩ := theta_jet_det_lower_bound g (r := r / 4) (by positivity)
  refine ⟨N + reductionConstant g + 1, fun M hNM h₂ => ?_⟩
  have hM : M ≠ 0 := by omega
  have hL : reductionConstant g ≤ M := by omega
  have := finite_theta_changes (g := g) hM
  obtain ⟨c, hc, low⟩ := hN M (by omega)
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card (Option (SymmetricIndex g))) := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ pow_ne_zero _ hM
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have hRNe : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, IsSiegelReduced3 Ω → ImaginaryPartLowerBound (2 / R) Ω := hR ▸ (theta_reduction_domain_explicit g).hReduced17
  let X : WeightedSystem2 (Sym2 (Fin g)) (LayeredIndex (Fin g) M) (Frame g M) {s : CharacteristicPermutation g M // s.IsBiTotal}
      (4 * thetaFrameExponent g) :=
    { domain := {ξ | CellAssignment (periodMatrixOfCoords M ξ)}
      reduced := {ξ | IsSiegelReduced3 (periodMatrixOfCoords M ξ)}
      null := fun s ξ => s.1.null (periodMatrixOfCoords M ξ)
      form := fun s ξ => (n : ℂ) • s.1.tripleForm (periodMatrixOfCoords M ξ)
      size := fun ξ => imaginaryTrace2 (periodMatrixOfCoords M ξ)
      isOpen := isOpen_siegel_coords2
      isPreconnected := isPreconnected_siegel_coords
      hSiegel4 := fun ξ hξ => IsSiegelReduced3.siegelProof hξ
      hPeriodShift := fun ξ hξ t ht => siegel_add_const hξ ht
      hasBoundedFourierExpansion_null := fun s b => s.1.hasBoundedFourierExpansion_null hM b
      hasBoundedFourierExpansion_frame := fun s f => by
        simpa only [hn, Nat.cast_pow, Pi.smul_apply, smul_eq_mul] using s.1.hasBoundedFourierExpansion_frame hM f
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨compositeMap, rfl⟩ := exists_period_coords_of_is_symm hM k₁.1
        exact ⟨compositeMap, k₁, exists_scalar_thetaNull_tripleForm_relation h₃ k₃ n⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := exists_reduced_reachable h₁
        obtain ⟨t, k₃, k₄⟩ := exists_affine_compatible_system hM h₂ h₁ k₂
        obtain ⟨compositeMap, rfl⟩ := exists_period_coords_of_is_symm hM k₁.symm
        exact ⟨⟨t, k₃⟩, compositeMap, k₁, exists_scalar_thetaNull_tripleForm_relation h₃ k₄ n⟩
      upper := by
        refine ⟨M ^ 2 * (2 * g + 2) * R, max (12 ^ (R * g)) (n * ((Fintype.card (Option (SymmetricIndex g))).factorial •
          (12 ^ (R * g)) ^ Fintype.card (Option (SymmetricIndex g))) ^ 4), {ξ | ImaginaryPartLowerBound (1 / R) (periodMatrixOfCoords M ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => ImaginaryPartLowerBound.isSiegel_of_lowerBound (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift hRNe hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have k : CellAssignment (periodMatrixOfCoords M ξ) := ImaginaryPartLowerBound.isSiegel_of_lowerBound (by positivity) hξ
        refine ⟨fun b => le_max_of_le_left ?_, fun f => le_max_of_le_right ?_⟩
        · rw [norm_null_eq_norm_thetaChar hM _ k, ← quadratic_jet_none_eq_theta_char k.1]
          exact norm_quadratic_jet_le hRNe hξ _ _
        · rw [Pi.smul_apply, norm_smul, norm_tripleForm_eq_jetDeterminant_pow hM _ k, Complex.norm_natCast]
          gcongr
          exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => norm_quadratic_jet_le hRNe hξ _ _
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := IsSiegelReduced3.exists_char_theta_norm_ge_half hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨a, hb.trans_eq (norm_null_eq_norm_thetaChar hM _ (IsSiegelReduced3.siegelProof hξ) a).symm⟩
      compact := fun t => ⟨_, is_compact_period_preimage hM (isCompact_reduced_bounded_trace g t), fun ξ hξ => hξ.1.siegelProof,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      phaseBound := fun s ξ hξ u v hd => by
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
  obtain ⟨s, s₁, s₂⟩ := CharacteristicPermutation.exists_identity_change (g := g) (M := M)
  refine ⟨_, Fintype.ofFinite _, X, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, n, n0, fun Ω hOmega => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.rowSupportSize χ hχ (scaledShiftPoint 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_null_eq_norm_thetaChar hM _ (IsSiegelReduced3.siegelProof hξ) _).trans_le (IsSiegelReduced3.theta_norm_le_of_quarter_class hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ ≤ ‖(n : ℂ) • t.1.tripleForm (periodMatrixOfCoords M ξ) f‖
    rw [norm_smul, norm_tripleForm_eq_jetDeterminant_pow hM _ (IsSiegelReduced3.siegelProof hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 n0.bot_lt))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := exists_period_coords_of_is_symm hM hOmega.1
    exact ⟨ξ, hOmega, (s₂ _).1, congrArg ((n : ℂ) • ·) (s₂ _).2⟩

end PeriodLatticeRealization
