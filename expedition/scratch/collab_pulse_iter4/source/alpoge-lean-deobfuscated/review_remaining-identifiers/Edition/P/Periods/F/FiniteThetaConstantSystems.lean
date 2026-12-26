/- Reading edition
Combines a cardinality bound for theta transformations with norm estimates and
proportionality to construct a finite system representing theta constants.
-/

import P.Periods.E.EffectiveThetaConstantLocusCriteria
import P.Periods.W.WeightedThetaFrameSystems

namespace PeriodLatticeRealization

open Transcendence.K ArithmeticCore.AbelianHeights2 MvPolynomial HeightConstants

variable {g M : ℕ}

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

private theorem norm_phase_mul_char_eq_one (hM : M ≠ 0) (s : CharacteristicPermutation g M) (b : LayeredIndex (Fin g) M) :
    ‖s.phase b * thetaCharacteristicPhase (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.hPhasePow b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (theta_phase_pow_eq_one2 _) (by positivity), one_mul]

private theorem norm_null_eq_norm_thetaChar (hM : M ≠ 0) (s : CharacteristicPermutation g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω)
    (b : LayeredIndex (Fin g) M) : ‖s.null Ω b‖ = ‖thetaChar Ω (point2 (s.map b))‖ := by
  rw [CharacteristicPermutation.null, theta_constant_eq_phase_mul_char h.1, ← mul_assoc, norm_mul, norm_phase_mul_char_eq_one hM, one_mul]

private theorem half_le_norm_null_of_reduced (hM : M ≠ 0) (hL : reductionConstant g ≤ M) (s : CharacteristicPermutation g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : IsSiegelReduced3 Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.exists_char_theta_norm_ge_half hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (norm_null_eq_norm_thetaChar hM _ h.siegelProof a).symm).trans (norm_le_pi_norm _ a)

private theorem exists_null_smul_eq {s t : CharacteristicPermutation g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.AffineCompatible Ω W)
    (ht : t.AffineCompatible Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem exists_theta_constant_system (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (ThetaCharacteristic g M) S (thetaLocusComplexityBound g M)) (o : S), X.domain = {ξ | CellAssignment (periodMatrixOfCoords M ξ)} ∧
      X.domain.Nonempty ∧ X.cone2 = thetaNullLocus g M ∧ X.IsProjectiveImmersion id ∧ (∀ χ, IsCharacteristicCover2 χ → X.ProperOnDominantCoords χ) ∧
      (∀ ξ, X.value o ξ = thetaConstant M (periodMatrixOfCoords M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : ThetaCharacteristic g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := finite_criteria_card_le (g := g) hM CharacteristicPermutation.IsBiTotal
  let := Fintype.ofFinite {s : CharacteristicPermutation g M // s.IsBiTotal}
  have hFactNe : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (ThetaCharacteristic g M) {s : CharacteristicPermutation g M // s.IsBiTotal} (thetaLocusComplexityBound g M) :=
    { domain := {ξ | CellAssignment (periodMatrixOfCoords M ξ)}
      reduced := {ξ | IsSiegelReduced3 (periodMatrixOfCoords M ξ)}
      value := fun s ξ => s.1.null (periodMatrixOfCoords M ξ)
      pos := by unfold thetaLocusComplexityBound; positivity
      hCard19 := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      cardBound3 := by
        rw [← Nat.card_eq_fintype_card, thetaLocusComplexityBound]
        omega
      isOpen := isOpen_siegel_coords2
      isPreconnected := isPreconnected_siegel_coords
      hSiegel4 := fun ξ hξ => IsSiegelReduced3.siegelProof hξ
      hPeriodShift := fun ξ hξ t ht => siegel_add_const hξ ht
      exists_bound_comp_null_form := fun s b => by
        refine ((((bounded_theta_coordinate_expansion g M (s.1.map b) none).root_of_unity_mul (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, theta_phase_pow_eq_one2 (s.1.map b)⟩)).root_of_unity_mul (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.hPhasePow b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by nlinarith))
        rw [CharacteristicPermutation.null, theta_constant_eq_phase_mul_char hξ.1, jets_none_eq_theta hξ.1, Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨compositeMap, rfl⟩ := exists_period_coords_of_is_symm hM k₁.1
        exact ⟨compositeMap, k₁, exists_null_smul_eq h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := exists_reduced_reachable h₁
        obtain ⟨t, k₃, k₄⟩ := exists_affine_compatible_system hM h₂ h₁ k₂
        obtain ⟨compositeMap, rfl⟩ := exists_period_coords_of_is_symm hM k₁.symm
        exact ⟨⟨t, k₃⟩, compositeMap, k₁, exists_null_smul_eq h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((theta_reduction_domain_explicit g).hReduced17 _ hξ).shift (by simpa using hFactNe) (B := thetaLocusComplexityBound g M)
          (by rw [thetaLocusComplexityBound]; omega) ht
        have k := ImaginaryPartLowerBound.isSiegel_of_lowerBound (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [norm_null_eq_norm_thetaChar hM _ k, ← quadratic_jet_none_eq_theta_char k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ thetaLocusComplexityBound g M :=
          Nat.cast_le.2 (by rw [thetaLocusComplexityBound]; omega)
        push_cast at e
        refine (norm_quadratic_jet_le hFactNe im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (half_le_norm_null_of_reduced hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := CharacteristicPermutation.exists_identity_change (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : CellAssignment (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := exists_period_coords_of_is_symm hM h.1
    exact ⟨ξ, show CellAssignment (periodMatrixOfCoords M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := exists_period_coords_of_is_symm hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine eq_zero_of_period_matrix_eq_zero hM (IsSiegelReduced3.eq_zero_of_product_deriv_proportional hξ hL (period_matrix_is_symm v) (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * thetaCharacteristicPhase (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_phase_mul_char_eq_one hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * thetaCharacteristicPhase (s.1.map a))⁻¹
    simp only [X, id, CharacteristicPermutation.null, theta_constant_eq_phase_mul_char (period_matrix_is_symm _), ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [period_matrix_add_smul] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, is_compact_period_preimage hM (isCompact_reduced_bounded_trace g (C / (δ * (1 / 2)) / ρ)), fun ξ hξ => hξ.1.siegelProof,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (half_le_norm_null_of_reduced hM hL s.1 hξ.1)), fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.rowSupportSize χ hχ (scaledShiftPoint 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (half_le_norm_null_of_reduced hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((norm_null_eq_norm_thetaChar hM _ (IsSiegelReduced3.siegelProof hξ) _).trans_le (IsSiegelReduced3.theta_norm_le_of_quarter_class hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * imaginaryTrace2 (periodMatrixOfCoords M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e => ?_) _).symm⟩
    simpa [e] using norm_phase_mul_char_eq_one hM s.1 j

end PeriodLatticeRealization
