/- Reading edition
Compares powers of modular forms on a congruence subgroup with theta values, using
transformation scalars, determinant powers and boundedness above an imaginary floor, under
stated analytic hypotheses.
-/

import Mathlib
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.R.ReductionAndMetricComparisonStatements
set_option autoImplicit false

noncomputable section

namespace Siegel2.AnalyticInputs2

open Matrix Complex MvPolynomial

variable {g : ℕ}

private def powerExponent3 (g M : ℕ) : ℕ := 8 * M ^ 2 * (Fintype.card (LayeredIndex g M)).factorial

private theorem power_exponent_pos {M : ℕ} (hM : 0 < M) : 0 < powerExponent3 g M := by
  unfold powerExponent3; have := Nat.factorial_pos (Fintype.card (LayeredIndex g M)); positivity

private theorem power_exponent_even (g M : ℕ) : Even (powerExponent3 g M) :=
  ⟨4 * M ^ 2 * (Fintype.card (LayeredIndex g M)).factorial, by unfold powerExponent3; ring⟩

private theorem action_mul7 (hL2 : GramDeterminantBounds) (γ δ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    act2 (γ * δ).1 τ = act2 γ.1 (act2 δ.1 τ) := by
  obtain ⟨hact, hStab6, -, hQ⟩ := hL2 g
  have hmul : intToRat (γ * δ).1 = intToRat γ.1 * intToRat δ.1 := by
    ext i j; simp [intToRat, Matrix.mul_apply]
  rw [hact, hact, hact, hmul, ((hQ _ (hStab6 δ).1).2 τ hτ).2.2 _ (hStab6 γ).1]

private theorem action_mem (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 γ.1 τ ∈ siegelProof g := by
  obtain ⟨hact, hStab6, -, hQ⟩ := hL2 g
  rw [hact]; exact ((hQ _ (hStab6 γ).1).2 τ hτ).1

private theorem action_neg3 (hL2 : GramDeterminantBounds) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) : act2 (-γ.1) τ = act2 γ.1 τ := by
  obtain ⟨hact, hStab6, h1, hQ⟩ := hL2 g
  have hneg : intToRat (-γ.1) = -1 * intToRat γ.1 := by ext i j; simp [intToRat]
  have hm1 : (-1 : MatrixFamily g ℚ) ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.neg_mem (one_mem _)
  rw [hact, hact, hneg, ((hQ _ (hStab6 γ).1).2 τ hτ).2.2 _ hm1, (h1 _).2]

private theorem den_neg (γ : MatrixFamily g ℤ) (τ : CoordinateFamily g) : den (-γ) τ = -den γ τ := by
  ext i j; simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Matrix.add_apply]; ring

private theorem scalar_pow_eq_det_pow {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hB : Base g M c 𝒯) (γ : SubFamily g) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (hNonzero : thetaConstantAtLevel M τ ≠ 0) {s : ℂ}
    (hs : thetaConstantAtLevel M (act2 γ.1 τ) = s • thetaConstantAtLevel M τ) :
    s ^ (2 * powerExponent3 g M) = (den γ.1 τ).det ^ powerExponent3 g M := by
  obtain ⟨π, ζ, hζ, -, h⟩ := hB.mono γ
  obtain ⟨t, ht, hπ⟩ := h τ hτ
  have hrel : ∀ i, s * thetaConstantAtLevel M τ (π i) = t * ζ i * thetaConstantAtLevel M τ i := fun i => by
    rw [← hπ i, hs, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, thetaConstantAtLevel M τ i ≠ 0 := by
    by_contra! h0; exact hNonzero (funext h0)
  have hIteratedPermEq : ∀ m : ℕ, s ^ m * thetaConstantAtLevel M τ ((π ^ m) i) =
      t ^ m * (∏ j ∈ Finset.range m, ζ ((π ^ j) i)) * thetaConstantAtLevel M τ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' π, Equiv.Perm.mul_apply, Finset.prod_range_succ]
      linear_combination s ^ m * hrel ((π ^ m) i) + t * ζ ((π ^ m) i) * ih
  have hper : (π ^ (Fintype.card (LayeredIndex g M)).factorial) i = i := by
    rw [← Fintype.card_perm, pow_card_eq_one, Equiv.Perm.one_apply]
  have hZetaProdPowEqOne : (∏ j ∈ Finset.range (Fintype.card (LayeredIndex g M)).factorial, ζ ((π ^ j) i)) ^ (8 * M ^ 2) = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun j _ => hζ _
  have hsn := hIteratedPermEq (Fintype.card (LayeredIndex g M)).factorial
  rw [hper] at hsn
  have hsn' := mul_right_cancel₀ hi hsn
  rw [show powerExponent3 g M = 8 * M ^ 2 * (Fintype.card (LayeredIndex g M)).factorial from rfl]
  generalize (Fintype.card (LayeredIndex g M)).factorial = n at hsn' hZetaProdPowEqOne ⊢
  generalize (∏ j ∈ Finset.range n, ζ ((π ^ j) i)) = Z at hsn' hZetaProdPowEqOne
  calc s ^ (2 * (8 * M ^ 2 * n)) = (s ^ n) ^ (16 * M ^ 2) := by ring
    _ = (t ^ (16 * M ^ 2)) ^ n * (Z ^ (8 * M ^ 2)) ^ 2 := by rw [hsn']; ring
    _ = _ := by rw [ht, hZetaProdPowEqOne]; ring

private theorem modular_form_transform_sign (hL2 : GramDeterminantBounds) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (hB : Base g M c 𝒯)
    {Γ : Subgroup (SubFamily g)} {k : ℕ} {f : CoordinateFamily g → ℂ} (hΓ : Over Γ M) (hf : IsForm2 Γ k f)
    {γ : SubFamily g} (hγ : γ ∈ diagonal_equalizer_stable g M) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    f (act2 γ.1 τ) = (den γ.1 τ).det ^ k * f τ ∨ f (act2 γ.1 τ) = -((den γ.1 τ).det ^ k * f τ) := by
  have hM : ((M : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (Dvd.intro_left 2 rfl)
  rcases hB.hLiftCongr γ hγ with h | h
  · exact .inl (hf.inv γ (hΓ γ fun i j => hM.trans (h i j)) τ hτ)
  · let γ' : SubFamily g := ⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩
    have hγ' : γ' ∈ Γ := hΓ γ' fun i j => by
      have hij : (γ'.1 - 1) i j = -((γ.1 - -1) i j) := by simp [γ']; ring
      rw [hij, dvd_neg]; exact hM.trans (h i j)
    have hinv := hf.inv γ' hγ' τ hτ
    simp only [γ', action_neg3 hL2 γ hτ, den_neg, det_neg, mul_pow, ← pow_mul] at hinv
    rcases neg_one_pow_eq_or ℂ (Fintype.card (Fin g) * k) with h1 | h1 <;> rw [h1] at hinv
    · exact .inl (by rw [hinv]; ring)
    · exact .inr (by rw [hinv]; ring)

private theorem imag_sub_sq_pos_semidef {c : ℝ} (hc : 0 < c) {τ : CoordinateFamily g} (hτ : IsReduced3 c τ) :
    (τ.map im - (c ^ 2) • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun m => ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    simp [Matrix.one_apply, hτ.1.1.apply i j, eq_comm]
  · have h4 := hτ.2.2.2.1 m
    have hle : c ^ 2 * (m ⬝ᵥ m) ≤ c * ∑ i, (τ i i).im * m i ^ 2 := by
      rw [dotProduct, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hτ.2.1 i)) (sq_nonneg (m i))) hc.le]
    simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
    linarith

private theorem norm_le_mul_norm_pow (hL2 : GramDeterminantBounds) (hTangentLift2 : ReductionTheoryFacts) (hA2 : SecondAuxIndex) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hl : GradingRep g M 𝒯) {Γ : Subgroup (SubFamily g)} {k : ℕ} {f : CoordinateFamily g → ℂ} (hΓ : Over Γ M) (hf : IsForm2 Γ k f) :
    ∃ C : ℝ, ∀ τ ∈ siegelProof g, ‖f τ‖ ≤ C * ‖thetaConstantAtLevel M τ‖ ^ (2 * k) := by
  obtain ⟨-, -, hfin, -, -, -, hnorm, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, hc', hcc, -, hEtaAux, -, hB⟩ := hl
  obtain ⟨_C, δ, hδ, hDecayBound⟩ := hB.decay
  have hc : 0 < c := hc'.trans_le hcc
  have : Fintype (SubFamily g ⧸ diagonal_equalizer_stable g M) := Fintype.ofFinite _
  choose C hC using fun q : SubFamily g ⧸ diagonal_equalizer_stable g M => hf.bdd (q.out)⁻¹ (c ^ 2) (by positivity)
  refine ⟨(∑ q, |C q|) / δ ^ (2 * k), fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := hEtaAux τ hτ
  have hh : ((QuotientGroup.mk γ : SubFamily g ⧸ diagonal_equalizer_stable g M).out)⁻¹ * γ ∈ diagonal_equalizer_stable g M :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  have hρ : act2 γ.1 τ ∈ siegelProof g := hγ.1
  have hX := action_mul7 hL2 ((QuotientGroup.mk γ : SubFamily g ⧸ diagonal_equalizer_stable g M).out)⁻¹ γ hτ
  have h1 : ‖f (act2 (((QuotientGroup.mk γ : SubFamily g ⧸ diagonal_equalizer_stable g M).out)⁻¹ * γ).1 τ)‖ =
      ‖(den (((QuotientGroup.mk γ : SubFamily g ⧸ diagonal_equalizer_stable g M).out)⁻¹ * γ).1 τ).det‖ ^ k * ‖f τ‖ := by
    rcases modular_form_transform_sign hL2 hB hΓ hf hh hτ with h | h <;> rw [h] <;> simp [norm_pow]
  have h2 := hC (QuotientGroup.mk γ) _ hρ (imag_sub_sq_pos_semidef hc hγ)
  have h3 := hnorm (((QuotientGroup.mk γ : SubFamily g ⧸ diagonal_equalizer_stable g M).out)⁻¹ * γ) τ hτ
  have h4 := hnorm ((QuotientGroup.mk γ : SubFamily g ⧸ diagonal_equalizer_stable g M).out)⁻¹ _ hρ
  rw [hX] at h1 h3
  obtain ⟨i, hi⟩ := (hDecayBound _ ((hTangentLift2 g).2.1 c c' _ hc' hcc hγ)).1
  have h5 : δ ≤ ‖thetaConstantAtLevel M (act2 γ.1 τ)‖ := hi.trans (norm_le_pi_norm _ i)
  have hD : 0 < ‖(den (((QuotientGroup.mk γ : SubFamily g ⧸ diagonal_equalizer_stable g M).out)⁻¹ * γ).1 τ).det‖ :=
    norm_pos_iff.2 ((((hL2 g).2.1 _).2 τ hτ).1)
  have hCLeSumAbs : C (QuotientGroup.mk γ) ≤ ∑ q, |C q| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun q _ => abs_nonneg (C q)) (Finset.mem_univ _))
  generalize ‖(den (((QuotientGroup.mk γ : SubFamily g ⧸ diagonal_equalizer_stable g M).out)⁻¹ * γ).1 τ).det‖ = D at h1 h3 hD
  have hDenDetNormNonneg := norm_nonneg (den ((QuotientGroup.mk γ : SubFamily g ⧸ diagonal_equalizer_stable g M).out)⁻¹.1 (act2 γ.1 τ)).det
  generalize ‖(den ((QuotientGroup.mk γ : SubFamily g ⧸ diagonal_equalizer_stable g M).out)⁻¹.1 (act2 γ.1 τ)).det‖ = E at h2 h4 hDenDetNormNonneg
  have hE : E * δ ^ 2 ≤ D * ‖thetaConstantAtLevel M τ‖ ^ 2 := by
    rw [← h3, h4]; gcongr
  have key : D ^ k * (‖f τ‖ * δ ^ (2 * k)) ≤ D ^ k * ((∑ q, |C q|) * ‖thetaConstantAtLevel M τ‖ ^ (2 * k)) := by
    calc D ^ k * (‖f τ‖ * δ ^ (2 * k)) = ‖f (act2 ((QuotientGroup.mk γ : SubFamily g ⧸ diagonal_equalizer_stable g M).out)⁻¹.1
          (act2 γ.1 τ))‖ * δ ^ (2 * k) := by rw [h1]; ring
      _ ≤ (∑ q, |C q|) * E ^ k * δ ^ (2 * k) := by
          gcongr; exact h2.trans (by gcongr)
      _ = (∑ q, |C q|) * (E * δ ^ 2) ^ k := by ring
      _ ≤ (∑ q, |C q|) * (D * ‖thetaConstantAtLevel M τ‖ ^ 2) ^ k := by
          gcongr
      _ = D ^ k * ((∑ q, |C q|) * ‖thetaConstantAtLevel M τ‖ ^ (2 * k)) := by ring
  have hCancelledBound := le_of_mul_le_mul_left key (pow_pos hD k)
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hδ _)]
  exact hCancelledBound

private theorem theta_bounded_above_floor (hThetaFloor : ThetaBoundAboveImaginaryFloor) (M : ℕ) {c : ℝ} (hc : 0 < c) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ τ ∈ siegelProof g, (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef → ‖thetaConstantAtLevel M τ‖ ≤ B := by
  choose C hC using fun i : LayeredIndex g M => hThetaFloor g (fun j => ((i j : ℕ) : ℚ) / M) c hc
  refine ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun τ hτ hpos =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)).2 fun i => ?_⟩
  exact (hC i τ hτ hpos).trans
    ((le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)))

private theorem power_is_bounded_theta_form (hL2 : GramDeterminantBounds) (hTangentLift2 : ReductionTheoryFacts) (hA2 : SecondAuxIndex) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hl : GradingRep g M 𝒯) {Γ : Subgroup (SubFamily g)} {k : ℕ} {f : CoordinateFamily g → ℂ} (hΓ : Over Γ M) (hf : IsForm2 Γ k f) :
    IsBoundedThetaForm M (2 * powerExponent3 g M * k) fun τ => f τ ^ powerExponent3 g M := by
  obtain ⟨C, hC⟩ := norm_le_mul_norm_pow hL2 hTangentLift2 hA2 hl hΓ hf
  obtain ⟨-, -, -, hInDomain2, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hf.holo.pow _, fun τ hτ τ' hτ' s hs => ?_, ⟨|C| ^ powerExponent3 g M, fun τ hτ => ?_⟩⟩
  · have hs0 : s ≠ 0 := by
      rintro rfl; exact hInDomain2 τ' hτ' (by rw [hs, zero_smul])
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, hs0, hs⟩
    have hTransform13 := scalar_pow_eq_det_pow hB γ hτ (hInDomain2 τ hτ) hs
    show f (act2 γ.1 τ) ^ powerExponent3 g M = s ^ (2 * powerExponent3 g M * k) * f τ ^ powerExponent3 g M
    rw [pow_mul s (2 * _) k, hTransform13]
    rcases modular_form_transform_sign hL2 hB hΓ hf hγ hτ with h | h <;> rw [h]
    · ring
    · rw [(power_exponent_even g M).neg_pow]; ring
  · calc ‖f τ ^ powerExponent3 g M‖ = ‖f τ‖ ^ powerExponent3 g M := norm_pow _ _
      _ ≤ (|C| * ‖thetaConstantAtLevel M τ‖ ^ (2 * k)) ^ powerExponent3 g M :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC τ hτ).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _
      _ = |C| ^ powerExponent3 g M * ‖thetaConstantAtLevel M τ‖ ^ (2 * powerExponent3 g M * k) := by ring

private theorem isForm_eval_pow (hL2 : GramDeterminantBounds) (hA2 : SecondAuxIndex) (hThetaFloor : ThetaBoundAboveImaginaryFloor) {M : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}
    (hl : GradingRep g M 𝒯) (k : ℕ) (P : MvPolynomial (LayeredIndex g M) ℂ) (hP : P.IsHomogeneous k) :
    IsForm2 (diagonal_equalizer_stable g M) (powerExponent3 g M * k) fun τ => eval (thetaConstantAtLevel M τ) P ^ (2 * powerExponent3 g M) := by
  obtain ⟨hstab, -, -, hInDomain2, -, -, hnorm, hNormAux⟩ := hA2 g M 𝒯 hl
  have hu := hNormAux k P hP
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  refine ⟨hu.holomorphic.pow _, fun γ hγ τ hτ => ?_, fun γ c hc => ?_⟩
  · obtain ⟨s, -, hs⟩ := (hstab γ).1 hγ τ hτ
    have hTransform13 := scalar_pow_eq_det_pow hB γ hτ (hInDomain2 τ hτ) hs
    have hinv := hu.inv τ hτ (act2 γ.1 τ) (action_mem hL2 γ hτ) s hs
    show eval (thetaConstantAtLevel M (act2 γ.1 τ)) P ^ (2 * powerExponent3 g M) =
      (den γ.1 τ).det ^ (powerExponent3 g M * k) * eval (thetaConstantAtLevel M τ) P ^ (2 * powerExponent3 g M)
    rw [hinv, mul_pow, ← pow_mul, mul_comm k, pow_mul, hTransform13]; ring
  · obtain ⟨C₀, hC₀⟩ := hu.bdd
    obtain ⟨B, hB0, hBBound⟩ := theta_bounded_above_floor hThetaFloor M hc
    refine ⟨|C₀| ^ (2 * powerExponent3 g M) * B ^ (2 * powerExponent3 g M * k), fun τ hτ hpos => ?_⟩
    have hX := action_mem hL2 γ hτ
    calc ‖eval (thetaConstantAtLevel M (act2 γ.1 τ)) P ^ (2 * powerExponent3 g M)‖
        = ‖eval (thetaConstantAtLevel M (act2 γ.1 τ)) P‖ ^ (2 * powerExponent3 g M) := norm_pow _ _
      _ ≤ (|C₀| * ‖thetaConstantAtLevel M (act2 γ.1 τ)‖ ^ k) ^ (2 * powerExponent3 g M) :=
          pow_le_pow_left₀ (norm_nonneg _) ((hC₀ _ hX).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity))) _
      _ = |C₀| ^ (2 * powerExponent3 g M) * (‖thetaConstantAtLevel M (act2 γ.1 τ)‖ ^ 2) ^ (powerExponent3 g M * k) := by ring
      _ = |C₀| ^ (2 * powerExponent3 g M) * (‖(den γ.1 τ).det‖ * ‖thetaConstantAtLevel M τ‖ ^ 2) ^ (powerExponent3 g M * k) := by
          rw [hnorm γ τ hτ]
      _ ≤ |C₀| ^ (2 * powerExponent3 g M) * (‖(den γ.1 τ).det‖ * B ^ 2) ^ (powerExponent3 g M * k) := by
          gcongr; exact hBBound τ hτ hpos
      _ = |C₀| ^ (2 * powerExponent3 g M) * B ^ (2 * powerExponent3 g M * k) * ‖(den γ.1 τ).det‖ ^ (powerExponent3 g M * k) := by
          ring

end Siegel2.AnalyticInputs2

open Siegel2.AnalyticInputs2 in
theorem Siegel2.AnalyticInputs2.modular_theta_power_comparison : Siegel2.GramDeterminantBounds → Siegel2.ReductionTheoryFacts → Siegel2.SecondAuxIndex → Siegel2.ThetaBoundAboveImaginaryFloor → Siegel2.ModularAndThetaFormPowerComparison := by
  intro hL2 hTangentLift2 hA2 hThetaFloor g M 𝒯 hl
  exact ⟨powerExponent3 g M, power_exponent_pos hl.1, fun Γ k f hΓ hf => power_is_bounded_theta_form hL2 hTangentLift2 hA2 hl hΓ hf,
    fun k P hP => isForm_eval_pow hL2 hA2 hThetaFloor hl k P hP⟩
