/- Reading edition
Records that symmetrization intertwines the symplectic action and that every matrix has an
entry bound. It also shows the hodge quadratic form is nonnegative and that (1+ν)ⁿ = 1+nν
for square-zero ν.
-/

import P.Siegel.S.SymplecticEntryBounds
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
variable {g : ℕ}

theorem sym_action_eq (hSum8 : AnalyticUniformization.hLambdaBounds) (γ : SubFamily g) (v : Point3 g) (hWitness : v ∈ heightSubmodule g) : sym (act5 γ v) = act2 γ.1 (sym v) := by
  obtain ⟨hd, -, e, -⟩ := (hSum8 g).2.2.2 γ v hWitness
  rw [← Matrix.fromBlocks_toBlocks (repMatrix ℂ γ), Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul] at e
  have e1 := (Matrix.fromRows_inj e).1
  rw [Matrix.mul_one] at e1
  have e2 : act2 γ.1 (sym v) = ((repMatrix ℂ γ).toBlocks₁₁ * sym v + (repMatrix ℂ γ).toBlocks₁₂) * (den γ.1 (sym v))⁻¹ := rfl
  rw [e2, e1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd.isUnit, Matrix.mul_one]

theorem exists_entry_bound (A : MatrixFamily g ℝ) : ∃ B, Control B A :=
  ⟨∑ p : SymplecticIndex g × SymplecticIndex g, ‖A p.1 p.2‖, fun i j =>
    Finset.single_le_sum (f := fun p : SymplecticIndex g × SymplecticIndex g => ‖A p.1 p.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, j))⟩

theorem quadratic_form_nonneg (τ : CoordinateFamily g) (hτ : τ ∈ siegelProof g) (x : SymplecticIndex g → ℝ) : 0 ≤ quadraticForm3 τ x := by
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  rw [hx, hodge_form_eq_sum_squares τ hτ.1]
  exact add_nonneg (hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg _) (hτ.2.posSemidef.dotProduct_mulVec_nonneg _)

theorem one_add_nilpotent_pow {R : Type} [Ring R] (ν : R) (h : ν * ν = 0) (n : ℕ) : (1 + ν) ^ n = 1 + n • ν := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, h, smul_zero, succ_nsmul]; abel

theorem periodStatement : periodicCurveChain := by
  intro hSum8 hCubic hCoordEqOne haLower wittVariables hRemaining g m β T han hm hm0 hT hper
  obtain ⟨C, hCPos, hC⟩ := hCoordEqOne g
  have hyI : ∀ y : ℝ, 0 < y → (y : ℂ) * I ∈ upperHalf := fun y hy => by simpa [upperHalf] using hy
  have hTranslate : ∀ u ∈ upperHalf, ∀ n : ℕ, u + n * m ∈ upperHalf := fun u hu n => by simpa [upperHalf] using hu
  have iter : ∀ u ∈ upperHalf, ∀ n : ℕ, β (u + n * m) = act5 (T ^ n) (β u) := by
    intro u hu n
    induction n with
    | zero => rw [pow_zero, (hSum8 g).2.2.1 _ (hm hu)]; simp
    | succ n ih =>
      rw [pow_succ', ((hSum8 g).2.2.2 _ _ (hm hu)).2.2.2, ← ih, ← hper _ (hTranslate u hu n)]
      congr 1
      push_cast
      ring
  have eqv : ∀ y : ℝ, 0 < y → ∀ n : ℕ,
      Eqv ((n * m / y) ^ 2 + 4) (sym (β (y * I))) (sym (act5 (T ^ n) (β (y * I)))) := by
    intro y hy n
    have h := haLower g β han hm _ (hyI y hy) _ (hTranslate _ (hyI y hy) n)
    rw [iter _ (hyI y hy)] at h
    have e : ‖(y : ℂ) * I + n * m - (starRingEnd ℂ) (y * I)‖ ^ 2 / (((y : ℂ) * I + n * m).im * ((y : ℂ) * I).im) =
        (n * m / y) ^ 2 + 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      field_simp
      ring
    rwa [e] at h
  have hNormGrowth : ∀ y : ℝ, 0 < y → ∀ (n : ℕ) x,
      quadraticForm3 (sym (β (y * I))) (repMatrix ℝ (T ^ n) *ᵥ x) ≤ ((n * m / y) ^ 2 + 4) * quadraticForm3 (sym (β (y * I))) x := by
    intro y hy n x
    rw [← hodge_form_invariant_action hCubic (T ^ n) _ (hm (hyI y hy)) x]
    exact (eqv y hy n _).2
  have hν : (T.1 - 1) * (T.1 - 1) = 0 := by
    have h1 : sym (β ((1 : ℝ) * I)) ∈ siegelProof g := hm (hyI 1 one_pos)
    obtain ⟨B, hB⟩ := exists_entry_bound (hcLe2 (sym (β ((1 : ℝ) * I))))
    refine wittVariables _ T.1 (C * B * (m + 2)) hT fun n i j => ?_
    have := ((hC _ h1).2.2.2 _ h1).1 B ((m + 2) * (n + 1)) (repMatrix ℝ (T ^ n)) (by positivity) hB hB (fun x =>
      (hNormGrowth 1 one_pos n x).trans (mul_le_mul_of_nonneg_right (by
        have a1 : (0 : ℝ) ≤ n := by positivity
        have a2 : (0 : ℝ) ≤ m := by positivity
        have a3 : (n * m + 2 : ℝ) ≤ (m + 2) * (n + 1) := by nlinarith
        have hMulLeftLe := pow_le_pow_left₀ (by positivity) a3 2
        rw [div_one]
        nlinarith [mul_nonneg a1 a2]) (quadratic_form_nonneg _ h1 x))) i j
    rw [mul_assoc (C * B), ← SubmonoidClass.coe_pow, ← Int.norm_cast_real]
    exact this
  have hTEqOne : T = 1 → ∃ b, HasTaggedMatrixLimit β b ∧ Eqv (4 * m) (sym (β I)) (sym b) := fun h =>
    hRemaining g m β han hm hm0 fun u hu => by rw [hper u hu, h, (hSum8 g).2.2.1 _ (hm hu)]
  have hrec : SourceCodeIndex β → T = 1 := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (C * B * 4) 0)
    have hnPos : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    obtain ⟨y, ⟨γ, hγ⟩, hy⟩ := (hB.and_eventually (eventually_ge_atTop ((n : ℝ) * m))).exists
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy
    have hWitness := hm (hyI y hy0)
    have hv' : sym (act5 γ (β (y * I))) ∈ siegelProof g := ((hSum8 g).2.2.2 γ _ hWitness).2.1
    have hSqZero : (repMatrix ℝ T - 1) * (repMatrix ℝ T - 1) = 0 := by
      have := congrArg (Int.castRingHom ℝ).mapMatrix hν
      rw [map_mul, map_sub, map_one, map_zero] at this
      exact this
    have hp : repMatrix ℝ (T ^ n) = 1 + n • (repMatrix ℝ T - 1) := by
      rw [← one_add_nilpotent_pow _ hSqZero, add_sub_cancel]
      exact map_pow (Int.castRingHom ℝ).mapMatrix T.1 n
    have h1 : ∀ x, quadraticForm3 (sym (β (y * I))) ((repMatrix ℝ T - 1) *ᵥ x) ≤ (4 / n) ^ 2 * quadraticForm3 (sym (β (y * I))) x := by
      intro x
      have a1 := hNormGrowth y hy0 n x
      have a2 := quadratic_form_nonneg _ hWitness x
      have a3 : ((n * m / y) ^ 2 + 4 : ℝ) ≤ 5 := by
        have := pow_le_one₀ (n := 2) (by positivity) ((div_le_one hy0).2 hy)
        linarith
      have hMulLeftLe := quadratic_form_nonneg _ hWitness ((2 : ℝ) • x + (n : ℝ) • ((repMatrix ℝ T - 1) *ᵥ x))
      rw [hp, ← Nat.cast_smul_eq_nsmul ℝ, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at a1
      generalize (repMatrix ℝ T - 1) *ᵥ x = z at a1 hMulLeftLe ⊢
      have hChain := a1.trans (mul_le_mul_of_nonneg_right a3 a2)
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      simp only [quadraticForm3, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul] at a2 hMulLeftLe hChain ⊢
      nlinarith
    have hi : repMatrix ℝ γ * repMatrix ℝ γ⁻¹ = 1 := by rw [← repMatrix_mul2, mul_inv_cancel, repMatrix_one]
    have e : repMatrix ℝ (γ * T * γ⁻¹) - 1 = repMatrix ℝ γ * ((repMatrix ℝ T - 1) * repMatrix ℝ γ⁻¹) := by
      rw [repMatrix_mul2, repMatrix_mul2, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hi, Matrix.mul_assoc]
    have h2 := ((hC _ hv').2.2.2 _ hv').1 B (4 / n) (repMatrix ℝ (γ * T * γ⁻¹) - 1) (by positivity) hγ hγ fun x => by
      rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hodge_form_invariant_action hCubic γ _ hWitness]
      refine (h1 _).trans (le_of_eq ?_)
      rw [← hodge_form_invariant_action hCubic γ _ hWitness, Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
    have h3 : C * B * (4 / n) < 1 := by
      rw [← mul_div_assoc, div_lt_one hnPos]
      exact lt_of_le_of_lt (le_max_left _ _) hn
    have h4 : γ * T * γ⁻¹ = 1 := by
      refine Subtype.ext (sub_eq_zero.1 (Matrix.ext fun i j => ?_))
      have a1 := lt_of_le_of_lt (h2 i j) h3
      have a2 : (repMatrix ℝ (γ * T * γ⁻¹) - 1) i j = ((((γ * T * γ⁻¹).1 - (1 : SubFamily g).1) i j : ℤ) : ℝ) := by
        rw [← repMatrix_one, Matrix.sub_apply, Matrix.sub_apply, Int.cast_sub]
        rfl
      rw [a2, Real.norm_eq_abs, ← Int.cast_abs] at a1
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast a1)
    simpa using h4
  refine ⟨hν, ?_, fun h => (hTEqOne h).imp fun _ h => h.1, hrec, ?_, fun b hb => ?_⟩
  · have h1 := SymplecticGroup.mem_iff'.1 T.2
    have h2 : T.1 * (1 - (T.1 - 1)) = 1 := by
      have : T.1 * (1 - (T.1 - 1)) = 1 - (T.1 - 1) * (T.1 - 1) := by noncomm_ring
      rw [this, hν, sub_zero]
    have h3 : T.1ᵀ * J (Fin g) ℤ = J (Fin g) ℤ * (1 - (T.1 - 1)) := by
      conv_rhs => rw [← h1, Matrix.mul_assoc, h2, Matrix.mul_one]
    unfold IsInfinitesimallySymplectic
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, h3]
    noncomm_ring
  · have := eqv 1 one_pos 1
    rw [pow_one, sym_action_eq hSum8 _ _ (hm (hyI 1 one_pos))] at this
    simpa using this
  · obtain ⟨B, hB⟩ := exists_entry_bound (imagPartMatrix b)
    have h1 : ∀ᶠ y : ℝ in atTop, ∀ i j, ‖imagPartMatrix (β (y * I)) i j‖ ≤ B + 1 := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      have := (((hCubic g).2.1 i j b hb.1).continuousAt.tendsto.comp hb.2).norm
      exact this.eventually_le_const (lt_of_le_of_lt (hB i j) (lt_add_one B))
    obtain ⟨b', hb', hE⟩ := hTEqOne (hrec ⟨B + 1, ((h1.and (eventually_gt_atTop 0)).mono fun y hy =>
      ⟨1, by rw [(hSum8 g).2.2.1 _ (hm (hyI y hy.2))]; exact hy.1⟩).frequently⟩)
    rwa [tendsto_nhds_unique hb.2 hb'.2]

end Siegel2.uniformHeightOrSubspace
