/- Reading edition
Establishes explicit tower bounds for integer linear systems, iterated functions,
symplectic normal forms of projectors, lattice reduction and symmetric trace bases, then
derives reduction statements from the extension package.
-/

import P.MixedShimura.E.EffectiveReductionStepStatements
import P.Siegel.E.ExplicitReducedHodgeMetricBounds
import P.Siegel.E.ExplicitTraceBoundIntegerMatrices
import P.MixedShimura.H.HeightBoundedRationalSymplecticMatrices
import P.MixedShimura.S.SymplecticReductionEntryBounds
import P.MixedShimura.B.BlockDiagonalProjectorRealization
import P.MixedShimura.S.SkewIntegralAdjugatesAndProjectors
import P.MixedShimura.G.GramDeterminantTraceIdentities
set_option autoImplicit false
noncomputable section
section
set_option linter.deprecated false
namespace MixedShimura2.ParabolicLieAlgebraBounds
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem integer_solution_bound_explicit : PointedDifferentialAlgebra.EffectiveIntegerLinearSolutions := by
  intro κ _ R₀ hR hκ
  classical
  obtain ⟨e, hePos2, he⟩ := ((ShiftedNatPowerBound.quadratic_schedule_bound κ).add (ShiftedNatPowerBound.quadratic_schedule_bound (Option κ))).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 0) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  refine ⟨e, hePos2, fun ι N A b h => ?_⟩
  have h0 : (quadratic_schedule_bound κ N : ℤ) + quadratic_schedule_bound (Option κ) N ≤ (N + 2) ^ e := by exact_mod_cast he N
  refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := exists_bounded_scaled_kernel_projection A N fun i => (h i).2
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h4 ℚ x hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨P k, fun j => (h2 k j).trans (by linarith), fun i => h3 i k, rfl⟩)
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := exists_bounded_scaled_kernel_projection (fun i (k : Option κ) => k.elim (-b i) (A i)) N (by
      rintro i (_ | k)
      exacts [(abs_neg _).trans_le (h i).1, (h i).2 k])
    obtain ⟨k, hk⟩ : ∃ k, P k none ≠ 0 := by
      by_contra hn
      have := congrFun (h4 ℝ (fun k => k.elim 1 x) fun i => by simp [intVecToComplex, dotProduct, hx]) none
      simp [intVecToComplex, fun k => not_not.1 (not_exists.1 hn k), h1] at this
    refine ⟨(P k none).natAbs, fun j => (P k none).sign * P k (some j), Int.natAbs_pos.2 hk, ?_, fun j => ?_, fun i => ?_⟩
    · have : (((P k none).natAbs : ℕ) : ℤ) ≤ (N + 2) ^ e := by
        rw [Int.natCast_natAbs]
        exact (h2 k none).trans (by linarith)
      exact_mod_cast this
    · rw [abs_mul, Int.abs_sign_of_ne_zero hk, one_mul]
      exact (h2 k _).trans (by linarith)
    · have := h3 i k
      simp only [dotProduct, Fintype.sum_option, Option.elim] at this
      simp only [mul_left_comm _ (P k none).sign, ← Finset.mul_sum]
      rw [← Int.sign_mul_self_eq_natAbs, eq_neg_of_add_eq_zero_right this]
      ring
end MixedShimura2.ParabolicLieAlgebraBounds
end
section
set_option linter.deprecated false
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2
open MixedShimura2.MixedArithmeticBounds (rowSchedule Ext)
open MixedShimura2.ParabolicLieAlgebraBounds (HasBoundedIntEntries intMatrixCast2 matrixFlatten quadratic_schedule_bound intVecToComplex DefiningMatrices HasBoundedIntegerCoefficients)
variable {g r : ℕ}
theorem iterate_tower_bound2 {c e : ℕ} {f : ℕ → ℕ} (h : ShiftedNatPowerBound e f) (k : c + 2 ≤ e) (n : ℕ) : ShiftedNatPowerBound (3 ^ n * e) fun N => (F c)^[n] (f N) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    have := Nat.le_mul_of_pos_left e (show 0 < 3 ^ n by positivity)
    exact ((ShiftedNatPowerBound.const (c + 2)).mul (ih.mul ih)).mono (by rw [pow_succ', mul_assoc]; omega)
theorem projector_symplectic_normal_form : BoundedSymplecticIdempotentNormalForm := fun g R₀ hR hg => by
  have c1 : Fintype.card (SymplecticIndex g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, ShiftedNatPowerBound ((3 ^ 9) ^ S.card * (g + g + 2)) f ∧ ∀ (X : ℕ) (ε : MatrixFamily g ℚ), Condition X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, Condition (f X) α ∧ Condition (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * coordinateInclusionMatrix ℚ (fun _ : Fin 1 => j) = t • coordinateInclusionMatrix ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, ShiftedNatPowerBound.id2.mono (by simp), fun X ε a b c => ⟨1, one_mem _, ε, height_of_entry_bound (ParabolicLieAlgebraBounds.boundedInt_one.mono a.scaled_adjoint_product_nonneg) a.scaled_adjoint_product_nonneg, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by
        rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
        exact iterate_tower_bound2 hf (Nat.le_mul_of_pos_left _ (by positivity)) 9, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, h6, h7⟩ := ih X ε a b c
      obtain ⟨β, β', k1_2, k2, hLower8, hPowEq19, ⟨t, hTSpec, hMulLe18⟩, hFlip⟩ : ∃ β β' : MatrixFamily g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ Condition ((F (g + g))^[7] (f X)) β ∧ Condition ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * coordinateInclusionMatrix ℚ (fun _ : Fin 1 => i) = t • coordinateInclusionMatrix ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * coordinateInclusionMatrix ℚ (fun _ : Fin 1 => j) = coordinateInclusionMatrix ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', k1_2, k2, hLower8, hPowEq19, hMulLe18, hFlip⟩ := exists_normalizing_symplectic_conj (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((height_of_entry_bound (ParabolicLieAlgebraBounds.boundedInt_one.mono h3.scaled_adjoint_product_nonneg) h3.scaled_adjoint_product_nonneg).sub2 (g + g) h3)
          refine ⟨β, β', k1_2, k2, hLower8, hPowEq19, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 k2, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at hMulLe18
            rw [hMulLe18, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact hFlip j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', k1_2, k2, hLower8, hPowEq19, hMulLe18, hFlip⟩ := exists_normalizing_symplectic_conj h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', k1_2, k2, hLower8, hPowEq19, ⟨1, .inr rfl, by rw [hMulLe18, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; hFlip j t (fun e => hi (e ▸ hj)) ht⟩
      have hIterBlock : ∀ A : MatrixFamily g ℚ, Condition (f X) A → Condition ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have hBetaPrimeJ : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose k1_2
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have hBetaInv : ∀ M : MatrixFamily g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, k2, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [k1_2, mul_assoc, k2, mul_one])) h1, β * η * β',
        (hLower8.mul c1 (hIterBlock _ h2)).up _, (hLower8.mul c1 (hIterBlock _ h3)).mul c1 (hPowEq19.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, hBetaInv]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, k1_2, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, hBetaPrimeJ]
        simp only [mul_assoc]
      · simp only [mul_assoc, hBetaInv, h6]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, hTSpec, hMulLe18⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, hFlip j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← hFlip j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 k2, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  rw [Finset.card_univ] at hf
  obtain ⟨c, hcBound, hc⟩ := ((ShiftedNatPowerBound.const (g + g + 2)).mul (hf.mul hf)).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 0) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  replace hc : ∀ N, F (g + g) (f N) ≤ (N + 2) ^ c := hc
  refine ⟨c, hcBound, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, h6, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((mul_incl_eq_submatrix _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [coordinateInclusionMatrix, Matrix.one_apply, h] using this
    · have := congrFun₂ ((mul_incl_eq_submatrix _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [coordinateInclusionMatrix, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (coordinateInclusionMatrix ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((height_of_entry_bound ((inclusionMatrix_entry_bound _).mono h2.scaled_adjoint_product_nonneg) h2.scaled_adjoint_product_nonneg).translateWitt.mul c1 h2).mono (hc X), ?_⟩
  · rw [inclT_mul_J, transpose_transpose, mul_assoc, inclT_mul_incl (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (diagonal_mul_incl (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, h6, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x
end MixedShimura2.PointedDifferentialAlgebra
end
section
set_option linter.deprecated false
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2
open MixedShimura2.MixedArithmeticBounds (rowSchedule Ext)
open MixedShimura2.ParabolicLieAlgebraBounds (HasBoundedIntEntries intMatrixCast2 matrixFlatten quadratic_schedule_bound intVecToComplex DefiningMatrices HasBoundedIntegerCoefficients)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem exists_reducing_lattice_element (fr : ThetaAndLieBounds.Frame) (gatherAt : UniformSiegelReductionBound) (g R₀ : ℕ) (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hg : g ≤ R₀) : ∃ f, ShiftedNatPowerBound (GrowthBounds.E 4 R₀) f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, Lower2 D α →
    ∃ γ : SubFamily g, Control (f D) (intToRat γ.1 * α) := by
  obtain ⟨c₀, exists_injective_family_of_distinct_fibers, c0, red⟩ := gatherAt g R₀ hR hg
  obtain ⟨c, b1, hc, exists_lower_bound_of_four_places⟩ := explicit_reduced_metric_bounds g c₀ c0 _ (hR.E 1) (GrowthBounds.le_E_of_le 1 hg) exists_injective_family_of_distinct_fibers
  rw [GrowthBounds.E_comp] at b1
  replace b1 := Nat.ceil_le.2 b1
  refine ⟨_, ((ShiftedNatPowerBound.const (Fintype.card (SymplecticIndex g))).mul (((ShiftedNatPowerBound.const (Fintype.card (SymplecticIndex g))).mul ((ShiftedNatPowerBound.const 1).mul
    (ShiftedNatPowerBound.id2.mul (ShiftedNatPowerBound.const ⌈c⁻¹⌉₊)))).mul (.const 1))).mono (GrowthBounds.le_E_succ_of_Le (k := 3) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : CoordinateFamily g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : CoordinateFamily g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : CoordinateFamily g) ∈ siegelProof g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := denom_int_mul_mul hD γ.1 1
  rw [rat_matrix_one, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize intToRat γ.1 * α = A at *
  obtain ⟨D_one_pos, W, hW⟩ := denom_int_mul_mul s2 (J _ ℤ) (J _ ℤ)
  rw [intToRat_J] at hW
  have tm : ∀ A B : MatrixFamily g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have hToREq : extendModuli (rationalSymplecticAction A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [extendModuli, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show hcLe2 (I • 1 : CoordinateFamily g) = J _ ℝ by simp [hcLe2, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact Special2.G.cast_one6), symplectic_inv_eq_neg_J_mul_transpose_mul_J s1,
      ← show toR (J _ ℚ) = J _ ℝ from Special2.G.cast_J g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, hFrameCondition, hFrameBound, -⟩, -⟩ := exists_lower_bound_of_four_places _ hγ
  have hDiagPos := fun x => ((fr.hOneLeL4 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [hToREq] at hFrameBound hDiagPos
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have indexEmbed := entry_bound_of_scaled (D := 1) one_pos (by simpa using J_has_bounded_int_entries (g := g))
  refine (indexEmbed.mul fun x y => ?_).mul indexEmbed
  have D1 : (0 : ℝ) < D := by exact_mod_cast D_one_pos
  have hDiagSq : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have b1 : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have hScaledDiagSumSq : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [hDiagSq, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (hDiagPos x)
    rw [hScaledDiagSumSq] at this ⊢
    exact_mod_cast this
  have b2 := fun x => (le_mul_of_one_le_right hc.le (b1 x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (hFrameBound x x)) (sq_nonneg _)))
  have first_index_card_le_two_pow_T : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (hFrameBound x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (hFrameCondition (.inr i))).2 (b2 (.inr i))
    · exact (le_mul_inv_iff₀ (hFrameCondition (.inr i))).1 (b2 (.inl i))
  have hSingleLe2 := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← hDiagSq] at hSingleLe2
  have hAbsMulLe2 : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left hSingleLe2 (sq_nonneg c)]) D1.le).2
  have hAbsLe8 : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 hAbsMulLe2).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast hAbsLe8
theorem reduction_of_ext2 (gatherAt : UniformSiegelReductionBound) : Ext → BoundedLowFixingReduction := by
  rintro ⟨fr, -, -, ⟨m1, rho_inv_mul_rho, -⟩, -⟩ g r R₀ hR hg hr
  obtain ⟨f, hf, H⟩ := exists_reducing_lattice_element fr gatherAt g R₀ hR hg
  have exists_injective_family_of_distinct_fibers := le_refl (GrowthBounds.E 4 R₀)
  obtain ⟨e, hePos2, he⟩ := (ShiftedNatPowerBound.id2.mul ((hf.add (.const 1)).add (((ShiftedNatPowerBound.const (Fintype.card (SymplecticIndex g))).mul
    ((ShiftedNatPowerBound.const (Fintype.card (SymplecticIndex g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (SymplecticIndex g) * (Fintype.card (SymplecticIndex g) * (1 * 1) * 1)))))).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 4) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  refine ⟨e, hePos2, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((rho_inv_mul_rho g r).1 ℚ).1 α).1 hα
  obtain ⟨D_one_pos, X, x1, hXCondition⟩ := denominator_iff_bounded_entries.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (denominator_iff_bounded_entries.2 ⟨D_one_pos, X, x1, ((boundedEntries_matrixBlock_iff x1).1 hXCondition).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : MixedShimura2.IsPowerProductForm g r ℤ, Control 1 (b'.map Int.cast + intToRat γ₀.1 * b) :=
    ⟨of fun i j => -round ((intToRat γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (rho_inv_mul_rho g r).2.2.2 γ₀ b' _ ((hc.add ((ParabolicLieAlgebraBounds.pairing_is_symm2 (m1 := m1) (v := b'.map Int.cast)
    (v' := intToRat γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, hyPos, y⟩ := denominator_iff_bounded_entries.1 (denom_int_mul_mul hD γ.1 1)
  rw [rat_matrix_one, mul_one] at y
  rw [h3, (((rho_inv_mul_rho g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨hYLower, y2, hYCondition, hYBound⟩ := (boundedEntries_matrixBlock_iff hyPos).1 y
  have indexEmbed := Control.mul (A := _ᵀ) (fun i j => h2 j i) (entry_bound_of_scaled (D := 1) one_pos (by simpa using J_has_bounded_int_entries (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine bounded_matrix_iff_exists_denominator.2 ⟨D, D_one_pos, d1, (boundedEntries_matrixBlock_iff d1).2 ⟨(scaled_bound_of_entry_bound hYLower h1).mono (le _ (by omega)), (scaled_bound_of_entry_bound y2 h2).mono (le _ (by omega)),
    (scaled_bound_of_entry_bound hYCondition fun i j => (abs_neg _).trans_le (indexEmbed.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (scaled_bound_of_entry_bound hYBound fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact abs_shift_sub_half_le (h4 i j) (indexEmbed.mul h2 i j)
theorem combined_statement_of_ext : Ext → ProductCompatibilityStatement → BoundedLowFixingReduction → CorrespondenceTransportUnderAction := by
  rintro ⟨fr, -, -, ⟨m1, rho_inv_mul_rho, hBound2, hMul, -, hKeyAux, -⟩, -⟩ hCore hConstExists2 g r R₀ hR hg hr
  obtain ⟨c, exists_injective_family_of_distinct_fibers, hConstExists2⟩ := hConstExists2 (g + g) (r + r) _ (hR.E 1) (GrowthBounds.le_E_succ_of_Le (k := 0) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))) (GrowthBounds.le_E_succ_of_Le (k := 0) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  rw [GrowthBounds.E_comp] at exists_injective_family_of_distinct_fibers
  have k := ShiftedNatPowerBound.const (Fintype.card (SymplecticIndex ((g + g) + (r + r))))
  have p := (ShiftedNatPowerBound.id2.add (.const 2)).pow c
  obtain ⟨e, hePos2, he⟩ := (k.mul ((k.mul (p.mul .id2)).mul (k.mul ((k.mul ((ShiftedNatPowerBound.const 1).mul p)).mul (.const 1))))).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 6) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  refine ⟨e, hePos2, fun α α' D 𝔲 Y T T' h h' ⟨D_one_pos, Z, hDataZ⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, hN1Prop, ⟨δ, hδ, hDeltaProp⟩, hRest⟩ => ?_⟩
  have hμ := blockSum_lowFixing h h'
  have hMuEstimate := ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing hμ
  have hToCMulInv : ∀ {A : MatrixFamily (g + r) ℚ}, IsLowFixingSymplectic A → MixedShimura2.toC A * (MixedShimura2.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ siegelBlockMatrices g r, ∀ T' ∈ siegelBlockMatrices g r, rationalSymplecticAction (left_auxiliary_condition_proof α α') (reindexedBlockDiagonal T T') = reindexedBlockDiagonal (rationalSymplecticAction α T) (rationalSymplecticAction α' T') :=
    fun T a T' a' => by
      obtain ⟨b1, b2, -⟩ := (hMul g r T a).2.2.2 α h
      obtain ⟨first_index_card_le_two_pow_T, hSingleLe2, -⟩ := (hMul g r T' a').2.2.2 α' h'
      have c1 := ((hCore g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((hCore g r g r).1 _ _).1.2 ⟨b1, first_index_card_le_two_pow_T⟩
      obtain ⟨hAbsMulLe2, hAbsLe8, -⟩ := (hMul _ _ _ c1).2.2.2 _ hμ
      refine eq_of_complex_structure_eq hMul hAbsMulLe2 c2 ?_
      rw [hAbsLe8, ((hCore g r g r).1 _ _).2.2 c1, ((hCore g r g r).1 _ _).2.2 c2, b2, hSingleLe2,
        show MixedShimura2.toC (left_auxiliary_condition_proof α α') = left_auxiliary_condition_proof (MixedShimura2.toC α) (MixedShimura2.toC α') from blockSum_map2 (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := left_auxiliary_condition_proof (MixedShimura2.toC α)⁻¹ (MixedShimura2.toC α')⁻¹) (by rw [block_sum_mul_block_sum, hToCMulInv h, hToCMulInv h', blockSum_one]), block_sum_mul_block_sum, block_sum_mul_block_sum]
  obtain ⟨hT, hT'⟩ := ((hCore g r g r).1 _ _).1.1 hN1Prop.1
  obtain ⟨hQLower, hQUpper⟩ := ParabolicLieAlgebraBounds.exists_conj_image hMuEstimate 𝔮
  have hBlockLower : Lower2 D (left_auxiliary_condition_proof α α') := ⟨D_one_pos, left_auxiliary_condition_proof Z Z', (blockSum_map2 (Int.castRingHom ℚ) _ _).trans (by
    erw [hDataZ, hZ']; rw [block_sum_eq_up_add_up, block_sum_eq_up_add_up, up_smul, up_smul, smul_add])⟩
  have hν := lowFixing_mul2 hμ ((rho_inv_mul_rho _ _).2.2.1 _ (Special2.G.fixes_low_inv hδ)).1
  obtain ⟨γ, hγ, hGammaBound⟩ := hConstExists2 _ D hν (by simpa only [rat_matrix_one, one_mul] using denom_int_mul_mul hBlockLower 1 δ⁻¹.1)
  obtain ⟨E, hEPos, -, ib⟩ := bounded_matrix_iff_exists_denominator.1 (hGammaBound.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨hQLower, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((hKeyAux _ _ _ hμ).2.2.2 _ _ hQUpper).2.2 _ hN1Prop.1).2.1 hN1Prop,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← ParabolicLieAlgebraBounds.conj_inv_conj3 hMuEstimate A] at hA ⊢
    show ParabolicLieAlgebraBounds.conjLinear (left_auxiliary_condition_proof α α') ((left_auxiliary_condition_proof α α')⁻¹ * A * left_auxiliary_condition_proof α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (hDeltaProp ((hQUpper _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show left_auxiliary_condition_proof α α' * A * (left_auxiliary_condition_proof α α')⁻¹ ∈ Submodule.span ℚ _
    have hECastNonzero : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hEPos.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero hECastNonzero hECastNonzero)).1 (Submodule.subset_span ⟨hQLower.smul_mem _ ((hQUpper A).1 a1), ?_⟩)
    obtain ⟨B', b1, b2⟩ := ((ib.mul (ParabolicLieAlgebraBounds.HasBoundedIntEntries.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((J_has_bounded_int_entries.mul ib.translateWitt).mul J_has_bounded_int_entries).neg2).mono (he (D + N))
    refine ⟨B', b1, b2.trans ?_⟩
    have hDeltaEstimate := ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing ((rho_inv_mul_rho _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← symplectic_inv_eq_neg_J_mul_transpose_mul_J (lowFixing_mul2 ((rho_inv_mul_rho _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ParabolicLieAlgebraBounds.rat_matrix_inv, ParabolicLieAlgebraBounds.rat_matrix_inv, inv_inv,
      ← ParabolicLieAlgebraBounds.rat_matrix_inv δ]
    show _ = _ * ((E * E : ℚ) • (left_auxiliary_condition_proof α α' * A * (left_auxiliary_condition_proof α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ hDeltaEstimate]
  · rw [← (((hKeyAux _ _ _ h).2.2.2 _ _ ((hKeyAux _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨b1, -, b2⟩ := (hMul g r T₁ h1).2.2.2 _ (hKeyAux _ _ _ h').1
    have first_index_card_le_two_pow_T := b2 _ h'
    rw [mul_nonsing_inv _ (ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing h'), ((fr.hL2 _).2.2.1 _).1] at first_index_card_le_two_pow_T
    rw [first_index_card_le_two_pow_T, ← (((hKeyAux _ _ _ h').2.2.2 _ _ ((hKeyAux _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, hRest T₀ h0 _ b1 ?_, rfl⟩
    have hSingleLe2 := (((hKeyAux _ _ _ (hKeyAux _ _ _ hμ).1).2.2.2 _ _ (ParabolicLieAlgebraBounds.lie_conjugacy_inv hMuEstimate hQUpper)).2.2 _ ad.1).2.1 ad
    rwa [first_index_card_le_two_pow_T, ← act _ h0.1 _ b1, ← ((hMul _ _ _ (((hCore g r g r).1 _ _).1.2 ⟨h0.1, b1⟩)).2.2.2 _ hμ).2.2 _ (hKeyAux _ _ _ hμ).1,
      nonsing_inv_mul _ hMuEstimate, ((fr.hL2 _).2.2.1 _).1] at hSingleLe2
end MixedShimura2.PointedDifferentialAlgebra
end
section
set_option linter.deprecated false
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Complex Siegel2
open MixedShimura2.MixedArithmeticBounds (rowSchedule Ext)
open MixedShimura2.ParabolicLieAlgebraBounds (HasBoundedIntEntries intMatrixCast2 matrixFlatten quadratic_schedule_bound intVecToComplex DefiningMatrices HasBoundedIntegerCoefficients)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem symplectic_lie_bounded_equations {𝔰 : Lie g} (h : ∀ A, A ∈ 𝔰 ↔ IsInfinitesimallySymplectic A) :
    DefiningMatrices 𝔰.toSubmodule (Fintype.card (SymplecticIndex g) * (1 * 1) + Fintype.card (SymplecticIndex g) * (1 * 1)) := by
  refine ⟨{l | ∃ x y : SymplecticIndex g, l = entryLinearMap ℚ ℚ x y ∘ₗ (LinearMap.mulRight ℚ (J (Fin g) ℚ) ∘ₗ
    (transposeLinearEquiv _ _ ℚ ℚ).toLinearMap + LinearMap.mulLeft ℚ (J (Fin g) ℚ))}, ?_, fun A => (h A).trans ⟨?_, fun k =>
      Matrix.ext fun x y => k _ ⟨x, y, rfl⟩⟩⟩
  · rintro _ ⟨x, y, rfl⟩
    exact ParabolicLieAlgebraBounds.boundedInt_iff_entries.2 fun i j => ParabolicLieAlgebraBounds.boundedInt_iff_entries.1 (((ParabolicLieAlgebraBounds.boundedInt_single i j).translateWitt.mul J_has_bounded_int_entries).add (J_has_bounded_int_entries.mul (ParabolicLieAlgebraBounds.boundedInt_single i j))) x y
  · rintro k _ ⟨x, y, rfl⟩
    exact congrFun (congrFun k x) y
theorem explicit_reduction_bound (fr : ThetaAndLieBounds.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) (R₀ : ℕ) (hR : GrowthBounds.ScaleAtLeast65536 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀)
    (exists_injective_family_of_distinct_fibers : c₀⁻¹ ≤ GrowthBounds.E 1 R₀) : ∃ f, ShiftedNatPowerBound (GrowthBounds.E 10 R₀) f ∧ ∀ τ : CoordinateFamily g, IsReduced3 c₀ τ →
    ∀ D P, IsCompatibleScaledProjector (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', b1, hc', exists_lower_bound_of_four_places⟩ := explicit_reduced_metric_bounds g c₀ c0 _ (hR.E 1) (GrowthBounds.le_E_of_le 1 hg) exists_injective_family_of_distinct_fibers
  rw [GrowthBounds.E_comp] at b1
  have hc := lt_min hc' one_pos
  obtain ⟨C, b2, hCBound⟩ := explicit_integer_entry_trace_bound (SymplecticIndex g × Fin r) _ (pow_pos hc 2) _ (hR.E 4) (GrowthBounds.le_E_succ_of_Le (k := 3) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))) (GrowthBounds.real_le_E_succ_of_abs_le (k := 3) hR
    ((GrowthBounds.AbsLe.mkLabeled (GrowthBounds.inv_min_le b1 (hR.E 3).inv_one_le) (by positivity)).inv_pow2 GrowthBounds.Le.discriminant_estimates_le_bound))
  rw [GrowthBounds.E_comp] at b2
  replace b2 := Nat.ceil_le.2 b2
  refine ⟨_, ((ShiftedNatPowerBound.const ⌈C⌉₊).mul ((ShiftedNatPowerBound.id2.mul (ShiftedNatPowerBound.id2.mul (.const (Fintype.card (SymplecticIndex g × Fin r))))).add (.const 1))).mono (GrowthBounds.le_E_succ_of_Le (k := 9) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.nestedBound4 _ (Fin r) _ _ _ hc ((fr.nestedBound4 _ (Fin r) _ _ _ hc' (exists_lower_bound_of_four_places τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (extendModuli τ) (1 : Matrix (Fin r) (Fin r) ℝ) = rowSchedule (Fin r) (extendModuli τ) from kronecker_one _] at w
  have u : IsUnit (rowSchedule (Fin r) (extendModuli τ)).det := isUnit_det_of_right_inverse (B := rowSchedule (Fin r) (extendModuli τ)⁻¹) (by
    rw [← repeated_block_diagonal_mul, mul_nonsing_inv _ (by rw [((fr.hOneLeL4 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), repeated_block_diagonal_one])
  have tm : ∀ A B : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ, intMatrixToReal2 (A * B) = intMatrixToReal2 A * intMatrixToReal2 B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg intMatrixToReal2 h.2.1
  have h3 := congrArg intMatrixToReal2 h.2.2.1
  have h4 : rowSchedule (Fin r) (hcLe2 τ) * ThetaMatrixArithmetic.realMatrix (ThetaMatrixArithmetic.queryKey P) = ThetaMatrixArithmetic.realMatrix (ThetaMatrixArithmetic.queryKey P) * rowSchedule (Fin r) (hcLe2 τ) := h.2.2.2
  rw [show ThetaMatrixArithmetic.realMatrix (ThetaMatrixArithmetic.queryKey P) = intMatrixToReal2 P by ext; simp [ThetaMatrixArithmetic.realMatrix, ThetaMatrixArithmetic.queryKey, intMatrixToReal2]] at h4
  rw [tm, show intMatrixToReal2 ((D : ℤ) • P) = (D : ℝ) • intMatrixToReal2 P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show intMatrixToReal2 (rowSchedule (Fin r) (J (Fin g) ℤ)) = rowSchedule (Fin r) (J (Fin g) ℝ) from (map_repeated_block_diagonal _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show intMatrixToReal2 Pᵀ = (intMatrixToReal2 P)ᵀ from rfl] at h3
  have h5 : (intMatrixToReal2 P)ᵀ * rowSchedule (Fin r) (extendModuli τ) = rowSchedule (Fin r) (extendModuli τ) * intMatrixToReal2 P := by
    rw [extendModuli, rowSchedule_neg, repeated_block_diagonal_mul, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have D_one_pos : (0 : ℝ) < D := by exact_mod_cast h.1
  have h6 := trace_le_card_of_idempotent2 (e := (D : ℝ)⁻¹ • intMatrixToReal2 P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ D_one_pos.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ D_one_pos] at h6
  have := hCBound _ _ (D * (D * Fintype.card (SymplecticIndex g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left h6 D_one_pos.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))
theorem reduction_bound_of_ext (gatherAt : UniformSiegelReductionBound) : Ext → ProjectorAdmissibleLieConstruction := by
  rintro ⟨fr, -⟩ g r R₀ hR hg hr
  obtain ⟨c₀, exists_injective_family_of_distinct_fibers, c0, red⟩ := gatherAt g R₀ hR hg
  obtain ⟨f, hf, H⟩ := explicit_reduction_bound fr g r c0 R₀ hR hg hr exists_injective_family_of_distinct_fibers
  have b1 := le_refl (GrowthBounds.E 10 R₀)
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, hFrameAux, -⟩ := fr.existsSubspace g
  obtain ⟨f', hf', H'⟩ : ∃ f', ShiftedNatPowerBound (GrowthBounds.E 10 R₀) f' ∧ ∀ U N, DefiningMatrices U N → SpannedByBounded (U ⊓ 𝔰.toSubmodule) (f' N) :=
    ⟨_, ((ShiftedNatPowerBound.quadratic_schedule_bound (SymplecticIndex g × SymplecticIndex g)).comp (ShiftedNatPowerBound.id2.add (.const (Fintype.card (SymplecticIndex g) * (1 * 1) + Fintype.card (SymplecticIndex g) * (1 * 1))))).mono
      (GrowthBounds.le_E_succ_of_Le (k := 9) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))), fun _ _ hU => ParabolicLieAlgebraBounds.boundedBasis_of_definingEquations (hU.inf2 (symplectic_lie_bounded_equations s1))⟩
  have k := ShiftedNatPowerBound.const (Fintype.card (SymplecticIndex g))
  obtain ⟨e, hePos2, he⟩ := ((hf'.comp ((k.mul ((ShiftedNatPowerBound.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((ShiftedNatPowerBound.quadratic_schedule_bound (SymplecticIndex g × Fin r)).comp (hf.add (ShiftedNatPowerBound.id2.mul (.const 1))))).outputMatrix (GrowthBounds.le_E_succ_of_Le (k := 10) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  refine ⟨e, hePos2, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := centralizer_projections_of_action fr.hL2 hτ h γ
  have hCastMul : ∀ A B : Matrix (SymplecticIndex g × Fin r) (SymplecticIndex g × Fin r) ℤ, ThetaMatrixArithmetic.queryKey (A * B) = ThetaMatrixArithmetic.queryKey A * ThetaMatrixArithmetic.queryKey B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have hCastBlockMatrix : ∀ A : MatrixFamily g ℤ, ThetaMatrixArithmetic.queryKey (rowSchedule (Fin r) A) = rowSchedule (Fin r) (intToRat A) := fun A => map_repeated_block_diagonal A (Int.castRingHom ℚ)
  have hRowMulInv : rowSchedule (Fin r) (intToRat γ⁻¹.1) * rowSchedule (Fin r) (intToRat γ.1) = 1 := by
    rw [← repeated_block_diagonal_mul, ← ParabolicLieAlgebraBounds.rat_matrix_inv, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), repeated_block_diagonal_one]
  have hConjIff : ∀ w, IsTrivialOn D (rowSchedule (Fin r) γ.1 * P * rowSchedule (Fin r) γ⁻¹.1) (intToRat γ.1 * w) ↔ IsTrivialOn D P w := fun w => by
    rw [IsTrivialOn, IsTrivialOn, ← rowSchedule_mulVec_flatten, mulVec_mulVec, hCastMul, hCastMul, hCastBlockMatrix, hCastBlockMatrix, mul_assoc, hRowMulInv, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (rowSchedule (Fin r) (intToRat γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (rowSchedule (Fin r) (intToRat γ⁻¹.1)), hRowMulInv, one_mulVec] using this
  generalize rowSchedule (Fin r) γ.1 * P * rowSchedule (Fin r) γ⁻¹.1 = P' at h' hConjIff
  have ib : HasBoundedIntEntries (f D) (ThetaMatrixArithmetic.queryKey P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, hOneLeZ2, dvd_of_hat_eq_zero⟩ := hFrameAux (Set.range fun p : Fin r × Fin r => (ThetaMatrixArithmetic.queryKey P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at hOneLeZ2 dvd_of_hat_eq_zero
  let ψ : MixedShimura2.IsPowerProductForm g r ℚ →ₗ[ℚ] (SymplecticIndex g × Fin r → ℚ) := toLin' (ThetaMatrixArithmetic.queryKey P' - (D : ℚ) • 1) ∘ₗ (matrixFlatten ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ IsTrivialOn D P' w := fun w => by
    show (ThetaMatrixArithmetic.queryKey P' - (D : ℚ) • 1) *ᵥ flattenMatrix w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, IsTrivialOn]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    ParabolicLieAlgebraBounds.generator_bound_mono (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : SymplecticIndex g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((ThetaMatrixArithmetic.queryKey P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((ThetaMatrixArithmetic.queryKey P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (hOneLeZ2 A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    ParabolicLieAlgebraBounds.generator_bound_mono (ParabolicLieAlgebraBounds.boundedBasis_of_definingEquations ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (hConjIff w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(dvd_of_hat_eq_zero _).2 ((rowSchedule_commute_iff _ (ThetaMatrixArithmetic.realMatrix (ThetaMatrixArithmetic.queryKey P'))).1 h'.2.2.2), (s2 _).2 ((fr.hOneLeL4 g).1 _ hγ.1).2.1⟩
  · rw [IsTrivialOn, ← rowSchedule_mulVec_flatten, mulVec_mulVec, ← (rowSchedule_commute_iff _ _).2 ((hOneLeZ2 a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact ParabolicLieAlgebraBounds.boundedInt_iff_entries.2 fun i j => ParabolicLieAlgebraBounds.boundedInt_iff_entries.1 (((ParabolicLieAlgebraBounds.boundedInt_single i j).mul (ib.sub' (·, p.1) (·, p.2))).sub2
      ((ib.sub' (·, p.1) (·, p.2)).mul (ParabolicLieAlgebraBounds.boundedInt_single i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine ParabolicLieAlgebraBounds.boundedInt_iff_entries.2 fun i j => (ParabolicLieAlgebraBounds.boundedInt_iff_entries.1 (ib.sub2 (ParabolicLieAlgebraBounds.boundedInt_one.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((ThetaMatrixArithmetic.queryKey P' - (D : ℚ) • 1) *ᵥ flattenMatrix (single i j 1)) p
    rw [show flattenMatrix (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [flattenMatrix, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff
end MixedShimura2.PointedDifferentialAlgebra
end
section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Siegel2
open MixedShimura2.MixedArithmeticBounds (rowSchedule)
variable {ι k : Type} [Fintype ι] [Fintype k] [DecidableEq k]
theorem vector_space_bound_holds (l1 : coefficientNorm2) : InvariantSubspaceProjectorDescription := fun g r R₀ hR hg hr => by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (SymplecticIndex g × Fin r) = n := ⟨_, rfl⟩
  refine ⟨(n.factorial + (n + (n + 1 + 1)) * n) * 2, by rw [← hn]; exact (GrowthBounds.le_E_succ_of_Le (k := 0) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))), fun τ hτ B Y hB hY2 => ?_⟩
  obtain ⟨-, sp, pd, -⟩ := (l1 g).1 τ hτ
  obtain ⟨b, b1, b2, first_index_card_le_two_pow_T⟩ := exists_linearIndependent ℚ
    {A ∈ B | ∃ z : MixedShimura2.IsPowerProductForm g r ℤ, (∀ i j, |z i j| ≤ Y) ∧ z.map (Int.cast : ℤ → ℚ) = A}
  have := first_index_card_le_two_pow_T.setFinite.fintype
  have hCardLe : Fintype.card b ≤ n := first_index_card_le_two_pow_T.fintype_card_le_finrank.trans_eq (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, ← hn, Fintype.card_prod])
  choose z hOneLeZ2 dvd_of_hat_eq_zero using fun l : b => (b1 l.2).2
  obtain ⟨C, hC⟩ : ∃ C : Matrix (SymplecticIndex g × Fin r) b ℤ, ∀ p l, C p l = z l p.1 p.2 := ⟨of _, fun _ _ => rfl⟩
  have c1 : ∀ a : b → ℚ, C.map (Int.castRingHom ℚ) *ᵥ a = flattenMatrix (∑ l, a l • l.1) := fun a => funext fun p => by
    simp [mulVec, dotProduct, flattenMatrix, hC, ← dvd_of_hat_eq_zero, Matrix.sum_apply, mul_comm]
  have c2 : ∀ w ∈ B, ∃ a, C.map (Int.castRingHom ℚ) *ᵥ a = flattenMatrix w := fun w hw =>
    ((Submodule.mem_span_range_iff_exists_fun ℚ (v := fun l : b => l.1) (x := w)).1 (by
      rw [Subtype.range_coe, b2]; exact hB hw)).imp fun a h => (c1 a).trans (congrArg flattenMatrix h)
  have hSurj : ∀ y ∈ baseChangeSubmodule ℝ B, ∃ a, C.map (Int.castRingHom ℝ) *ᵥ a = flattenMatrix y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, hw, rfl⟩ := h
      obtain ⟨a, e⟩ := c2 w hw
      exact ⟨fun l => a l, funext fun p => by
        simpa [mulVec, dotProduct, flattenMatrix] using congrArg (Rat.cast : ℚ → ℝ) (congrFun e p)⟩
    | zero => exact ⟨0, mulVec_zero _⟩
    | add _ _ _ _ h h' => exact h.elim fun a e => h'.elim fun a' e' => ⟨a + a', by rw [mulVec_add, e, e']; rfl⟩
    | smul t _ _ h => exact h.elim fun a e => ⟨t • a, by rw [mulVec_smul, e]; rfl⟩
  choose A hA using fun l : b => hSurj _ (hY2 _ (b1 l.2).1)
  have e : (rowSchedule (Fin r) (J (Fin g) ℤ)).map (Int.castRingHom ℝ) = rowSchedule (Fin r) (J (Fin g) ℝ) :=
    (blockDiagonal_map _ _ (map_zero _)).trans (congrArg blockDiagonal (funext fun _ => by
      ext (i | i) (j | j) <;> simp [J, one_apply]))
  obtain ⟨d0, K, k1_2, k2, hLower8⟩ := exists_integral_projector_skew_form (E := rowSchedule (Fin r) (J (Fin g) ℤ)) (j := rowSchedule (Fin r) (hcLe2 τ)) (C := C) (A := (of A)ᵀ)
    (Int.castRingHom ℝ) (by rw [rowSchedule, blockDiagonal_transpose, ← blockDiagonal_neg, J_transpose]; rfl) (by
      rw [e, rowSchedule, rowSchedule, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_neg]
      exact congrArg _ (funext fun _ => eq_neg_of_add_eq_zero_left sp)) (fun x h => by
      rw [e, ← neg_eq_zero, ← dotProduct_neg, ← neg_mulVec, rowSchedule, rowSchedule, ← blockDiagonal_mul, ← blockDiagonal_neg,
        dotProduct, Fintype.sum_prod_type_right] at h
      replace h : ∑ j, (fun i => x (i, j)) ⬝ᵥ extendModuli τ *ᵥ (fun i => x (i, j)) = 0 := by
        simp only [dotProduct, ← blockDiag_mulVec_apply2]; exact h
      exact funext fun p => by_contra fun m => (pd.dotProduct_mulVec_pos (Function.ne_iff.2 ⟨p.1, m⟩)).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => pd.posSemidef.dotProduct_mulVec_nonneg _).1 h p.2
          (Finset.mem_univ _))) (fun a h => funext fun l => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 first_index_card_le_two_pow_T
      (Int.castRingHom ℚ ∘ a) (Matrix.ext fun i j => (congrFun (c1 _) (i, j)).symm.trans
        ((RingHom.map_mulVec _ C a _).symm.trans (by rw [h]; rfl))) l)) (Matrix.ext fun p l =>
      ((blockDiag_mulVec_apply2 (hcLe2 τ) (fun q => C q l) p.1 p.2).trans (by
        simp [mulVec, dotProduct, flattenMatrix, mul_apply, hC, ← dvd_of_hat_eq_zero, realMatrix, -Fintype.sum_sum_type])).trans (congrFun (hA l) p).symm)
  have dl := det_le (abv := AbsoluteValue.abs) (abs_matrix_mul_apply_le (abs_matrix_mul_apply_le (A := Cᵀ) (B := rowSchedule (Fin r) (J (Fin g) ℤ)) (y := 1)
    (fun l p => (congrArg abs (hC p l)).trans_le (hOneLeZ2 _ _ _)) (by
      rintro ⟨i | i, a⟩ ⟨j | j, a'⟩ <;> simp [rowSchedule, blockDiagonal_apply, J, one_apply, apply_ite abs] <;>
        split_ifs <;> simp)) fun p l => (congrArg abs (hC p l)).trans_le (hOneLeZ2 _ _ _))
  generalize (Cᵀ * rowSchedule (Fin r) (J (Fin g) ℤ) * C).det = d at d0 k1_2 dl
  rw [← Int.natAbs_sq, ← Nat.cast_pow] at k1_2
  have D_one_pos := pow_pos (Int.natAbs_pos.2 d0) 2
  refine ⟨d.natAbs ^ 2, C * K, ?_, ⟨D_one_pos, by rw [← Matrix.mul_assoc, k1_2, Matrix.smul_mul], k2, ?_⟩, fun w => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have p : ∀ m, m ≤ (Y + 2) ^ m := fun m => (Nat.lt_pow_self (by omega)).le
    rw [AbsoluteValue.abs_apply, hn, Int.abs_eq_natAbs, mul_one, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at dl
    norm_cast at dl
    rw [pow_mul, pow_add, pow_mul]
    refine Nat.pow_le_pow_left (dl.trans (Nat.mul_le_mul ((Nat.factorial_le hCardLe).trans (p _))
      ((Nat.pow_le_pow_left ?_ _).trans (Nat.pow_le_pow_right (by positivity) hCardLe)))) 2
    rw [pow_add, pow_succ, pow_succ, mul_comm n Y, mul_comm Y n]
    gcongr <;> first | exact p n | omega
  · change _ * ThetaMatrixArithmetic.realMatrix _ = ThetaMatrixArithmetic.realMatrix _ * _
    rwa [show ThetaMatrixArithmetic.realMatrix (ThetaMatrixArithmetic.queryKey (C * K)) = (C * K).map (Int.castRingHom ℝ) from Matrix.ext fun _ _ => Rat.cast_intCast _]
  · obtain ⟨a, e⟩ := c2 w h
    rw [IsTrivialOn, ← e, mulVec_mulVec, ← smul_mulVec]
    congr 1
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [k1_2]
    exact Matrix.ext fun _ _ => by simp
  · have := (c1 (K.map (Int.castRingHom ℚ) *ᵥ flattenMatrix w)).symm.trans ((mulVec_mulVec _ _ _).trans
      ((congrArg (· *ᵥ flattenMatrix w) Matrix.map_mul.symm).trans h))
    rw [← B.smul_mem_iff (Nat.cast_ne_zero.2 D_one_pos.ne' : (_ : ℚ) ≠ 0), ← show _ = _ • w from
      Matrix.ext fun i j => congrFun this (i, j)]
    exact sum_mem fun l _ => B.smul_mem _ (b1 l.2).1
end MixedShimura2.PointedDifferentialAlgebra
end
section
namespace MixedShimura2.PointedDifferentialAlgebra
open Matrix Siegel2
theorem symmetric_trace_basis_holds : SymmetricOrthogonalProjectorBounds := fun r R₀ hR hr => by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℚ (ReducedFourVertexData r ℚ) = n := ⟨_, rfl⟩
  have exists_injective_family_of_distinct_fibers : n ≤ GrowthBounds.E 1 R₀ := by
    rw [← hn, Module.finrank_matrix, Module.finrank_self]; exact (GrowthBounds.le_E_succ_of_Le (k := 0) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  obtain ⟨e, b1, he⟩ := ParabolicLieAlgebraBounds.integer_solution_bound_explicit (Fin n × Fin n) _ (hR.E 2) (GrowthBounds.le_E_succ_of_Le (k := 1) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3)))
  rw [GrowthBounds.E_comp] at b1
  refine ⟨2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2), (GrowthBounds.le_E_succ_of_Le (k := 3) hR (by repeat' first | (apply GrowthBounds.Le.parameterCoord; with_reducible assumption) | (apply GrowthBounds.Le.of_le_E_mono; with_reducible assumption; decide) | (apply GrowthBounds.Le.of_nat2; decide) | (with_reducible first | apply GrowthBounds.Le.add | apply GrowthBounds.Le.mul | apply GrowthBounds.Le.pow | apply GrowthBounds.Le.factorial3 | apply GrowthBounds.Le.card_fin2 | apply GrowthBounds.Le.card_sum2 | apply GrowthBounds.Le.card_prod2 | apply GrowthBounds.Le.card_option2 | apply GrowthBounds.Le.card_subtype2 | apply GrowthBounds.Le.card_fun3))), fun L Y hL hY => ?_⟩
  obtain ⟨f, h1, h2⟩ := hn ▸ MixedArithmeticBounds.exists_finrank_spanning_family {A ∈ L | ∃ B : ReducedFourVertexData r ℤ, (∀ i j, |B i j| ≤ Y) ∧ B.map (Int.cast : ℤ → ℚ) = A}
    ⟨L.zero_mem, 0, by simp, by simp⟩
  choose h3 β h4 h5 using h1
  have h6 : ∀ l, (β l).IsSymm := fun l => Matrix.ext fun i j => Int.cast_injective (α := ℚ) ((h5 l ▸ hL _ (h3 l) :
    ((β l).map (Int.cast : ℤ → ℚ)).IsSymm).apply i j)
  have h7 : ∀ m k, (β m * β k).trace = ∑ p : Fin r × Fin r, β m p.1 p.2 * β k p.1 p.2 := fun m k => by
    simp only [trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, (h6 k).apply]
  have hAbsMulLe : ∀ {a b x y : ℤ}, |a| ≤ x → |b| ≤ y → |a * b| ≤ x * y := fun ha hb =>
    (abs_mul _ _).trans_le (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
  have hyPos : (0 : ℤ) ≤ Y := Int.natCast_nonneg Y
  obtain ⟨q, z, q0, hQBound, hOneLeZ2, dvd_of_hat_eq_zero⟩ := (he ((Fin r × Fin r) × Fin n) (r * r * (Y * Y) * Y + Y)
    (fun a p => (β p.2 * β a.2).trace * β p.1 a.1.1 a.1.2) (fun a => β a.2 a.1.1 a.1.2) fun a =>
      ⟨(h4 _ _ _).trans (by push_cast; exact le_add_of_nonneg_left (by positivity)), fun p => by
        refine (hAbsMulLe (x := r * r * (Y * Y)) ?_ (h4 _ _ _)).trans (by push_cast; linarith)
        rw [h7]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
          hAbsMulLe (h4 _ _ _) (h4 _ _ _)).trans_eq (by simp))⟩).2 (by
      obtain ⟨Z, hDataZ⟩ := exists_gram_pseudo_inverse (of fun (a : Fin r × Fin r) l => (β l a.1 a.2 : ℝ))
      refine ⟨fun p => Z p.1 p.2, fun a => Eq.trans ?_ (congrFun₂ hDataZ a.1 a.2)⟩
      rw [Fintype.sum_prod_type, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [h7, Matrix.mul_apply, transpose_apply, of_apply, Int.cast_mul, Int.cast_sum]
      ring)
  have exists_injective_family_of_distinct_fibers : ∀ a : ℕ, a ≤ (Y + 2) ^ a := fun a => (Nat.lt_pow_self (by omega)).le
  have b1 : (r * r * (Y * Y) * Y + Y + 2) ^ e ≤ (Y + 2) ^ ((r * r + 3 + 3) * e) := by
    rw [pow_mul, pow_add _ (r * r + 3)]
    refine Nat.pow_le_pow_left (le_trans ?_ (Nat.mul_le_mul_right _ (exists_injective_family_of_distinct_fibers _))) e
    generalize r * r = R
    nlinarith [Nat.zero_le (R * Y * Y), Nat.zero_le (R * Y), Nat.zero_le (Y * Y * Y), Nat.zero_le (Y * Y)]
  have b2 : (2 + 2 * (n * n)) * ((r * r * (Y * Y) * Y + Y + 2) ^ e * (Y + 2) ^ 2) ≤
      (Y + 2) ^ (2 + 2 * (n * n) + ((r * r + 3 + 3) * e + 2)) := by
    rw [pow_add _ (2 + 2 * (n * n)), pow_add _ ((r * r + 3 + 3) * e)]
    exact Nat.mul_le_mul (exists_injective_family_of_distinct_fibers _) (Nat.mul_le_mul_right _ b1)
  have hOneLeZ2 : ∀ p, |z p| ≤ ((r * r * (Y * Y) * Y + Y + 2) ^ e : ℕ) := fun p => by exact_mod_cast hOneLeZ2 p
  generalize (r * r * (Y * Y) * Y + Y + 2) ^ e = W at hQBound hOneLeZ2 b2
  have first_index_card_le_two_pow_T : q ≤ W * (Y + 2) ^ 2 := hQBound.trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine ⟨2 * q, fun i j => (q : ℤ) • (single i j 1 + single j i 1) - ∑ p : Fin n × Fin n, (2 * z p * β p.1 i j) • β p.2,
    by omega, (Nat.mul_le_mul (Nat.le_add_right _ _) first_index_card_le_two_pow_T).trans b2, fun i j => ⟨?_, ?_, fun a b => ?_, fun S hS => ?_⟩,
    fun K _ _ s hs => ?_⟩
  · simp only [IsSymm, transpose_sub, transpose_smul, transpose_add, transpose_single, transpose_sum, (h6 _).eq,
      add_comm (single j i (1 : ℤ))]
  · simp only [add_comm (single j i (1 : ℤ)), fun l => (h6 l).apply i j]
  · refine le_trans ?_ (by exact_mod_cast b2 : ((2 + 2 * (n * n)) * (W * (Y + 2) ^ 2) : ℤ) ≤ _)
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [add_mul, mul_comm (2 : ℤ) (W * _)]
    refine (abs_sub _ _).trans (add_le_add (hAbsMulLe (by rw [Nat.abs_cast]; exact_mod_cast first_index_card_le_two_pow_T) ?_)
      ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ =>
        hAbsMulLe (hAbsMulLe (hAbsMulLe abs_two.le (hOneLeZ2 p)) ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two)))
          ((h4 _ _ _).trans (le_add_of_nonneg_right zero_le_two))).trans_eq (by simp; ring))))
    rw [Matrix.add_apply, single_apply, single_apply]
    split_ifs <;> simp
  · obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (h2 (hY hS))
    rw [Matrix.mul_sum, trace_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, trace_integer_combination_eq β q z i j _ (hL _ (h3 k)), ← h5]
    refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have := congrArg (fun x : ℤ => 2 * (x : ℚ)) (dvd_of_hat_eq_zero ((i, j), k))
    simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum] at this
    rw [mul_assoc, Matrix.map_apply, ← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show ((β p.2).map (Int.cast : ℤ → ℚ) * (β k).map (Int.cast : ℤ → ℚ)).trace = ((β p.2 * β k).trace : ℤ) by
      simp [trace, Matrix.mul_apply]]
    ring
  · rw [show ((2 * q : ℕ) : K) • s - _ = ∑ p : Fin n × Fin n, (2 * z p * ((β p.2).map (Int.cast : ℤ → K) * s).trace) •
        (f p.1).map (Rat.cast : ℚ → K) from Matrix.ext fun i j => by
      rw [Matrix.sub_apply, of_apply, trace_integer_combination_eq β q z i j s hs]
      simp [Matrix.sum_apply, ← h5]]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h3 _, rfl⟩)
end MixedShimura2.PointedDifferentialAlgebra
end
