/- Reading edition
Restates the bounded conjugation lemma for Siegel points in weighted exponent form and
derives structural data for approximable families with explicit polynomial exponents.
-/

import P.PureShimura.T.TraceFormAndKillingPairBounds
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.E.EquivariantTowerLowerBounds
import P.PureShimura.P.PeriodMapEffectiveStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 intMatrixToReal_inv_mul toR_intCast2 up)
open PureShimura2.SubdataAndModularForms.T (doubleCoverPoly clear)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y v : Vec2 D.n ℝ} {T : ℝ}
theorem bounded_conjugation_box_statement (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (g : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition g) (PureShimuraBounds2.WeightedTensor.affineLineGrading 3) PureShimuraBounds2.WeightedTensor.Condition fun (C : ℕ) => 0 < C ∧ ∀ σ ∈ siegelProof g, ∀ (𝒜 : Set (MatrixFamily g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, IsInfinitesimallySymplectic (intMatrixToReal2 A) ∧ digitIndex (hcLe2 σ) (intMatrixToReal2 A) ≤ ν) → hcLe2 σ ∈ Submodule.span ℝ (intMatrixToReal2 '' 𝒜) → ∃ δ : Siegel2.SubFamily g,
      (∀ i j, |hcLe2 (Siegel2.act2 δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, IsInfinitesimallySymplectic A → ∀ i j, (intMatrixToReal2 δ.1 * A * intMatrixToReal2 δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * digitIndex (hcLe2 σ) A := by
  obtain ⟨c, hc, gatherAt⟩ := gatherAt g
  obtain ⟨a, ha, H⟩ := PureShimuraBounds2.WeightedTensor.EquivariantExponentBounds.exists_lower_bound_of_four_places Siegel2.reduced_metric_and_complex_structure_bounds g hc
  obtain ⟨b, hb, H'⟩ := PureShimuraBounds2.WeightedTensor.EquivariantExponentBounds.exists_lower_bound_of_weighted_norm Siegel2.inverse_weighted_coercivity g ha
  have m0 := lt_min ha hb
  obtain ⟨R, hR⟩ := PureShimuraBounds2.WeightedTensor.exists_nat_ge_bounded (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
  obtain ⟨hOneLeR, hOneLeRC, hOneLeRA, hOneLeRMinSq⟩ : 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
  refine ⟨2 * R ^ 3, Nat.cast_pos (α := ℝ).1 (by push_cast; positivity), fun σ hσ 𝒜 ν hOneLeNu h hs => ?_⟩
  obtain ⟨δ, r⟩ := gatherAt σ hσ
  have e := Siegel2.ThetaAndLieBounds.T.periodComplexStructure_action gram_bounds δ hσ
  obtain ⟨χ, x1, hChiSpec⟩ : ∃ χ : SymplecticIndex g → ℝ, (∀ i, χ (.inl i) = ((Siegel2.act2 δ.1 σ i i).im)⁻¹ ∧ χ (.inr i) = (Siegel2.act2 δ.1 σ i i).im) ∧
    Siegel2.LaurentPoly a (Siegel2.extendModuli (Siegel2.act2 δ.1 σ)) χ := ⟨_, fun _ => ⟨rfl, rfl⟩, (H _ r).1⟩
  have w := ((Siegel2.dominance_closure_properties _ _ _ _ _ m0 ((Siegel2.dominance_closure_properties _ Unit _ _ _ ha hChiSpec).1 _ m0 (min_le_left _ _))).2 _ _
    ((Siegel2.dominance_closure_properties _ Unit _ _ _ hb (H' _ _ hChiSpec).2).1 _ m0 (min_le_right _ _))).1
  have k : ∀ A, IsInfinitesimallySymplectic A → ∀ i j, χ i * (χ j)⁻¹ * (intMatrixToReal2 δ.1 * A * intMatrixToReal2 δ⁻¹.1) i j ^ 2 ≤ R * digitIndex (hcLe2 σ) A := fun A s i j => by
    have n : digitIndex (hcLe2 σ) A = digitIndex (hcLe2 (Siegel2.act2 δ.1 σ)) (intMatrixToReal2 δ.1 * A * intMatrixToReal2 δ⁻¹.1) := by
      rw [digitIndex, digitIndex, e, ← mul_assoc, trace_mul_comm _ (intMatrixToReal2 δ⁻¹.1)]
      simp only [mul_assoc, ← mul_assoc (intMatrixToReal2 δ⁻¹.1) (intMatrixToReal2 δ.1), intMatrixToReal_inv_mul, one_mul]
    have s' := Siegel2.ThetaAndLieBounds.T.isInfinitesimallySymplectic_conj δ s
    generalize intMatrixToReal2 δ.1 * A * intMatrixToReal2 δ⁻¹.1 = A' at n s'
    have := w.2.2.2 fun p => A' p.1 p.2
    rw [show _ ⬝ᵥ _ = digitIndex (hcLe2 σ) A by
      rw [n, digitIndex, ← Siegel2.ThetaAndLieBounds.T.adjoin_eq_ev complex_structure_properties r.1 s', ← Siegel2.ThetaAndLieBounds.T.kronecker_action_eq_mul_transpose, dotProduct, Fintype.sum_prod_type_right]; rfl] at this
    have z := fun p => mul_nonneg (w.2.1 p).le (sq_nonneg (A' p.1 p.2))
    exact (Finset.single_le_sum (fun p _ => z p) (Finset.mem_univ (i, j))).trans ((le_mul_of_one_le_left
      (Finset.sum_nonneg fun p _ => z p) hOneLeRMinSq).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this R.cast_nonneg))
  have hOneLeRNu : 1 ≤ R * ν := one_le_mul_of_one_le_of_one_le hOneLeR hOneLeNu
  have hImLeRNu : ∀ i, (Siegel2.act2 δ.1 σ i i).im ≤ R * ν := fun i => not_lt.1 fun lt => by
    refine (r.1.2.inv.diag_pos (i := i)).ne' ((congrFun (congrFun e (.inr i)) (.inl i)).trans (LinearMap.mem_ker (f := entryLinearMap ℝ ℝ
      (Sum.inr i) (Sum.inl i) ∘ₗ LinearMap.mulRight ℝ (intMatrixToReal2 δ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (intMatrixToReal2 δ.1)).1 (Submodule.span_le.2 ?_ hs)))
    rintro _ ⟨A, m, rfl⟩
    have := (k _ (h A m).1 (.inr i) (.inl i)).trans (mul_le_mul_of_nonneg_left (h A m).2 R.cast_nonneg)
    change (intMatrixToReal2 δ.1 * intMatrixToReal2 A * intMatrixToReal2 δ⁻¹.1) _ _ = 0
    rw [← intMatrixToReal_mul3, ← intMatrixToReal_mul3, intMatrixToReal2, map_apply] at this ⊢
    rw [(x1 i).1, (x1 i).2, inv_inv] at this
    by_contra z
    have hOneLeZ2 : (1 : ℝ) ≤ ((δ.1 * A * δ⁻¹.1) (.inr i) (.inl i) : ℤ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs (by exact_mod_cast z))
    nlinarith [mul_le_mul_of_nonneg_left hOneLeZ2 (mul_self_nonneg (Siegel2.act2 δ.1 σ i i).im)]
  have y2 : ∀ i, ((Siegel2.act2 δ.1 σ i i).im)⁻¹ ≤ R * ν := fun i => (inv_anti₀ hc (r.2.1 i)).trans
    (((inv_le_iff_one_le_mul₀ hc).2 hOneLeRC).trans (le_mul_of_one_le_right R.cast_nonneg hOneLeNu))
  have hChiAndInvBound : ∀ i, χ i ≤ R * ν ∧ (χ i)⁻¹ ≤ R * ν := by
    rintro (i | i)
    exacts [by rw [(x1 i).1, inv_inv]; exact ⟨y2 i, hImLeRNu i⟩, by rw [(x1 i).2]; exact ⟨hImLeRNu i, y2 i⟩]
  refine ⟨δ, fun i j => ?_, fun A s i j => ?_⟩
  · have n1 : |Siegel2.empty2 ((Siegel2.act2 δ.1 σ).map im) i j| ≤ R * (R * ν) := by
      rcases i with i | i <;> rcases j with j | j
      swap
      · exact (le_mul_of_one_le_left (abs_nonneg _) hOneLeRC).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((r.2.2.1 i j).trans (hImLeRNu i)) R.cast_nonneg)
      all_goals exact abs_zero.trans_le (by positivity)
    have hAbsBound := (le_mul_of_one_le_left (abs_nonneg _) hOneLeRA).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ((H _ r).2 i j) R.cast_nonneg))
    have := abs_sub ((hcLe2 (Siegel2.act2 δ.1 σ) + Siegel2.empty2 ((Siegel2.act2 δ.1 σ).map im)) i j) (Siegel2.empty2 ((Siegel2.act2 δ.1 σ).map im) i j)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hOneLeRNu R.cast_nonneg, mul_le_mul_of_nonneg_right hOneLeR (show (0 : ℝ) ≤ R * (R * ν) by positivity)]
  · have p1 := hChiSpec.2.1 i
    have p2 := hChiSpec.2.1 j
    have k1_2 := k A s i j
    have := mul_le_mul (mul_le_mul (hChiAndInvBound i).2 (hChiAndInvBound j).1 p2.le (by positivity)) k1_2 (by positivity) (by positivity)
    rw [← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_mul, one_mul] at this
    push_cast
    nlinarith [sq_nonneg ((intMatrixToReal2 δ.1 * A * intMatrixToReal2 δ⁻¹.1) i j)]
variable (h : ApproximableFamily D l r τ B q) {m : ℕ} {V : SquareMatrix D.n ℤ} {R : Fin D.n → MatrixFamily g ℤ}
include h
omit h
theorem approximable_families_have_structure (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (hRate3 : ReductionTheoryBounds) : forAllApproximableFamilies (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 9)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c q D _ l r τ B => ∃ m V R, residualTerm2 l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), IsReduced2 D Z y → ∃ P δ, ReducedPositionData D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, hCSpec⟩ := bounded_conjugation_box_statement gatherAt g
  obtain ⟨c, hRate3⟩ := hRate3 n
  obtain ⟨e, e1, e2, hCeilAddTwoLeE⟩ := PureShimuraBounds2.WeightedTensor.of_exists <| show ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e from ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
  refine ⟨C + 8 * e * 2, fun D l r τ B n1 s1 k1_2 h => ?_⟩
  obtain ⟨m, V, R, z, m1⟩ := exists_bounded_data h
  refine ⟨m, V, R, z, fun Z => ?_⟩
  have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  have hZNonneg : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + Z + 2 := ⟨_, rfl⟩
  have t : 2 ≤ x := by linarith
  have x1 : ∀ k, 0 < k → x ≤ x ^ k := fun k hKPos => le_self_pow₀ (by linarith) hKPos.ne'
  have hMLeXPow : (m : ℝ) ≤ x ^ e := (Nat.cast_le.2 m1).trans (by
    rw [Nat.cast_pow]; exact (pow_le_pow_left₀ hBNonneg (by linarith) _).trans (pow_le_pow_of_le6 t (by omega)))
  have hBAddQLeXPow : (B : ℝ) + q ≤ x ^ e := (add_le_add (le_trans (by linarith) (x1 _ (Nat.succ_pos ⌈q⌉₊))) (le_trans
    (by exact_mod_cast Nat.le_ceil q) ((natCast_le_pow_self4 t _).trans (pow_le_pow_of_le6 t (Nat.le_succ _))))).trans ((two_pow_mono t _).trans (pow_le_pow_of_le6 t hCeilAddTwoLeE))
  have l1 : x ^ e ≤ x ^ (C + 8 * e * 2) := pow_le_pow_of_le6 t (by omega)
  rw [← hx]
  refine ⟨⟨t.trans (x1 _ (by omega)), (natCast_le_pow_self4 t _).trans (pow_le_pow_of_le6 t (by omega)), hMLeXPow.trans l1, le_trans (by linarith) (x1 _ (by omega)),
    hBAddQLeXPow.trans l1⟩, fun y hy hYSpec => ?_⟩
  obtain ⟨P, hP⟩ := (hRate3 D B n1 s1 k1_2 3 Z y hYSpec).1
  replace hP : ∀ i, hPolar D y (frameZeroSet (P.1ᵀ i)) ≤ x ^ e := fun i => (hP i).trans (hx ▸ pow_le_pow_of_le6 (hx ▸ t) e2)
  obtain ⟨Z', hOneLeZ2, hZSpec⟩ := lieCenter h
  have hTwoLeXPow : 2 ≤ x ^ e := t.trans (x1 _ (by omega))
  obtain ⟨δ, d1, d2⟩ := hCSpec _ (signMatrix h hy) _ (x ^ (8 * e)) (one_le_pow₀ (by linarith)) (by
      rintro A (⟨_, ⟨i, rfl⟩, rfl⟩ | a)
      · obtain ⟨f1, f2⟩ := z.perm_apply_eq_of_fixes_torsion h hy (P.1ᵀ i)
        refine ⟨(z.digitIndex h hy f1).1, (z.digitIndex h hy f1).2.trans ?_⟩
        have := domainPairMatrix_nonneg2 hy.1 (frameZeroSet (P.1ᵀ i))
        have := domainPairMatrix_nonneg2 hy.1 (frameZeroSet (V *ᵥ P.1ᵀ i))
        calc _ ≤ x ^ e * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * ((x ^ e) ^ 2 * x ^ e))) := by
              gcongr
              refine f2.trans ?_
              gcongr
              exacts [by nlinarith, hP i]
          _ = _ := by ring
      · exact ⟨(hOneLeZ2 A a).2.1, (trace_form_eq_int_of_commute (signMatrix h hy) (hOneLeZ2 A a).2.1 ((hZSpec y hy).1 A a)).trans_le (le_trans (by exact_mod_cast (hOneLeZ2 A a).2.2.1)
          (le_trans (b := x) (a := (B : ℝ)) (by linarith) (x1 _ (by omega))))⟩)
    ((hZSpec y hy).2 m V R z (Set.range fun i => V *ᵥ P.1ᵀ i) (by
      obtain ⟨c, hc⟩ := exists_coords_in_basis P y
      refine (Submodule.smul_mem_iff _ (mul_ne_zero (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') two_ne_zero)).1 ?_
      rw [show ((m : ℝ) * 2) • y = intMatrixToReal2 V *ᵥ y by rw [z.hV, smul_mulVec, add_mulVec, one_mulVec, hy.2, mul_smul, two_smul], hc,
        mulVec_sum]
      exact sum_mem fun i _ => by
        rw [mulVec_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, castVec_mulVec2 _ _⟩)))
  refine ⟨P, δ, fun i => (hP i).trans l1, fun i j => (d1 i j).trans ((doubleCoverPoly _ _ t).trans (pow_le_pow_of_le6 t (by omega))), fun A s i j => ?_⟩
  have := d2 A s i j
  rw [← pow_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (doubleCoverPoly _ _ t) (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans this) (by positivity)))
end PureShimura2.SubdataAndModularForms.R
