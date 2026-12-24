/- Reading edition
Develops power-of-T arithmetic, trace-form identities for infinitesimally symplectic
integer matrices, and scaling, additivity and fixed-vector bounds for the positive pair
form, used to control commuting spans.
-/

import P.PureShimura.H.HolomorphicPeriodDeterminants
import P.PureShimura.B.BoundedAlgebraicIntegersAndShifts
import P.Siegel.L.LieCentralizerBoundsAndConjugation
import P.Siegel.I.InverseQuadraticFormCoercivity
import P.Siegel.D.DominanceClosurePropertiesOfForms
import P.Siegel.R.ReducedMetricComplexStructureBounds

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

theorem exists_uniform_bound_le2 {P : ℕ → ℕ → Prop} (h : ∀ m, ∃ c, P m c) (n : ℕ) : ∃ c₀, ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c hc using h
  exact ⟨(Finset.range (n + 1)).sup c, fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩⟩
theorem mul_le_pow_add8 (t : 2 ≤ T) {a b : ℝ} {i j : ℕ} (h : a ≤ T ^ i) (h' : b ≤ T ^ j) (z : 0 ≤ b) : a * b ≤ T ^ (i + j) :=
  (mul_le_mul h h' z (by positivity)).trans_eq (pow_add _ _ _).symm
theorem natCast_le_pow_self4 (t : 2 ≤ T) (C : ℕ) : (C : ℝ) ≤ T ^ C := by simpa using doubleCoverPoly C 0 t
theorem abs_le_pow_of_sq_le {a : ℝ} {i : ℕ} (t : 2 ≤ T) (h : a ^ 2 ≤ T ^ (i + i)) : |a| ≤ T ^ i :=
  abs_le_of_sq_le_sq (by rwa [sq (T ^ i), ← pow_add]) (by positivity)
def digitIndex (J A : MatrixFamily g ℝ) : ℝ := (J * A * J * A).trace
theorem trace_form_eq_int_of_commute {σ : CoordinateFamily g} (h : σ ∈ siegelProof g) {A : MatrixFamily g ℤ} (s : IsInfinitesimallySymplectic (intMatrixToReal2 A)) (c : hcLe2 σ * intMatrixToReal2 A = intMatrixToReal2 A * hcLe2 σ) :
    digitIndex (hcLe2 σ) (intMatrixToReal2 A) = (symplecticTrace A : ℤ) := by
  have j := ((complex_structure_properties g).1 σ h).1
  replace s : _ = _ := s
  rw [symplecticTrace, Int.cast_neg, ← Rat.cast_intCast, ← Siegel2.ThetaAndLieBounds.T.intToRat_trace, ← Siegel2.ThetaAndLieBounds.T.trace_to_real2, toR_intCast2, intMatrixToReal_mul3, intMatrixToReal_mul3, intMatrixToReal_mul3, digitIndex,
    ← trace_neg, show intMatrixToReal2 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show intMatrixToReal2 Aᵀ = (intMatrixToReal2 A)ᵀ from rfl]
  exact congrArg trace (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (c * hcLe2 σ + intMatrixToReal2 A * j + J (Fin g) ℝ * s - J_squared (Fin g) ℝ * intMatrixToReal2 A) * intMatrixToReal2 A)
theorem symplectic_cast_iff {A : MatrixFamily g ℤ} : IsInfinitesimallySymplectic (intMatrixToReal2 A) ↔ IsInfinitesimallySymplectic A := by
  rw [IsInfinitesimallySymplectic, IsInfinitesimallySymplectic, ← show intMatrixToReal2 (J (Fin g) ℤ) = J (Fin g) ℝ from Matrix.map_J _ (Int.castRingHom ℝ), show (intMatrixToReal2 A)ᵀ = intMatrixToReal2 Aᵀ from rfl,
    ← intMatrixToReal_mul3, ← intMatrixToReal_mul3, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [intMatrixToReal2, Matrix.add_apply, map_apply, Matrix.zero_apply, ← Int.cast_add, Int.cast_eq_zero]
theorem exists_reduction_bound (gatherAt : Siegel2.AdaptedPolynomialBasis) (g : ℕ) : ∃ C : ℕ, 0 < C ∧ ∀ σ ∈ siegelProof g, ∀ (𝒜 : Set (MatrixFamily g ℤ)) (ν : ℝ), 1 ≤ ν →
    (∀ A ∈ 𝒜, IsInfinitesimallySymplectic (intMatrixToReal2 A) ∧ digitIndex (hcLe2 σ) (intMatrixToReal2 A) ≤ ν) → hcLe2 σ ∈ Submodule.span ℝ (intMatrixToReal2 '' 𝒜) → ∃ δ : Siegel2.SubFamily g,
      (∀ i j, |hcLe2 (Siegel2.act2 δ.1 σ) i j| ≤ C * ν) ∧
        ∀ A, IsInfinitesimallySymplectic A → ∀ i j, (intMatrixToReal2 δ.1 * A * intMatrixToReal2 δ⁻¹.1) i j ^ 2 ≤ C * ν ^ 2 * digitIndex (hcLe2 σ) A := by
  obtain ⟨c, hc, gatherAt⟩ := gatherAt g
  obtain ⟨a, ha, H⟩ := Siegel2.reduced_metric_and_complex_structure_bounds g c hc
  obtain ⟨b, hb, H'⟩ := Siegel2.inverse_weighted_coercivity (SymplecticIndex g) a ha
  have m0 := lt_min ha hb
  obtain ⟨R, hROneLe, hRCOneLe, hRAOneLe, hRMinSqOneLe⟩ : ∃ R : ℕ, 1 ≤ (R : ℝ) ∧ 1 ≤ R * c ∧ 1 ≤ R * a ∧ 1 ≤ R * min a b ^ 2 := by
    obtain ⟨R, hR⟩ := exists_nat_ge (1 + c⁻¹ + a⁻¹ + (min a b ^ 2)⁻¹)
    have k : ∀ x : ℝ, 0 < x → x⁻¹ ≤ R → 1 ≤ R * x := fun x x0 h => (inv_le_iff_one_le_mul₀ x0).1 h
    have := inv_pos.2 hc
    have := inv_pos.2 ha
    have := inv_pos.2 (pow_pos m0 2)
    exact ⟨R, by linarith, k _ hc (by linarith), k _ ha (by linarith), k _ (pow_pos m0 2) (by linarith)⟩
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
      (Finset.sum_nonneg fun p _ => z p) hRMinSqOneLe).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this R.cast_nonneg))
  have hOneLeRNu : 1 ≤ R * ν := one_le_mul_of_one_le_of_one_le hROneLe hOneLeNu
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
    (((inv_le_iff_one_le_mul₀ hc).2 hRCOneLe).trans (le_mul_of_one_le_right R.cast_nonneg hOneLeNu))
  have hChiAndInvBound : ∀ i, χ i ≤ R * ν ∧ (χ i)⁻¹ ≤ R * ν := by
    rintro (i | i)
    exacts [by rw [(x1 i).1, inv_inv]; exact ⟨y2 i, hImLeRNu i⟩, by rw [(x1 i).2]; exact ⟨hImLeRNu i, y2 i⟩]
  refine ⟨δ, fun i j => ?_, fun A s i j => ?_⟩
  · have n1 : |Siegel2.empty2 ((Siegel2.act2 δ.1 σ).map im) i j| ≤ R * (R * ν) := by
      rcases i with i | i <;> rcases j with j | j
      swap
      · exact (le_mul_of_one_le_left (abs_nonneg _) hRCOneLe).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((r.2.2.1 i j).trans (hImLeRNu i)) R.cast_nonneg)
      all_goals exact abs_zero.trans_le (by positivity)
    have hAbsBound := (le_mul_of_one_le_left (abs_nonneg _) hRAOneLe).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ((H _ r).2 i j) R.cast_nonneg))
    have := abs_sub ((hcLe2 (Siegel2.act2 δ.1 σ) + Siegel2.empty2 ((Siegel2.act2 δ.1 σ).map im)) i j) (Siegel2.empty2 ((Siegel2.act2 δ.1 σ).map im) i j)
    rw [Matrix.add_apply, add_sub_cancel_right, ← Matrix.add_apply] at this
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hOneLeRNu R.cast_nonneg, mul_le_mul_of_nonneg_right hROneLe (show (0 : ℝ) ≤ R * (R * ν) by positivity)]
  · have p1 := hChiSpec.2.1 i
    have p2 := hChiSpec.2.1 j
    have k1_2 := k A s i j
    have := mul_le_mul (mul_le_mul (hChiAndInvBound i).2 (hChiAndInvBound j).1 p2.le (by positivity)) k1_2 (by positivity) (by positivity)
    rw [← mul_assoc, mul_mul_mul_comm, inv_mul_cancel₀ p1.ne', mul_inv_cancel₀ p2.ne', one_mul, one_mul] at this
    push_cast
    nlinarith [sq_nonneg ((intMatrixToReal2 δ.1 * A * intMatrixToReal2 δ⁻¹.1) i j)]

theorem castVec_mulVec2 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (v : Vec2 b ℤ) : frameZeroSet (A *ᵥ v) = A.map (Int.cast : ℤ → ℝ) *ᵥ frameZeroSet v :=
  funext fun i => by simp [frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, mulVec, dotProduct]
theorem killing_pairing_intCast (a b : Vec2 D.n ℤ) : frameZeroSet a ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ frameZeroSet b = (a ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ b : ℤ) := by
  simp [frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, mulVec, dotProduct, killingMatrix2]
theorem ad_cast2 (a : Vec2 D.n ℤ) : ad D.L ℝ (frameZeroSet a) = intMatrixToReal2 (ad D.L ℤ a) := by
  ext i j; simp [ad, frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, intMatrixToReal2, Matrix.sum_apply, -zsmul_eq_mul]
theorem domainPairMatrix_nonneg2 (h : y ∈ D.X) (v : Vec2 D.n ℝ) : 0 ≤ hPolar D y v := (hodgeMetric_posDef2 (mem_periods_of_mem_domain h)).posSemidef.dotProduct_mulVec_nonneg v
theorem eq_zero_of_domainPairMatrix_eq_zero (h : y ∈ D.X) (e : hPolar D y v = 0) : v = 0 := by_contra fun z => ((hodgeMetric_posDef2 (mem_periods_of_mem_domain h)).dotProduct_mulVec_pos z).ne' e
theorem twisted_killing_mulVec_of_ad_zero (e : ad D.L ℝ y *ᵥ v = 0) : D.twistedKillingForm y *ᵥ v = -(killingMatrix2 D.L ℝ *ᵥ v) := by
  rw [Datum2.twistedKillingForm, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero]
theorem domainPairMatrix_eq_neg_killing (e : ad D.L ℝ y *ᵥ v = 0) : hPolar D y v = -(v ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ v) := by rw [hPolar, twisted_killing_mulVec_of_ad_zero e, dotProduct_neg]
theorem pair_form_smul (c : ℝ) : hPolar D y (c • v) = c ^ 2 * hPolar D y v := by
  simp only [hPolar, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
theorem pair_form_add_le (h : y ∈ D.X) (u v : Vec2 D.n ℝ) : hPolar D y (u + v) ≤ 2 * hPolar D y u + 2 * hPolar D y v := by
  have := domainPairMatrix_nonneg2 h (u - v)
  simp only [hPolar, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at this ⊢
  linarith
theorem exists_coords_in_basis (P : IntGL D.n) (v : Vec2 D.n ℝ) : ∃ c : Vec2 D.n ℝ, v = ∑ i, c i • frameZeroSet (P.1ᵀ i) := ⟨hgZero2 ℝ P⁻¹ *ᵥ v, by
  conv_lhs => rw [← one_mulVec v, ← (cast_integral_matrix_inv_products P).1, ← mulVec_mulVec]
  exact funext fun j => by simp [mulVec, dotProduct, frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, mul_comm]⟩
def hControl5 (R : Fin D.n → MatrixFamily g ℤ) (v : Vec2 D.n ℤ) : MatrixFamily g ℤ := ∑ k, v k • R k
variable (l r) in
structure residualTerm2 (m : ℕ) (V : SquareMatrix D.n ℤ) (R : Fin D.n → MatrixFamily g ℤ) : Prop where
  m0 : 0 < m
  hV : intMatrixToReal2 V = (m : ℝ) • (1 + realSquareMatrix l)
  hR : ∀ v, intMatrixToReal2 (hControl5 R v) = (m : ℝ) • rhoLinear r (frameZeroSet v)
variable (D τ) in
structure ReducedPositionData (y : Vec2 D.n ℝ) (T : ℝ) (P : IntGL D.n) (δ : Siegel2.SubFamily g) : Prop where
  hP : ∀ i, hPolar D y (frameZeroSet (P.1ᵀ i)) ≤ T
  hIndexJ : ∀ i j, |hcLe2 (Siegel2.act2 δ.1 (τ y)) i j| ≤ T
  hA : ∀ A, IsInfinitesimallySymplectic A → ∀ i j, (intMatrixToReal2 δ.1 * A * intMatrixToReal2 δ⁻¹.1) i j ^ 2 ≤ T * digitIndex (hcLe2 (τ y)) A

variable (h : ApproximableFamily D l r τ B q) {m : ℕ} {V : SquareMatrix D.n ℤ} {R : Fin D.n → MatrixFamily g ℤ}
include h
theorem exists_bounded_data : ∃ m V R, residualTerm2 l r m V R ∧ m ≤ B ^ (D.n + 1) := by
  obtain ⟨-, -, ⟨a, a0, a1, a2⟩, k, -⟩ := h.inv
  choose b exists_injective_family_of_distinct_fibers b1 b2 using k
  obtain ⟨L, hL⟩ := clear fun i j => (a2 i j).trans (dvd_mul_left a (∏ k, b k))
  choose R hR using fun k => clear fun i j => (b2 k i j).trans ((Finset.dvd_prod_of_mem b (Finset.mem_univ k)).mul_right a)
  refine ⟨_, (((∏ k, b k) * a : ℕ) : ℤ) • 1 + L, R, ⟨Nat.mul_pos (Finset.prod_pos fun k _ => exists_injective_family_of_distinct_fibers k) a0, ?_, fun v => ?_⟩,
    Nat.mul_le_mul ((Finset.prod_le_pow_card _ _ B fun k _ => b1 k).trans_eq (congrArg _ (Finset.card_fin _))) a1⟩ <;> generalize (∏ k, b k) * a = m at *
  · ext i j
    have := congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hL i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    rw [intMatrixToReal2, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, one_apply,
      Int.cast_add, this]
    split_ifs <;> simp [realSquareMatrix, mul_add]
  · ext i j
    have := fun k => congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (hR k) i) j)
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at this
    simp [intMatrixToReal2, hControl5, rhoLinear, Fintype.linearCombination_apply, Matrix.sum_apply, this, frameZeroSet, countable_algebraicClosure_rat, matrixCentralizer, toR, Finset.mul_sum, mul_left_comm,
      -zsmul_eq_mul]
theorem pair_form_invariant_of_fixed (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (v : Vec2 D.n ℝ) : hPolar D y (realSquareMatrix l *ᵥ v) = hPolar D y v := by
  have := (isIntertwiner h).hPolar (m := D.mem) (m' := D.mem) y v
  rwa [hy.2] at this
theorem commute_of_ad_zero (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (b : realSquareMatrix l *ᵥ v = v) (e : ad D.L ℝ y *ᵥ v = 0) : hcLe2 (τ y) * rhoLinear r v = rhoLinear r v * hcLe2 (τ y) :=
  sub_eq_zero.1 (by rw [commutator_rhoLinear h hy b, e, map_zero, smul_zero])
theorem trace_form_le_pair_form (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (b : realSquareMatrix l *ᵥ v = v) : digitIndex (hcLe2 (τ y)) (rhoLinear r v) ≤ (B + q) * hPolar D y v := by
  obtain ⟨p, k, p1, p2, k1_2, hAdKZero, rfl⟩ : ∃ p k, realSquareMatrix l *ᵥ p = p ∧ p ∈ D.pp y ∧ realSquareMatrix l *ᵥ k = k ∧ ad D.L ℝ y *ᵥ k = 0 ∧ v = k + p := by
    have := fixed_ad_mulVec h hy.2 (fixed_ad_mulVec h hy.2 b)
    exact ⟨-(ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v), v + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v, by rw [mulVec_neg, this], neg_mem ⟨_, rfl⟩,
      by rw [mulVec_add, this, b], by rw [mulVec_add, ad_sq_on_pp_eq_neg (x := ad D.L ℝ y *ᵥ v) hy.1 ⟨v, rfl⟩]; exact add_neg_cancel _, by simp⟩
  have e : hPolar D y (k + p) = hPolar D y k + hPolar D y p := by
    rw [domainPairMatrix_eq_neg_killing hAdKZero, domainPairMatrix_eq_killing_of_mem hy.1 p2, hPolar, mulVec_add, twisted_killing_mulVec_of_ad_zero hAdKZero, show D.twistedKillingForm y = -(killingMatrix2 D.L ℝ * twistMatrix D.L y) from rfl, neg_mulVec,
      ← mulVec_mulVec, (mem_pp_iff_anti_fixed (mem_periods_of_mem_domain hy.1)).1 p2, mulVec_neg, neg_neg]
    simp only [add_dotProduct, dotProduct_add, dotProduct_neg, killing_symm p k]
    ring
  have t1 := (h.trace_height_bound y hy p p1).1 p2
  have t2 := (h.trace_height_bound y hy k k1_2).2 hAdKZero
  have a1 := (lower_left_trace_eq_zero h hy p1 p2).1
  have a2 := commute_of_ad_zero h hy k1_2 hAdKZero
  have j := ((complex_structure_properties g).1 _ (signMatrix h hy)).1
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  rw [rho_linear_apply] at t1 t2
  rw [e, map_add, digitIndex, show hcLe2 (τ y) * (rhoLinear r k + rhoLinear r p) * hcLe2 (τ y) = rhoLinear r p - rhoLinear r k by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) a2 * hcLe2 (τ y) + rhoLinear r k * j + hcLe2 (τ y) * a1 - j * rhoLinear r p]
  simp only [sub_mul, mul_add, trace_sub, trace_add, trace_mul_comm (rhoLinear r p) (rhoLinear r k), ← sq]
  nlinarith [mul_nonneg q0.le (domainPairMatrix_nonneg2 hy.1 k), mul_nonneg (B.cast_nonneg (α := ℝ)) (domainPairMatrix_nonneg2 hy.1 p)]
theorem residualTerm2.perm_apply_eq_of_fixes_torsion (z : residualTerm2 l r m V R) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) (u : Vec2 D.n ℤ) :
    realSquareMatrix l *ᵥ frameZeroSet (V *ᵥ u) = frameZeroSet (V *ᵥ u) ∧ hPolar D y (frameZeroSet (V *ᵥ u)) ≤ m ^ 2 * (4 * hPolar D y (frameZeroSet u)) := by
  rw [castVec_mulVec2, show V.map _ = _ from z.hV, smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, (isIntertwiner h).mulVec_mulVec_cancel2, pair_form_smul, add_comm]
  exact ⟨rfl, mul_le_mul_of_nonneg_left ((pair_form_add_le hy.1 _ _).trans_eq (by rw [pair_form_invariant_of_fixed h hy]; ring)) (sq_nonneg _)⟩
theorem residualTerm2.digitIndex (z : residualTerm2 l r m V R) (hy : y ∈ IsTrivialOn D (realSquareMatrix l)) {u : Vec2 D.n ℤ} (b : realSquareMatrix l *ᵥ frameZeroSet u = frameZeroSet u) :
    IsInfinitesimallySymplectic (intMatrixToReal2 (hControl5 R u)) ∧ digitIndex (hcLe2 (τ y)) (intMatrixToReal2 (hControl5 R u)) ≤ (B + q) * (m ^ 2 * hPolar D y (frameZeroSet u)) := by
  have b' : realSquareMatrix l *ᵥ (m : ℝ) • frameZeroSet u = (m : ℝ) • frameZeroSet u := by rw [mulVec_smul, b]
  rw [z.hR, ← map_smul, ← pair_form_smul]
  exact ⟨(h.lie _ _ b' b').1, trace_form_le_pair_form h hy b'⟩
theorem lieCenter : ∃ Z : Set (MatrixFamily g ℤ), (∀ A ∈ Z, (∀ A' ∈ Z, A * A' = A' * A) ∧ IsInfinitesimallySymplectic (intMatrixToReal2 A) ∧ symplecticTrace A ≤ B ∧
    ∀ v, realSquareMatrix l *ᵥ v = v → intMatrixToReal2 A * rhoLinear r v = rhoLinear r v * intMatrixToReal2 A) ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), (∀ A ∈ Z, hcLe2 (τ y) * intMatrixToReal2 A = intMatrixToReal2 A * hcLe2 (τ y)) ∧
      ∀ m V R, residualTerm2 l r m V R → ∀ U : Set (Vec2 D.n ℤ), y ∈ Submodule.span ℝ (frameZeroSet '' U) →
        hcLe2 (τ y) ∈ Submodule.span ℝ (intMatrixToReal2 '' (hControl5 R '' U ∪ Z)) := by
  obtain ⟨ζ, Z, hOneLeZ2, dvd_of_hat_eq_zero, k⟩ := h.lieCenter
  refine ⟨Z, fun A a => ⟨(dvd_of_hat_eq_zero A a).2.2.1, symplectic_cast_iff.2 (dvd_of_hat_eq_zero A a).2.1, (dvd_of_hat_eq_zero A a).1, (dvd_of_hat_eq_zero A a).2.2.2⟩, fun y hy => ⟨fun A a => ?_,
    fun m V R z U hU => (k y hy).2 ▸ add_mem (Submodule.smul_mem _ _ (Submodule.mem_comap (f := rhoLinear r).1 (Submodule.span_le.2 ?_ hU)))
      (Submodule.span_mono (Set.image_mono Set.subset_union_right) hOneLeZ2)⟩⟩
  · rw [(k y hy).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (dvd_of_hat_eq_zero A a).2.2.2 y hy.2, (Commute.span_left (by
      rintro _ ⟨A', a', rfl⟩
      exact (intMatrixToReal_mul3 _ _).symm.trans ((congrArg intMatrixToReal2 ((dvd_of_hat_eq_zero A' a').2.2.1 A a)).trans (intMatrixToReal_mul3 _ _))) ζ hOneLeZ2).eq]
  · rintro _ ⟨u, m, rfl⟩
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')).1 (Submodule.subset_span ⟨_, .inl ⟨u, m, rfl⟩, (z.hR u).trans (map_smul _ _ _).symm⟩)
omit h
theorem reduction_statement (gatherAt : Siegel2.AdaptedPolynomialBasis) (hRate3 : boundedBasisAndDisplacement) : UniformInLevel fun c q D _ l r τ B => ∃ m V R, residualTerm2 l r m V R ∧ ∀ Z : ℕ, let T : ℝ := (B + Z + 2) ^ c
    (2 ≤ T ∧ D.n ≤ T ∧ m ≤ T ∧ Z ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), IsReduced2 D Z y → ∃ P δ, ReducedPositionData D τ y T P δ := fun n g q => by
  obtain ⟨C, C0, hCBound⟩ := exists_reduction_bound gatherAt g
  obtain ⟨c, hRate3⟩ := hRate3 n
  obtain ⟨e, e1, e2, hCeilLe⟩ : ∃ e, n + 1 ≤ e ∧ c ≤ e ∧ ⌈q⌉₊ + 2 ≤ e := ⟨n + c + ⌈q⌉₊ + 2, by omega, by omega, by omega⟩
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
    (by exact_mod_cast Nat.le_ceil q) ((natCast_le_pow_self4 t _).trans (pow_le_pow_of_le6 t (Nat.le_succ _))))).trans ((two_pow_mono t _).trans (pow_le_pow_of_le6 t hCeilLe))
  have l1 : x ^ e ≤ x ^ (C + 8 * e * 2) := pow_le_pow_of_le6 t (by omega)
  rw [← hx]
  refine ⟨⟨t.trans (x1 _ (by omega)), (natCast_le_pow_self4 t _).trans (pow_le_pow_of_le6 t (by omega)), hMLeXPow.trans l1, le_trans (by linarith) (x1 _ (by omega)),
    hBAddQLeXPow.trans l1⟩, fun y hy hYSpec => ?_⟩
  obtain ⟨P, hP⟩ := (hRate3 D B n1 s1 k1_2 3 Z y hYSpec).1
  replace hP : ∀ i, hPolar D y (frameZeroSet (P.1ᵀ i)) ≤ x ^ e := fun i => (hP i).trans (hx ▸ pow_le_pow_of_le6 (hx ▸ t) e2)
  obtain ⟨Z', hOneLeZ2, dvd_of_hat_eq_zero⟩ := lieCenter h
  have hTwoLeXPow : 2 ≤ x ^ e := t.trans (x1 _ (by omega))
  obtain ⟨δ, d1, d2⟩ := hCBound _ (signMatrix h hy) _ (x ^ (8 * e)) (one_le_pow₀ (by linarith)) (by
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
      · exact ⟨(hOneLeZ2 A a).2.1, (trace_form_eq_int_of_commute (signMatrix h hy) (hOneLeZ2 A a).2.1 ((dvd_of_hat_eq_zero y hy).1 A a)).trans_le (le_trans (by exact_mod_cast (hOneLeZ2 A a).2.2.1)
          (le_trans (b := x) (a := (B : ℝ)) (by linarith) (x1 _ (by omega))))⟩)
    ((dvd_of_hat_eq_zero y hy).2 m V R z (Set.range fun i => V *ᵥ P.1ᵀ i) (by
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
