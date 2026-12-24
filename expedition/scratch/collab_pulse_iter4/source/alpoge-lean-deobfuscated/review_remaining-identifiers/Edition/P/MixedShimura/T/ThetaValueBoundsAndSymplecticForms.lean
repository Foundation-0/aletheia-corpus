/- Reading edition
Defines field elements bounded by valuation budgets, proves closure under products and
sums, and develops the real symplectic form identities used to rewrite shifted theta
values with exponential factors.
-/

import P.MixedShimura.P.PolynomialBoundsAndArithmeticDescent
import P.MixedShimura.M.MaxValuationCoordinateLemmas
import P.Siegel.T.ThetaRootsOfUnityAlgebraicity

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.ValuationGaloisDescent
open Matrix Siegel2 MixedShimura2.MixedArithmeticBounds MixedShimura2.MixedArithmeticBounds.I
open MixedShimura2.Special2 (ComplexSubfield projectiveHeight HasBoundedAnnihilatingPolynomial coordinateRatio GlobalSections2)
open ThetaMatrixArithmetic (survives augmentedCoords twistedTranslate)
variable {g r : ℕ}

def withinBounds {κ : Type} [Fintype κ] (k : ComplexSubfield) (Z : κ → ℂ) (a b : ℕ) (x : ℂ) : Prop := x ∈ k ∧
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, RulePiece ν t → ν x ≤ t ^ a * supCoordinateValuation ν Z ^ b
section
variable {κ : Type} [Fintype κ] {k : ComplexSubfield} {Z : κ → ℂ} {a a' b b' : ℕ} {x y : ℂ}
lemma withinBounds.mul (h : withinBounds k Z a b x) (h' : withinBounds k Z a' b' y) : withinBounds k Z (a + a') (b + b') (x * y) :=
  ⟨mul_mem h.1 h'.1, fun Γ _ ν t p => by
    rw [map_mul, pow_add, pow_add, mul_mul_mul_comm]; exact mul_le_mul' (h.2 Γ ν t p) (h'.2 Γ ν t p)⟩
lemma withinBounds.exists_root_of_pow_eq {n : ℕ} (n0 : n ≠ 0) (hk : ex (1 / n) ∈ k) (e : x ^ n = 1) (h : withinBounds k Z a b y) : withinBounds k Z a b (x * y) := by
  have : NeZero n := ⟨n0⟩
  obtain ⟨i, -, rfl⟩ := (Siegel2.ValuationGaloisDescent.isPrimitiveRoot_ex_inv n0).eq_pow_of_pow_eq_one e
  exact ⟨mul_mem (pow_mem hk i) h.1, fun Γ _ ν t p => by rw [map_mul, valuation_root_of_unity_eq_one2 ν n0 e, one_mul]; exact h.2 Γ ν t p⟩
lemma withinBounds.up (h : withinBounds k Z a b x) (le : a ≤ a') : withinBounds k Z a' b x :=
  ⟨h.1, fun Γ _ ν t p => (h.2 Γ ν t p).trans (mul_le_mul' (pow_le_pow_right₀ p.1 le) le_rfl)⟩
lemma withinBounds.sum2 {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, withinBounds k Z a b (f i)) :
    withinBounds k Z (a + s.card) b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine ⟨add_mem (h i).1 ih.1, fun Γ _ ν t p => (p.2 _ _).trans ?_⟩
    rw [← add_assoc, pow_succ', mul_assoc]
    exact mul_le_mul' le_rfl (max_le (((h i).up (Nat.le_add_right _ _)).2 Γ ν t p) (ih.2 Γ ν t p))
lemma withinBounds.abelianProd {ι : Type} (s : Finset ι) {f : ι → ℂ} (h : ∀ i, withinBounds k Z a b (f i)) :
    withinBounds k Z (s.card * a) (s.card * b) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun Γ _ ν t p => by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_one_mul, add_one_mul, mul_comm (f i)]
    exact ih.mul (h i)
lemma isAlgebraic_height_le_of_bounded (h1 : HeightAxioms) (hDataZ : HasBoundedAnnihilatingPolynomial Z) {κ' : Type} [Fintype κ'] {x : κ' → ℂ} {s : ℂ} (s0 : s ≠ 0) (x0 : x ≠ 0)
    (h : ∀ i, withinBounds k Z a b (s * x i)) : firstRadius k x ∧ projectiveHeight x ≤ b * projectiveHeight Z + a := by
  refine ⟨fun i j => by rw [← mul_div_mul_left _ _ s0]; exact div_mem (h i).1 (h j).1, ?_⟩
  obtain ⟨i, -⟩ := Function.ne_iff.1 (ne_zero_and_algebraic_multiple hDataZ).1
  have : Nonempty κ := ⟨i⟩
  obtain ⟨hOneLeZ2, hNormLe24⟩ := (h1.2.1 κ Z hDataZ).2 b
  obtain ⟨a1, a2⟩ := (h1.1 κ' κ (s • x) (Z ^ b) a fun Γ _ ν t p => digitIndex_le fun i => by
    rw [coeffNorm_pow_le3]; exact (h i).2 Γ ν t p).2 hOneLeZ2 (smul_ne_zero s0 x0)
  have := ((h1.2.1 κ' _ a1).1 s⁻¹ (inv_ne_zero s0)).2
  rw [inv_smul_smul₀ s0] at this
  rw [this, ← hNormLe24]; exact a2
lemma bounded_annihilators_of_field_coordinates (h0 : GlobalSections2) [FiniteDimensional ℚ k] {v : κ → ℂ} (v0 : v ≠ 0) (h : firstRadius k v) : HasBoundedAnnihilatingPolynomial v ∧ HasBoundedAnnihilatingPolynomial (coordinateRatio v) := by
  refine ⟨(h0.1 κ v).2.1.2 ⟨v0, fun i j => PointedDifferentialAlgebra.curve_valuation_ratio_cases k (h i j)⟩, (h0.1 _ _).2.1.2 ⟨?_, fun i j =>
    PointedDifferentialAlgebra.curve_valuation_ratio_cases k (div_mem (h i.1 i.2) (h j.1 j.2))⟩⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v0
  exact Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩
lemma height_nonneg_of_annihilated (h0 : GlobalSections2) {v : κ → ℂ} (h : HasBoundedAnnihilatingPolynomial v) : 0 ≤ projectiveHeight v := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b⟩ := (h0.1 κ v).1 t ht
  exact a ▸ b
lemma height_roots_le_card_mul (h0 : GlobalSections2) (h1 : HeightAxioms) {v : κ → ℂ} (h : HasBoundedAnnihilatingPolynomial v) (h' : HasBoundedAnnihilatingPolynomial (coordinateRatio v)) : projectiveHeight (coordinateRatio v) ≤ Fintype.card κ * projectiveHeight v := by
  classical
  let s := Finset.univ.filter fun i => v i ≠ 0
  have := (isAlgebraic_height_le_of_bounded (k := ⊤) (a := 0) (b := s.card) h1 h (s := ∏ i ∈ s, v i)
    (Finset.prod_ne_zero_iff.2 fun i hi => (Finset.mem_filter.1 hi).2) (ne_zero_and_algebraic_multiple h').1 fun p => ⟨trivial, fun Γ _ ν t _ => by
      by_cases c : v p.2 = 0
      · simp [coordinateRatio, c]
      have m : p.2 ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩
      rw [coordinateRatio, ← Finset.prod_erase_mul s v m, mul_assoc, mul_div_cancel₀ _ c, pow_zero, one_mul,
        ← Finset.card_erase_add_one m, pow_succ, map_mul, map_prod]
      exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun i _ => le_digitIndex ν v i) (le_digitIndex ν v _)⟩).2
  rw [Nat.cast_zero, add_zero] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ s) (height_nonneg_of_annihilated h0 h))
end

def symplecticPairing2 (x y : SymplecticIndex g → ℝ) : ℝ := x ⬝ᵥ J (Fin g) ℝ *ᵥ y
lemma sympForm_add_left2 (x y z : SymplecticIndex g → ℝ) : symplecticPairing2 (x + y) z = symplecticPairing2 x z + symplecticPairing2 y z := by simp [symplecticPairing2, add_dotProduct]
lemma sympForm_add_right2 (x y z : SymplecticIndex g → ℝ) : symplecticPairing2 x (y + z) = symplecticPairing2 x y + symplecticPairing2 x z := by simp [symplecticPairing2, mulVec_add, dotProduct_add]
lemma sympForm_antisymm2 (x y : SymplecticIndex g → ℝ) : symplecticPairing2 y x = -symplecticPairing2 x y := by
  rw [symplecticPairing2, symplecticPairing2, dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
lemma J_int_cast_real : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
lemma neg_J_pairing_eq_neg_symplectic_pairing (x y : SymplecticIndex g → ℝ) : ThetaMatrixArithmetic.logDeriv2 (-J (Fin g) ℤ) x y = -symplecticPairing2 x y := by
  rw [ThetaMatrixArithmetic.logDeriv2, symplecticPairing2, Matrix.map_neg _ Int.cast_neg, J_int_cast_real, neg_mulVec, dotProduct_neg]
lemma lower_tail_eq_ex_mul (τ : CoordinateFamily g) (x y : SymplecticIndex g → ℝ) : lowerTail τ x y = ex ((-symplecticPairing2 x y / 2 : ℝ) : ℂ) * ThetaAndLieBounds.realOrder τ (x + y) := by
  rw [lowerTail]; push_cast; rfl
lemma thetaTranslate_eq_lowerTail (τ : CoordinateFamily g) (x y : SymplecticIndex g → ℝ) : twistedTranslate (-J (Fin g) ℤ) x (ThetaAndLieBounds.realOrder τ) y = lowerTail τ x y := by
  rw [lower_tail_eq_ex_mul, twistedTranslate, neg_J_pairing_eq_neg_symplectic_pairing, add_comm]; rfl
lemma zpow_pow_eq_one {x : ℂ} {N : ℕ} (a : ℤ) (e : x ^ N = 1) : (x ^ a) ^ N = 1 := by
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, e, _root_.one_zpow]
lemma exp_halfForm_pow_eq_one {N : ℕ} (hPos13 : N ≠ 0) (a b : SymplecticIndex g → ℤ) : ex ((-symplecticPairing2 (survives N a) (survives N b) / 2 : ℝ) : ℂ) ^ (2 * N ^ 2) = 1 := by
  have := pairing_ex_pow (-J (Fin g) ℤ) N a b
  rw [neg_J_pairing_eq_neg_symplectic_pairing] at this
  change ThetaMatrixArithmetic.hIdem4 _ ^ _ = 1
  rw [this]
  exact zpow_pow_eq_one _ (Complex.isPrimitiveRoot_exp (2 * N ^ 2) (by positivity)).pow_eq_one
def intQuadraticForm (S : CoordinateFamily r) (m : Fin r → ℤ) : ℂ := (fun j => (m j : ℂ)) ⬝ᵥ S *ᵥ fun j => (m j : ℂ)
lemma quadExp_add (S S' : CoordinateFamily r) (m : Fin r → ℤ) : intQuadraticForm (S + S') m = intQuadraticForm S m + intQuadraticForm S' m := by
  rw [intQuadraticForm, add_mulVec, dotProduct_add]; rfl
lemma quadExp_localRules (S : ReducedFourVertexData r ℝ) (m : Fin r → ℤ) : intQuadraticForm (local_rules S) m = ((augmentedCoords m ⬝ᵥ S *ᵥ augmentedCoords m : ℝ) : ℂ) := by
  simp [intQuadraticForm, local_rules, augmentedCoords, dotProduct, mulVec]
lemma quad_form_eq_sympForm (b v : MixedShimura2.IsPowerProductForm g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ (bᵀ * J (Fin g) ℝ * v) *ᵥ m = symplecticPairing2 (b *ᵥ m) (v *ᵥ m) := by
  rw [symplecticPairing2, ← vecMul_transpose b m, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
lemma half_scaledBox_quad_eq_neg (b v : MixedShimura2.IsPowerProductForm g r ℝ) (m : Fin r → ℝ) : m ⬝ᵥ ((2 : ℝ)⁻¹ • scaledBoxBudget b v) *ᵥ m = -symplecticPairing2 (b *ᵥ m) (v *ᵥ m) := by
  rw [smul_mulVec, dotProduct_smul, scaledBoxBudget, sub_mulVec, dotProduct_sub, quad_form_eq_sympForm, quad_form_eq_sympForm, sympForm_antisymm2, smul_eq_mul]; ring
lemma lowerTail_shift_factor (τ : CoordinateFamily g) (x : SymplecticIndex g → ℝ) (b v : MixedShimura2.IsPowerProductForm g r ℝ) (s : CoordinateFamily r) (m : Fin r → ℤ) :
    lowerTail τ x ((v + b) *ᵥ augmentedCoords m) * ex (intQuadraticForm (s + local_rules ((2 : ℝ)⁻¹ • scaledBoxBudget b v)) m / 2) =
      ex ((-symplecticPairing2 x (b *ᵥ augmentedCoords m) / 2 : ℝ) : ℂ) * (lowerTail τ (x + b *ᵥ augmentedCoords m) (v *ᵥ augmentedCoords m) * ex (intQuadraticForm s m / 2)) := by
  rw [lower_tail_eq_ex_mul, lower_tail_eq_ex_mul, add_mulVec, quadExp_add, quadExp_localRules, half_scaledBox_quad_eq_neg, sympForm_add_right2, sympForm_add_left2, add_comm (v *ᵥ augmentedCoords m), ← add_assoc,
    mul_right_comm, ← Siegel2.ValuationGaloisDescent.ex_add, mul_right_comm (ex _) (ThetaAndLieBounds.realOrder _ _), ← mul_assoc, ← Siegel2.ValuationGaloisDescent.ex_add, ← Siegel2.ValuationGaloisDescent.ex_add]
  congr 2; push_cast; ring
lemma mulVec_rescale_eq {κ : Type} [Fintype κ] {D : ℕ} (A : Matrix (SymplecticIndex g) κ ℤ) {B : Matrix (SymplecticIndex g) κ ℝ}
    (h : ∀ i j, B i j = A i j / D) (N : ℕ) (a : κ → ℤ) : B *ᵥ survives N a = survives (D * N) (A *ᵥ a) := by
  ext i
  simp only [mulVec, dotProduct, survives, h, Int.cast_sum, Int.cast_mul, Nat.cast_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => div_mul_div_comm _ _ _ _
lemma exists_rescale_of_dvd {N N' : ℕ} (h : N ∣ N') (h0 : N' ≠ 0) (a : SymplecticIndex g → ℤ) : ∃ a', survives N a = survives N' a' := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨q • a, by rw [mul_comm, survives_mul_nsmul (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0))]⟩

def ThetaCoefficientHeightBounds (g M : ℕ) : Prop := 0 < M ∧ ∀ r, (∀ T ∈ siegelBlockMatrices g r, co M T ≠ 0) ∧ ∃ c C : ℕ, ∀ (T : CoordinateFamily (g + r)) k, PointedDifferentialAlgebra.isDefinedAtLevel M T k →
  ∀ (N n : ℕ) (𝓜 : Finset (Fin r → ℤ)), 0 < N → (∀ m ∈ 𝓜, ∑ j, |m j| ≤ n) →
    ∃ (k' : ComplexSubfield) (κ : Type) (_ : Fintype κ) (Z : κ → ℂ) (ϑ : ℂ), ϑ ≠ 0 ∧ FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧ HasBoundedAnnihilatingPolynomial Z ∧
      projectiveHeight Z ≤ C + projectiveHeight (coordinateRatio (co M T)) ∧ ∀ x, ∀ m ∈ 𝓜, withinBounds k' Z (c * (n ^ 2 + 1)) (c * (n ^ 2 + 1)) (thetaFourierTerm T (survives N x) m / ϑ)
lemma extensionCandidates (E : Ext) (h0 : GlobalSections2) (h1 : HeightAxioms) (hPeriod3 : NormalizedEvaluationBound) (scaleChain : PointedDifferentialAlgebra.LevelFieldTorsionCompatibility) (dg : EvaluationFieldDegreeBound) (g : ℕ) : EventuallyOnPositiveMultiples (ThetaCoefficientHeightBounds g) := by
  refine PointedDifferentialAlgebra.frobenius_data_mono (PointedDifferentialAlgebra.eventually_divisible_and (E.b.2.2.2.1 g) (scaleChain g)) fun M M0 ⟨⟨c₁, 𝒯, G⟩, scaleChain⟩ => ⟨M0, fun r => ?_⟩
  have off := (E.b.2.2.2.2.1 g r M c₁ 𝒯 G).off
  have ne : ∀ T ∈ siegelBlockMatrices g r, co M T ≠ 0 := fun T hT => ((off T hT).2 none).elim fun c hc => Function.ne_iff.2 ⟨_, hc⟩
  obtain ⟨e, he⟩ := hPeriod3 g
  obtain ⟨c, hc⟩ := dg g r M M0
  obtain ⟨C, hC⟩ := exists_nat_ge (projectiveHeight ![(1 : ℂ), 1 / 2])
  refine ⟨ne, e + c, C, fun T k hK N n 𝓜 hPos13 hm => ?_⟩
  have := hK.2.1
  have := PointedDifferentialAlgebra.binaryEquiv k
  obtain ⟨c₀, n0⟩ := (off T hK.1).2 none
  have one : coordinateRatio (co M T) ((none, c₀), (none, c₀)) = 1 := div_self n0
  rw [(((E.b.2.1 g r).1 T hK.1).2.2.2 M (none, c₀)).2] at n0
  obtain ⟨k', fd, le, hKSpec, z, hZ⟩ := hc T k N 𝓜 hPos13 fun σ f => scaleChain r T k σ hK f
  have a2 : HasBoundedAnnihilatingPolynomial ![(1 : ℂ), 1 / 2] := (bounded_annihilators_of_field_coordinates (k := k) h0 (Function.ne_iff.2 ⟨0, by simp⟩) fun i j =>
    div_mem (by fin_cases i <;> simp) (by fin_cases j <;> simp)).1
  obtain ⟨hOneLeZ2, hNormLe24⟩ := h1.2.2 _ _ _ _ a2 (bounded_annihilators_of_field_coordinates h0 (ne T hK.1) hK.2.2.2).2
  refine ⟨k', _, inferInstance, _, _, n0, fd, le,
    hKSpec.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))), z, hOneLeZ2, by rw [hNormLe24]; linarith,
    fun x m h => ⟨hZ c₀ x m h, fun Γ _ ν t p => ?_⟩⟩
  have : Nonempty (Fin 2 × PreservesUpper g r M × PreservesUpper g r M) := ⟨0, (none, c₀), (none, c₀)⟩
  have b := (le_digitIndex ν _ 0).trans (he r M G.grading_rep.2.1 M0 T hK.1 c₀ n0 N n x m hPos13 (hm m h) Γ ν t p)
  rw [coeffNorm_pow_le3] at b
  have l := Nat.mul_le_mul_right (n ^ 2 + 1) (Nat.le_add_right e c)
  exact b.trans (mul_le_mul' (pow_le_pow_right₀ p.1 l) (pow_le_pow_right₀
    (le_trans (by simp [one]) (le_digitIndex ν _ (0, (none, c₀), (none, c₀)))) l))

end MixedShimura2.ValuationGaloisDescent
