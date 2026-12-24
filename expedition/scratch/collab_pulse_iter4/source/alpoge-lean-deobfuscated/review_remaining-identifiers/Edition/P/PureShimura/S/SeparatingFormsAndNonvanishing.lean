/- Reading edition
Defines explicit separating-form, nonvanishing-neighborhood and approximating-translate
statements, proves them from analytic inputs, and combines them to show modular forms are
nonzero at some bounded translate.
-/

import P.PureShimura.S.SeparatingFormsAndNonvanishingNeighborhoods
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitModularApproximationStatements
import P.PureShimura.C.CentralizerLiftHeightBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.V
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData Siegel2.FrobeniusProjectiveFiltration
open W (realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator IsReduced2 SubFamily IsTrivialOn norm2 FrameworkConditions approxClosure LipschitzNormBound explicitLipschitzWeightedNorm)
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance hasFamilySizeWithAdvice)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {γ : IntGL D.n} {l : SquareMatrix D.n ℚ} {x y z : Vec2 D.n ℝ} {B T k k₀ Y : ℕ} {f g u : Vec2 D.n ℝ → ℂ}
def separatingFormsExplicit : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 40)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ (Z k : ℕ) (s : Finset (Vec2 D.n ℝ)), (∀ y ∈ s, IsReduced2 D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  coefficientSpace D (D.level2 3) 1 k u ∧ (∀ x ∈ D.X, norm2 D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * norm2 D k u y
theorem separatingFormsExplicit.to_combined_input : separatingFormsExplicit  → SeparatingFormsExist2  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance separatingFormsExplicit.coe : Coe (separatingFormsExplicit ) (SeparatingFormsExist2 ) := ⟨separatingFormsExplicit.to_combined_input⟩
theorem separating_forms_explicit_holds (selectByKeyOrder : PeakSectionApprox) : separatingFormsExplicit := fun n => by
  obtain ⟨c, hc⟩ := selectByKeyOrder n
  obtain ⟨a, ha⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => 4 * (W * (W * c) + 1) := .of_dist_le2 <| show encodedChartWitness _ from by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have k2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, coefficientSpace D (D.level2 3) 1 k u ∧ (∀ x ∈ D.X, norm2 D k u x ≤ c) ∧ 2 * (1 / 4) ≤ norm2 D k u y := fun y => by
    obtain ⟨u, u1, hLeMul3, hUBound14⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, mem_coefficientSpace_iff2.2 u1, hLeMul3, ?_⟩
    have p := hUBound14 y (approxClosure_refl (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.idx5 (EntrywiseAnalyticAt.tensor2 D y) y ^ k / (√(blockMinGram D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.idx5 (EntrywiseAnalyticAt.tensor2 D y) y‖ = blockMinGram D y from rfl, Real.div_sqrt] at q
    unfold norm2
    linarith
  choose u u1 hLeMul3 hUBound14 using this
  obtain ⟨b, hb⟩ := representativeOrZero (fun q p : S => u q p * (√(blockMinGram D p ^ k) : ℝ)) fun p => (hUBound14 p).trans_eq (sum_coeff_abs_eq _).symm
  have e : ∀ x, norm2 D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(blockMinGram D x ^ k) : ℝ))‖ := fun x => by
    rw [← sum_coeff_abs_eq, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, coefficientSpace_smul_general (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (coefficientSpace D (D.level2 3) 1 k) (fun _ _ => coefficientSpace_add)
    coefficientSpace_zero (s := Finset.univ) fun q _ => coefficientSpace_smul_general (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [normFromZero_inv_smul C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, sum_coeff_abs_eq, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (hLeMul3 q x m) (normFromZero_nonneg _ _ _ _) (Nat.cast_nonneg _)
  · rw [normFromZero_inv_smul C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
def nonvanishingNeighborhoodExplicit : Prop := uniformDiscriminantStatement (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 48)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X => ∀ Γ Y k v, GradingRep D Γ Y → IsNonvanishingForm2 D Γ k v → ∃ y, IsReduced2 D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  approxClosure D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → approxClosure D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem nonvanishingNeighborhoodExplicit.to_combined_input : nonvanishingNeighborhoodExplicit  → NonvanishingNeighborhoodExists  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance nonvanishingNeighborhoodExplicit.coe : Coe (nonvanishingNeighborhoodExplicit ) (NonvanishingNeighborhoodExists ) := ⟨nonvanishingNeighborhoodExplicit.to_combined_input⟩
theorem nonvanishing_neighborhood_explicit_holds (cn : ProjectiveThetaImageInvariance) (overflow_le_bucket_capacity : F.SpecialLieStructure) (tensor2 : ModelDimensionFormula) (nm : NumericalDomainBounds) (torsion_coset_definable_holds : SmallPointNearFixedLocus) (left_independent_input_proof : BoundedFixedPointRepresentatives) (dec : ModularFormTailDecay) (twisted_norm_sub_bounds : explicitLipschitzWeightedNorm) (selectByKeyOrder : PeakSectionApprox) : nonvanishingNeighborhoodExplicit := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := torsion_coset_definable_holds n, separating_forms_explicit_holds selectByKeyOrder n, dec n, twisted_norm_sub_bounds n
  obtain ⟨c, hc⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := .of_dist_le2 <| show encodedChartWitness _ from by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (isEquivariant_one D) denomBound_one (mem_fixedSet_one_iff.2 base_point_mem_domain)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, hLeMul3, hUBound14⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have hK6 : 0 < k₀ := by rw [e]; positivity
  have ten_pow_eight_le_T : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := rowSchedule cn tensor2 nm torsion_coset_definable_holds left_independent_input_proof dec s L (isEquivariant_one D) denomBound_one v1 hK6 u1 hLeMul3
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (mem_fixedSet_one_iff.2 m)).image (norm2 D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (isAnalyticallyIrreducible_X overflow_le_bucket_capacity D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, mem_fixedSet_one_iff.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => ne_zero_of_norm_bound (hUBound14 _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, hZSpec, hZAux⟩ := normalized_lub_bounds hC C0
  have g := coefficientSpace_smul_general (coefficientSpace_mul L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have exceptionRateNNReal := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (isEquivariant_one D) (mul_one 1) denomBound_one (by omega) g g1 z hZSpec
    n).trans cellsFromWires).not_gt hZAux
  refine ⟨z, spreadGain_mono exceptionRateNNReal ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (hZero5 (isEquivariant_one D)) (realSquareMatrix_involution (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (mem_fixedSet_one_iff.2 (And.left a)) y (mem_fixedSet_one_iff.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : norm2 D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [norm2, o]
  linarith [(w x z a hZSpec.1).1, (w x' x b a.1).1]
theorem bounded_models_of_nonvanishing (htPos2 : nonvanishingNeighborhoodExplicit) (hkLe3 : SmallFixedPointApprox) : SmallPointVanishingCriterion := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := htPos2 n, hkLe3 n
  obtain ⟨c, hc⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => (W + W ^ c₁) ^ c₂ := .of_dist_le2 <| show encodedChartWitness _ from by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', cartanForm_map_one, complement_mul_add, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨isEquivariant_one D,
    denomBound_mono denomBound_one (Nat.one_le_pow _ _ (by omega)), (mem_fixedSet_one_iff.2 t.1).2⟩) t
  exact p x x' (approxClosure_refl t.1) complement_mul_add (z _ (mono27 cartanForm_map_one ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def approximatingTranslateExplicit : Prop := uniformTransferStatementTop (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 48)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → IsReduced2 D T y → ∃ α, neatCompatibleMonoid D ((X + T + 2) ^ c) α ∧ approxClosure D (1 / T) (reindexRat α y₀) y
theorem approximatingTranslateExplicit.to_combined_input : approximatingTranslateExplicit  → ApproximatingTranslateExists  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance approximatingTranslateExplicit.coe : Coe (approximatingTranslateExplicit ) (ApproximatingTranslateExists ) := ⟨approximatingTranslateExplicit.to_combined_input⟩
theorem approximating_translate_explicit_holds (gp : QuadraticFieldExtensionBound) (nm : NumericalDomainBounds) (orbit_cover : BoundedRationalFrameApprox) : approximatingTranslateExplicit := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := orbit_cover D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => (W + c₂ * W ^ 2) ^ c₁ := .of_dist_le2 <| show encodedChartWitness _ from by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y ten_pow_eight_le_T exceptionRateNNReal => ?_⟩
  have m := b.2.2.2.1 _ C.chartData2.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y exceptionRateNNReal.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ spreadGain_mono exceptionRateNNReal (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, denomBound_mono a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem nonvanishing_at_translate_of_neighborhood (htPos2 : nonvanishingNeighborhoodExplicit) (hProd5 : approximatingTranslateExplicit) : nonvanishingAtTranslateExplicit := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := htPos2 n, hProd5 D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => (W + W ^ c₁) ^ c₂ := .of_dist_le2 <| show encodedChartWitness _ from by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, exceptionRateNNReal, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) exceptionRateNNReal
  exact ⟨α, ⟨a.1, a.2.1, denomBound_mono a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (approxClosure_refl exceptionRateNNReal.1) q⟩
theorem combined_bound_of_neighborhood_translate (htPos2 : nonvanishingNeighborhoodExplicit) (hProd5 : approximatingTranslateExplicit) (hkLe3 : SmallFixedPointApprox) (reduction_framework_holds : CenterConfigurationExplicitStatement) : GaloisPointVanishingCriterion := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, hAux, h5⟩ := htPos2 n, hProd5 D₀ y₀ t₀ C n, hkLe3 n, reduction_framework_holds D₀ y₀ t₀ C n, inverse_height_statement_holds n
  obtain ⟨c, hc⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ hAux)) ^ c₃ := .of_dist_le2 <| show encodedChartWitness _ from by
    repeat first | exact encodedChartWitness.const _ | exact encodedChartWitness.id2 | apply encodedChartWitness.add | apply encodedChartWitness.mul | apply encodedChartWitness.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, exceptionRateNNReal, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) exceptionRateNNReal
  obtain ⟨-, hK6, -, k1_2⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, k1_2, -, k2⟩ := k1_2 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have hXAddTwoLeTotal : X + 2 ≤ X + Y + k + 2 := by omega
  have ten_pow_eight_le_T : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := denomBound_mono a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (mul_inv_cancel2 a.1), mul_one]
  obtain ⟨boundWitness, -, hWitnessSpec⟩ := k2 B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) hAux
  obtain ⟨x', cartanForm_map_one, complement_mul_add, hXAux⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ hAux) (fun _ => α * t 0 * α⁻¹)
    (reindexRat α (reindexRat ι y₀)) (by omega) (fun _ => ⟨boundWitness, denomBound_mono hWitnessSpec (by omega), by rw [← rationalAction_mul2 _ α, e, rationalAction_mul2, k1_2]⟩)
    (spreadGain_mono ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (spreadGain_mono hK6 (Nat.pow_le_pow_left hXAddTwoLeTotal _))) (by omega))
  exact p _ x' q (mono26 complement_mul_add ten_pow_eight_le_T (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, denomBound_mono a' (by omega)⟩, e⟩ (hXAux 0)
    (mono27 cartanForm_map_one ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))
section
variable (cn : ProjectiveThetaImageInvariance) (overflow_le_bucket_capacity : F.SpecialLieStructure) (tensor2 : ModelDimensionFormula) (nm : NumericalDomainBounds) (torsion_coset_definable_holds : SmallPointNearFixedLocus) (left_independent_input_proof : BoundedFixedPointRepresentatives) (dec : ModularFormTailDecay) (twisted_norm_sub_bounds : explicitLipschitzWeightedNorm) (selectByKeyOrder : PeakSectionApprox)
include cn overflow_le_bucket_capacity tensor2 nm torsion_coset_definable_holds left_independent_input_proof dec twisted_norm_sub_bounds selectByKeyOrder
theorem nonvanishing_at_translate_explicit_holds (gp : QuadraticFieldExtensionBound) (orbit_cover : BoundedRationalFrameApprox) : nonvanishingAtTranslateExplicit := nonvanishing_at_translate_of_neighborhood (nonvanishing_neighborhood_explicit_holds cn overflow_le_bucket_capacity tensor2 nm torsion_coset_definable_holds left_independent_input_proof dec twisted_norm_sub_bounds selectByKeyOrder) (approximating_translate_explicit_holds gp nm orbit_cover)
theorem combined_bound_explicit_holds (gp : QuadraticFieldExtensionBound) (orbit_cover : BoundedRationalFrameApprox) (hkLe3 : SmallFixedPointApprox) (reduction_framework_holds : CenterConfigurationExplicitStatement) : GaloisPointVanishingCriterion := combined_bound_of_neighborhood_translate (nonvanishing_neighborhood_explicit_holds cn overflow_le_bucket_capacity tensor2 nm torsion_coset_definable_holds left_independent_input_proof dec twisted_norm_sub_bounds selectByKeyOrder) (approximating_translate_explicit_holds gp nm orbit_cover) hkLe3 reduction_framework_holds
end
end PureShimura2.ModularFunctionBounds.V
