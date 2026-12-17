/- Reading edition
Bounds local heights via unit triples chosen at each finite place, a determinant product
formula for log Jacobians and elementary logarithm inequalities, yielding a placewise
lower bound for the Jacobian value.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
import P.Vojta.J.JacobianUnitCoordinateCover

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7
open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps Real

section Value
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

private theorem val_zero2 : z.val 0 = 0 := by
  rw [LiftedPairHeightBounds.val_eq_phi_of_mem23 z z.A.zero_mem]
  exact map_zero z.φ

private theorem val_one2 : z.val 1 = 1 := by
  rw [LiftedPairHeightBounds.val_eq_phi_of_mem23 z z.A.one_mem]
  exact map_one z.φ

private theorem val_add_of_mem5 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [LiftedPairHeightBounds.val_eq_phi_of_mem23 z ha, LiftedPairHeightBounds.val_eq_phi_of_mem23 z hc, LiftedPairHeightBounds.val_eq_phi_of_mem23 z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem val_neg_of_mem {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [LiftedPairHeightBounds.val_eq_phi_of_mem23 z ha, LiftedPairHeightBounds.val_eq_phi_of_mem23 z (z.A.neg_mem ha)]
  exact map_neg z.φ ⟨a, ha⟩

private theorem val_prod_of_mem4 {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, LiftedPairHeightBounds.val_eq_phi_of_mem23 z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (LiftedPairHeightBounds.val_eq_phi_of_mem23 z (hf i)).symm

private theorem val_mul_val_inv_eq_one2 {a : K} (ha : a ∈ z.A) (hai : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a * z.val a⁻¹ = 1 := by
  rw [← LiftedPairHeightBounds.val_mul_of_mem z ha hai, mul_inv_cancel₀ h0, val_one2]

end Value

private theorem finite_place_one_add_eq_one_of_lt_one2 {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {y : F} (hy : v y < 1) :
    v (1 + y) = 1 := by
  refine le_antisymm ((FinitePlace.add_le v 1 y).trans (by rw [map_one]; exact max_le le_rfl hy.le)) ?_
  have h := FinitePlace.add_le v (1 + y) (-y)
  rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

private theorem log_le_pos_log {x : ℝ} : log x ≤ log⁺ x := by
  rw [posLog_apply]
  exact le_max_right _ _

private theorem non_unit_log_norm_bounds {F ι : Type} [Field F] [NumberField F] (hL : ProductFormulaProperties) (w : IndexSet F) (u : ι → F) :
    0 ≤ nonUnitLogNorm w u ∧ nonUnitLogNorm w u ≤ w.logNorm2 := by
  have h0 : 0 ≤ w.logNorm2 := ((hL F).2.1 w 1 1).2.2.1
  unfold nonUnitLogNorm
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_rfl, h0⟩

private def unitTripleDeriv {K : Type} [Field K] (x : K) : Fin 3 → K := ![1, 1, -(x⁻¹ ^ 2)]

private theorem alg_of_size_inv_unit_triple_and_inv {a : ℕ} {G : ℕ → ℕ} (hT : ShiftChainCondition a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : IsBoundedCoordinateBasis a P T) (hP : PairBounded2 g P T) (l : Fin P.n) (c : Fin 3) :
    AlgOfSize2 (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ AlgOfSize2 (G^[2] g) (P.x ∘ T) (ChartHeightSupport.unitTriple2 (P.x (T l)) c) ∧
      AlgOfSize2 (G^[3] g) (P.x ∘ T) (ChartHeightSupport.unitTriple2 (P.x (T l)) c)⁻¹ := by
  let E : IndependentParameterField := ⟨P.K, Fin P.n, P.x ∘ T, hF.1.1⟩
  have hτ : AlgOfSize2 g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hT.independence3 E g _ _ hτ hτ
  have hinv : AlgOfSize2 (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : AlgOfSize2 (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have hgLeG : g ≤ G g := hT.le_growth_iterate 1 g
  have hu : AlgOfSize2 (G^[2] g) E.y (ChartHeightSupport.unitTriple2 (P.x (T l)) c) := by
    have ha := (hT.independence3 E (G g) _ _ h1 (LiftedPairHeightBounds.alg_of_size_mono2 hgLeG hτ)).1
    have hb := (hT.independence3 E (G g) _ _ h1 hinv).1
    have hc := LiftedPairHeightBounds.alg_of_size_mono2 (hT.le_growth_iterate 2 g) hτ
    change AlgOfSize2 (G (G g)) E.y _
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  change AlgOfSize2 (G (G (G g))) E.y _
  exact (hT.independence3 E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem exists_unit_triple_with_log_deriv_bound {K F : Type} [Field K] [Field F] [NumberField F] (z : RationalPoint2 K F)
    (v : FinitePlace F) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, v (z.val (ChartHeightSupport.unitTriple2 x c)) = 1 ∧ unitTripleDeriv x c ∈ z.A ∧
      0 < v (z.val (unitTripleDeriv x c)) ∧ -log (v (z.val (unitTripleDeriv x c))) ≤ 2 * log⁺ (v (z.val x)) := by
  have hValOne : v (z.val 1) = 1 := by rw [val_one2, map_one]
  have hPosLogNonneg : 0 ≤ log⁺ (v (z.val x)) := posLog_nonneg
  have hn : v (z.val x) * v (z.val x⁻¹) = 1 := by
    rw [← map_mul, val_mul_val_inv_eq_one2 z hx hxi hx0, map_one]
  rcases lt_trichotomy (v (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show unitTripleDeriv x 1 = 1 from rfl, hValOne]; norm_num, ?_⟩
    · change v (z.val (1 + x)) = 1
      rw [val_add_of_mem5 z z.A.one_mem hx, val_one2]
      exact finite_place_one_add_eq_one_of_lt_one2 v h
    · rw [show unitTripleDeriv x 1 = 1 from rfl, hValOne, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show unitTripleDeriv x 0 = 1 from rfl, hValOne]; norm_num, ?_⟩
    rw [show unitTripleDeriv x 0 = 1 from rfl, hValOne, log_one]; linarith
  · have hpos : 0 < v (z.val x) := zero_lt_one.trans h
    have hi : v (z.val x⁻¹) = (v (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have hValInvLt : v (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : unitTripleDeriv x 2 = -(x⁻¹ * x⁻¹) := by simp [unitTripleDeriv, sq]
    have hValPowTwo : v (z.val (unitTripleDeriv x 2)) = (v (z.val x))⁻¹ * (v (z.val x))⁻¹ := by
      rw [hf, val_neg_of_mem z (z.A.mul_mem hxi hxi), map_neg_eq_map, LiftedPairHeightBounds.val_mul_of_mem z hxi hxi, map_mul, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [hValPowTwo]; positivity, ?_⟩
    · change v (z.val (1 + x⁻¹)) = 1
      rw [val_add_of_mem5 z z.A.one_mem hxi, val_one2]
      exact finite_place_one_add_eq_one_of_lt_one2 v hValInvLt
    · rw [hValPowTwo, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := log_le_pos_log (x := v (z.val x))
      linarith

private theorem log_jacobian_unit_triple_eq_prod {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T)
    (c : Fin P.n → Fin 3) : P.logJacobian2 (fun l => ChartHeightSupport.unitTriple2 (P.x (T l)) (c l)) =
      ∏ l, unitTripleDeriv (P.x (T l)) (c l) * (ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))⁻¹ := by
  rw [Pair.logJacobian2, ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  rw [ChartHeightSupport.derivation_unitTriple, hD i j]
  split_ifs with h
  · subst h; simp [unitTripleDeriv, div_eq_mul_inv]
  · simp

private theorem exists_unit_frame_log_jacobian_bound {a : ℕ} {G : ℕ → ℕ} (hT : ShiftChainCondition a G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hF : IsBoundedCoordinateBasis a P T) (hP : PairBounded2 g P T) (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T)
    {F : Type} [Field F] [NumberField F] (z : RationalPoint2 P.K F) (hz : ContainsAlgebraicElementsOfSize (G^[3] g) (P.x ∘ T) z)
    (v : FinitePlace F) :
    ∃ u : Fin P.n → P.K, IsFrame2 (G^[2] g) P T u ∧ (∀ l, v (z.val (u l)) = 1) ∧
      0 < v (z.val (P.logJacobian2 u)) ∧
        -log (v (z.val (P.logJacobian2 u))) ≤ 2 * ∑ l, log⁺ (v (z.val (P.x (T l)))) := by
  have hgLeIterThree : g ≤ G^[3] g := hT.le_growth_iterate 3 g
  have hGLeIterThree : G g ≤ G^[3] g := hT.iterate_mono_in_count (i := 1) (by norm_num) le_rfl
  have hG2LeG3 : G^[2] g ≤ G^[3] g := hT.iterate_mono_in_count (by norm_num) le_rfl
  have hxMem : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (LiftedPairHeightBounds.alg_of_size_mono2 hgLeIterThree (hP.2.2.1 (T l)))
  have hInvMem : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (LiftedPairHeightBounds.alg_of_size_mono2 hGLeIterThree (alg_of_size_inv_unit_triple_and_inv hT hF hP l 0).1)
  choose c hc using fun l => exists_unit_triple_with_log_deriv_bound z v (hxMem l) (hInvMem l) (P.x_ne (T l))
  have hInvTriple := fun l => alg_of_size_inv_unit_triple_and_inv hT hF hP l (c l)
  have hTripleMem : ∀ l, ChartHeightSupport.unitTriple2 (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (LiftedPairHeightBounds.alg_of_size_mono2 hG2LeG3 (hInvTriple l).2.1)
  have hTripleInvMem : ∀ l, (ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (hInvTriple l).2.2
  have hu0 : ∀ l, ChartHeightSupport.unitTriple2 (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, val_zero2, map_zero] at h
    exact zero_ne_one h
  have hfA : ∀ l, unitTripleDeriv (P.x (T l)) (c l) * (ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (hTripleInvMem l)
  have hnorm : v (z.val (P.logJacobian2 fun l => ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))) =
      ∏ l, v (z.val (unitTripleDeriv (P.x (T l)) (c l))) := by
    rw [log_jacobian_unit_triple_eq_prod hD c, val_prod_of_mem4 z _ hfA, map_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [LiftedPairHeightBounds.val_mul_of_mem z (hc l).2.1 (hTripleInvMem l), map_mul]
    have hinv : v (z.val (ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))) *
        v (z.val (ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← map_mul, val_mul_val_inv_eq_one2 z (hTripleMem l) (hTripleInvMem l) (hu0 l), map_one]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < v (z.val (P.logJacobian2 fun l => ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => ChartHeightSupport.unitTriple2 (P.x (T l)) (c l), ⟨fun l => (hInvTriple l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, val_zero2, map_zero] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem neg_log_le_of_scaled_lower_bound {β j B c Q : ℝ} (e : ℕ) (hB : 0 < B) (h : 1 ≤ B * (β * j ^ e))
    (hc : e * c ≤ e * log B + Q) : -log β ≤ e * (log j - c) + (e + 1) * log B + Q := by
  have hpos : 0 < B * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  linarith

private theorem neg_log_le_of_one_le_mul_pow {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  have h1 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  linarith

private theorem neg_log_le_of_exp_growth {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (hjPos5 : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (hLogLe65 : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + (e + 1) * log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) hjPos5) h
  rw [log_mul (exp_pos _).ne' hjPos5.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact log_le_pos_log
  have h4 : 0 ≤ ((e : ℝ) + 1) * log B := mul_nonneg (by positivity) hB
  rw [sub_zero]
  nlinarith

theorem local_log_jacobian_bound : LocalUnitHeightStep := by
  intro hL a G G' hG hLog hR g j s N E P T e r t b hF hreg hs' F _ _ z w hz ht
  obtain ⟨hP, hD, hr, he, htS, hUniform, hBaseCoordNeZero, hLogHeightDiv⟩ := hreg
  have hT := hG.1
  have hIterLeS2 : G^[j + 3] g ≤ s := (hG.iterate_growth_le_tower (i := j + 3) (L := j + 1) (by omega) g).trans hs'
  have hIterLeS : G^[j + 1] (G^[2] g) ≤ s := by rw [← Function.iterate_add_apply]; exact hIterLeS2
  have h3 : G^[3] g ≤ s := (hT.iterate_mono_in_count (by omega) le_rfl).trans hIterLeS2
  have h1 : G g ≤ s := (hT.iterate_mono_in_count (i := 1) (j := j + 3) (by omega) le_rfl).trans hIterLeS2
  have hB1 : 1 ≤ w.bound N := ((hL F).2.1 w N 1).1
  have hLogBoundNonneg : 0 ≤ log (w.bound N) := log_nonneg hB1
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hj0 : (0 : ℝ) < j + 1 := by positivity
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) hj0.le
  obtain ⟨hLogBound, i₀, hI0Prop, -, -, hA⟩ := hLog g s N E P T e r 1 t (fun _ => b) hF
    ⟨hP, hD, he, htS, fun _ => hUniform, ⟨0, hBaseCoordNeZero⟩, fun O hO hc => by
      obtain ⟨u, -, hu⟩ := hLogHeightDiv O hO hc
      exact ⟨u, 0, hu⟩⟩ h1 F z w hz ht
  have hfin : (e : ℝ) * nonUnitLogNorm w (z.val ∘ hLogBound) ≤ e * log (w.bound N) +
      (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) →
      ∃ u, IsFrame2 s P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u)) + (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1) :=
    fun hc => ⟨hLogBound, hI0Prop, neg_log_le_of_scaled_lower_bound e (zero_lt_one.trans_le hB1) hA hc⟩
  have hΛ := non_unit_log_norm_bounds hL w (z.val ∘ hLogBound)
  cases w with
  | inl v =>
    apply hfin
    have h0 : nonUnitLogNorm (Sum.inl v : IndexSet F) (z.val ∘ hLogBound) = 0 := by simp [nonUnitLogNorm, IndexSet.logNorm2]
    rw [h0, mul_zero]
    exact add_nonneg (mul_nonneg he0 hLogBoundNonneg) hQ
  | inr v =>
    by_cases hN : IndexSet.bound (.inr v) N = 1
    ·
      obtain ⟨u₀, hF₀, hU₀, hJ₀, hU0Bound⟩ := exists_unit_frame_log_jacobian_bound hT hF hP hD z
        (fun f hf => hz.generic2 f (LiftedPairHeightBounds.alg_of_size_mono2 h3 hf)) v
      have hg₁ : g ≤ G^[2] g := hT.le_growth_iterate 2 g
      have hRegular : isUnitStepSetup (G^[2] g) P T e t b := ⟨LiftedPairHeightBounds.pair_bounded_mono hg₁ hP, hD, hr.trans hg₁,
        he.trans hg₁, fun i => LiftedPairHeightBounds.alg_of_size_mono2 hg₁ (htS i), LiftedPairHeightBounds.alg_of_size_mono2 hg₁ hUniform, hBaseCoordNeZero, hLogHeightDiv⟩
      obtain ⟨u', hF', hU', hUBound⟩ := hR (G^[2] g) (j + 1) s N E P T e r t b u₀ hF hRegular hF₀ hIterLeS F z v hz hN
        (fun i => ht i) hU₀
      have hc' : nonUnitLogNorm (Sum.inr v : IndexSet F) (z.val ∘ u') = 0 := by
        unfold nonUnitLogNorm
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      rcases hUBound with h1 | h1
      · exact ⟨u', hF', by rw [hc']; exact neg_log_le_of_one_le_mul_pow e hLogBoundNonneg hQ h1⟩
      · by_cases hLogLe65 : log⁺ (IndexSet.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (IndexSet.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((j + 1 : ℕ) : ℝ) * IndexSet.logNorm2 (.inr v)
        · exact ⟨u', hF', by rw [hc']; exact neg_log_le_of_exp_growth e (j + 1) hLogBoundNonneg hQ hJ₀ hU0Bound h1 hLogLe65⟩
        ·
          apply hfin
          have hWeightBound : (e : ℝ) * IndexSet.logNorm2 (.inr v) ≤
              (log⁺ (IndexSet.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (IndexSet.norm (.inr v) (z.val (P.x (T l))))) / (j + 1) := by
            rw [le_div_iff₀ hj0]
            push_cast at hLogLe65
            nlinarith
          have hScaledUpper := mul_le_mul_of_nonneg_left hΛ.2 he0
          rw [hN, log_one, mul_zero]
          linarith
    ·
      apply hfin
      have hNormBound := ((hL F).2.1 (.inr v) N 1).2.2.2 hN
      have hScaledUpper := mul_le_mul_of_nonneg_left (hΛ.2.trans hNormBound) he0
      linarith

end ArithmeticCore.EffectiveTranscendence
