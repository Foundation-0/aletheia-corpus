/- Reading edition
Develops multiplicativity of specialization maps and place norms, chooses unit triples
controlling a derivative determinant, and combines logarithmic inequalities into a local
height estimate at each place.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Arithmetic.P.PairHeightTransferPreliminaries
import P.Vojta.J.JacobianUnitCoordinateCover

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights Real

section Value
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

private theorem val_zero2 : z.val 0 = 0 := by
  rw [LiftedPairHeightBounds.val_eq_phi_of_mem23 z z.A.zero_mem]
  exact map_zero z.φ

private theorem val_one2 : z.val 1 = 1 := by
  rw [LiftedPairHeightBounds.val_eq_phi_of_mem23 z z.A.one_mem]
  exact map_one z.φ

private theorem val_add_of_mem4 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [LiftedPairHeightBounds.val_eq_phi_of_mem23 z ha, LiftedPairHeightBounds.val_eq_phi_of_mem23 z hc, LiftedPairHeightBounds.val_eq_phi_of_mem23 z (z.A.add_mem ha hc)]
  exact map_add z.φ ⟨a, ha⟩ ⟨c, hc⟩

private theorem val_neg2 {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [LiftedPairHeightBounds.val_eq_phi_of_mem23 z ha, LiftedPairHeightBounds.val_eq_phi_of_mem23 z (z.A.neg_mem ha)]
  exact map_neg z.φ ⟨a, ha⟩

private theorem val_prod {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    z.val (∏ i, f i) = ∏ i, z.val (f i) := by
  have h1 : ((∏ i, (⟨f i, hf i⟩ : z.A) : z.A) : K) = ∏ i, f i := by simp
  rw [← h1, LiftedPairHeightBounds.val_eq_phi_of_mem23 z (SetLike.coe_mem _), Subtype.coe_eta, map_prod]
  exact Finset.prod_congr rfl fun i _ => (LiftedPairHeightBounds.val_eq_phi_of_mem23 z (hf i)).symm

private theorem val_mul_inv {a : K} (ha : a ∈ z.A) (hai : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a * z.val a⁻¹ = 1 := by
  rw [← LiftedPairHeightBounds.val_mul_of_mem z ha hai, mul_inv_cancel₀ h0, val_one2]

end Value

section Norms
variable (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F)
include hL

private theorem norm_one2 : w.norm 1 = 1 := by
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hL F).1 w 1 1).2.2.2.1).1 h)
  have h := ((hL F).1 w 1 1).1
  rw [one_mul] at h
  exact mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)

private theorem norm_mul2 (x y : F) : w.norm (x * y) = w.norm x * w.norm y := ((hL F).1 w x y).1

private theorem norm_neg2 (x : F) : w.norm (-x) = w.norm x := by
  have h1 : w.norm (-1) * w.norm (-1) = 1 := by
    rw [← norm_mul2 hL, neg_mul_neg, one_mul, norm_one2 hL]
  have h0 : 0 ≤ w.norm (-1) := ((hL F).1 w (-1) 0).2.2.1
  have hm : w.norm (-1) = 1 := by nlinarith
  rw [neg_eq_neg_one_mul, norm_mul2 hL, hm, one_mul]

private theorem norm_prod2 {ι : Type} [Fintype ι] (f : ι → F) : w.norm (∏ i, f i) = ∏ i, w.norm (f i) := by
  let φ : F →* ℝ := { toFun := w.norm, map_one' := norm_one2 hL w, map_mul' := norm_mul2 hL w }
  exact map_prod φ f Finset.univ

private theorem bound_mono_of_dvd {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨m, hm⟩ := h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
  have he : N' = N * ⟨m, hm0⟩ := PNat.eq hm
  rw [he, ((hL F).2.1 w N ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w N 1).1) ((hL F).2.1 w ⟨m, hm0⟩ 1).1

private theorem bound_pow (N : ℕ+) (k : ℕ) : w.bound (N ^ k) = w.bound N ^ k := by
  induction k with
  | zero =>
    have h := ((hL F).2.1 w 1 1).2.1
    have h1 : 1 ≤ w.bound 1 := ((hL F).2.1 w 1 1).1
    rw [mul_one] at h
    rw [pow_zero, pow_zero]
    nlinarith
  | succ k ih => rw [pow_succ, ((hL F).2.1 w _ N).2.1, ih, pow_succ]

private theorem norm_one_add_small (h2 : w.bound 2 = 1) {y : F} (hy : w.norm y < 1) : w.norm (1 + y) = 1 := by
  have hu : ∀ a c : F, w.norm (a + c) ≤ max (w.norm a) (w.norm c) := fun a c => by
    have h := ((hL F).1 w a c).2.2.2.2
    rwa [h2, one_mul] at h
  refine le_antisymm ((hu 1 y).trans (by rw [norm_one2 hL]; exact max_le le_rfl hy.le)) ?_
  have h := hu (1 + y) (-y)
  rw [add_neg_cancel_right, norm_one2 hL, norm_neg2 hL] at h
  rcases le_max_iff.1 h with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 hy)

end Norms

private theorem factorial_pow_dvd (g k : ℕ) : g.factorial ^ k ∣ (k * g).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (mul_dvd_mul_right ih _).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem log_le_pos_log {x : ℝ} : log x ≤ log⁺ x := by
  rw [posLog_apply]
  exact le_max_right _ _

private theorem local_term_bounds {F ι : Type} [Field F] [NumberField F] (hL : ProductFormulaProperties) (w : IndexSet F) (u : ι → F) :
    0 ≤ nonUnitLogNorm w u ∧ nonUnitLogNorm w u ≤ w.logNorm2 := by
  have h0 : 0 ≤ w.logNorm2 := ((hL F).2.1 w 1 1).2.2.1
  unfold nonUnitLogNorm
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_rfl, h0⟩

private def unitTriple {K : Type} [Field K] (x : K) : Fin 3 → K := ![1, 1, -(x⁻¹ ^ 2)]

private def toIndependentFamily2 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) :
    IndependentParameterField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

private theorem inverse_triple_small {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) (l : Fin P.n) (c : Fin 3) :
    AlgOfSize2 (G g) (P.x ∘ T) (P.x (T l))⁻¹ ∧ AlgOfSize2 (G^[2] g) (P.x ∘ T) (ChartHeightSupport.unitTriple2 (P.x (T l)) c) ∧
      AlgOfSize2 (G^[3] g) (P.x ∘ T) (ChartHeightSupport.unitTriple2 (P.x (T l)) c)⁻¹ := by
  let E := toIndependentFamily2 P T hP.2.1
  have hτ : AlgOfSize2 g E.y (P.x (T l)) := hP.2.2.1 (T l)
  have hA := hS.1 E g _ _ hτ hτ
  have hinv : AlgOfSize2 (G g) E.y (P.x (T l))⁻¹ := hA.2.2.2.1
  have h1 : AlgOfSize2 (G g) E.y (1 : P.K) := by
    have h := hA.2.2.2.2.2 1 (by simp [Nat.one_le_two_pow])
    rw [Int.cast_one] at h
    exact h
  have hgLeG : g ≤ G g := (hG.lowerTail g).le
  have hIterTwo : G^[2] g = G (G g) := rfl
  have hIterThree : G^[3] g = G (G (G g)) := rfl
  have hu : AlgOfSize2 (G^[2] g) E.y (ChartHeightSupport.unitTriple2 (P.x (T l)) c) := by
    rw [hIterTwo]
    have ha := (hS.1 E (G g) _ _ h1 (LiftedPairHeightBounds.alg_of_size_mono2 hgLeG hτ)).1
    have hb := (hS.1 E (G g) _ _ h1 hinv).1
    have hc := LiftedPairHeightBounds.alg_of_size_mono2 (hgLeG.trans (hG.lowerTail (G g)).le) hτ
    fin_cases c
    · exact hc
    · exact ha
    · exact hb
  refine ⟨hinv, hu, ?_⟩
  rw [hIterThree]
  exact (hS.1 E (G^[2] g) _ _ hu hu).2.2.2.1

private theorem exists_unit_choice (hL : ProductFormulaProperties) {K F : Type} [Field K] [Field F] [NumberField F]
    (z : RationalPoint2 K F) (w : IndexSet F) (h2 : w.bound 2 = 1) {x : K} (hx : x ∈ z.A) (hxi : x⁻¹ ∈ z.A) (hx0 : x ≠ 0) :
    ∃ c : Fin 3, w.norm (z.val (ChartHeightSupport.unitTriple2 x c)) = 1 ∧ unitTriple x c ∈ z.A ∧
      0 < w.norm (z.val (unitTriple x c)) ∧ -log (w.norm (z.val (unitTriple x c))) ≤ 2 * log⁺ (w.norm (z.val x)) := by
  have hNormOne : w.norm (z.val 1) = 1 := by rw [val_one2, norm_one2 hL]
  have hPosLogNonneg : 0 ≤ log⁺ (w.norm (z.val x)) := posLog_nonneg
  have hn : w.norm (z.val x) * w.norm (z.val x⁻¹) = 1 := by
    rw [← norm_mul2 hL, val_mul_inv z hx hxi hx0, norm_one2 hL]
  rcases lt_trichotomy (w.norm (z.val x)) 1 with h | h | h
  · refine ⟨1, ?_, z.A.one_mem, by rw [show unitTriple x 1 = 1 from rfl, hNormOne]; norm_num, ?_⟩
    · change w.norm (z.val (1 + x)) = 1
      rw [val_add_of_mem4 z z.A.one_mem hx, val_one2]
      exact norm_one_add_small hL w h2 h
    · rw [show unitTriple x 1 = 1 from rfl, hNormOne, log_one]; linarith
  · refine ⟨0, h, z.A.one_mem, by rw [show unitTriple x 0 = 1 from rfl, hNormOne]; norm_num, ?_⟩
    rw [show unitTriple x 0 = 1 from rfl, hNormOne, log_one]; linarith
  · have hpos : 0 < w.norm (z.val x) := zero_lt_one.trans h
    have hi : w.norm (z.val x⁻¹) = (w.norm (z.val x))⁻¹ := eq_inv_of_mul_eq_one_right hn
    have hNormInvLt : w.norm (z.val x⁻¹) < 1 := by rw [hi]; exact inv_lt_one_of_one_lt₀ h
    have hf : unitTriple x 2 = -(x⁻¹ * x⁻¹) := by simp [unitTriple, sq]
    have hNormSq : w.norm (z.val (unitTriple x 2)) = (w.norm (z.val x))⁻¹ * (w.norm (z.val x))⁻¹ := by
      rw [hf, val_neg2 z (z.A.mul_mem hxi hxi), norm_neg2 hL, LiftedPairHeightBounds.val_mul_of_mem z hxi hxi, norm_mul2 hL, hi]
    refine ⟨2, ?_, by rw [hf]; exact z.A.neg_mem (z.A.mul_mem hxi hxi), by rw [hNormSq]; positivity, ?_⟩
    · change w.norm (z.val (1 + x⁻¹)) = 1
      rw [val_add_of_mem4 z z.A.one_mem hxi, val_one2]
      exact norm_one_add_small hL w h2 hNormInvLt
    · rw [hNormSq, log_mul (inv_ne_zero hpos.ne') (inv_ne_zero hpos.ne'), log_inv]
      have := log_le_pos_log (x := w.norm (z.val x))
      linarith

private theorem det_product_formula {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T)
    (c : Fin P.n → Fin 3) : P.logJacobian2 (fun l => ChartHeightSupport.unitTriple2 (P.x (T l)) (c l)) =
      ∏ l, unitTriple (P.x (T l)) (c l) * (ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))⁻¹ := by
  rw [Pair.logJacobian2, ← Matrix.det_diagonal]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  rw [ChartHeightSupport.derivation_unitTriple, hD i j]
  split_ifs with h
  · subst h; simp [unitTriple, div_eq_mul_inv]
  · simp

private theorem exists_unit_family (hL : ProductFormulaProperties) {G : ℕ → ℕ} (hG : Good G) (hS : Size2.BoxEstimates G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : PairBounded2 g P T) (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) {F : Type} [Field F]
    [NumberField F] (z : RationalPoint2 P.K F) (hz : ContainsAlgebraicElementsOfSize (G^[3] g) (P.x ∘ T) z) (w : IndexSet F) (h2 : w.bound 2 = 1) :
    ∃ u : Fin P.n → P.K, IsFrame2 (G^[2] g) P T u ∧ (∀ l, w.norm (z.val (u l)) = 1) ∧
      0 < w.norm (z.val (P.logJacobian2 u)) ∧
        -log (w.norm (z.val (P.logJacobian2 u))) ≤ 2 * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := by
  have hgLeIterThree : g ≤ G^[3] g := hG.le_growth_iterate 3 g
  have hGLeIterThree : G g ≤ G^[3] g := hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl
  have hIterTwoLeThree : G^[2] g ≤ G^[3] g := hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hxMem : ∀ l, P.x (T l) ∈ z.A := fun l => hz _ (LiftedPairHeightBounds.alg_of_size_mono2 hgLeIterThree (hP.2.2.1 (T l)))
  have hxInvMem : ∀ l, (P.x (T l))⁻¹ ∈ z.A := fun l =>
    hz _ (LiftedPairHeightBounds.alg_of_size_mono2 hGLeIterThree (inverse_triple_small hG hS hP l 0).1)
  choose c hc using fun l => exists_unit_choice hL z w h2 (hxMem l) (hxInvMem l) (P.x_ne (T l))
  have hInverseSmall := fun l => inverse_triple_small hG hS hP l (c l)
  have hTripleMem : ∀ l, ChartHeightSupport.unitTriple2 (P.x (T l)) (c l) ∈ z.A := fun l =>
    hz _ (LiftedPairHeightBounds.alg_of_size_mono2 hIterTwoLeThree (hInverseSmall l).2.1)
  have hTripleInvMem : ∀ l, (ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))⁻¹ ∈ z.A := fun l => hz _ (hInverseSmall l).2.2
  have hNormZero : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
  have hu0 : ∀ l, ChartHeightSupport.unitTriple2 (P.x (T l)) (c l) ≠ 0 := fun l h0 => by
    have h := (hc l).1
    rw [h0, val_zero2, hNormZero] at h
    exact zero_ne_one h
  have hfA : ∀ l, unitTriple (P.x (T l)) (c l) * (ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))⁻¹ ∈ z.A :=
    fun l => z.A.mul_mem (hc l).2.1 (hTripleInvMem l)
  have hnorm : w.norm (z.val (P.logJacobian2 fun l => ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))) =
      ∏ l, w.norm (z.val (unitTriple (P.x (T l)) (c l))) := by
    rw [det_product_formula hD c, val_prod z _ hfA, norm_prod2 hL]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [LiftedPairHeightBounds.val_mul_of_mem z (hc l).2.1 (hTripleInvMem l), norm_mul2 hL]
    have hinv : w.norm (z.val (ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))) *
        w.norm (z.val (ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))⁻¹) = 1 := by
      rw [← norm_mul2 hL, val_mul_inv z (hTripleMem l) (hTripleInvMem l) (hu0 l), norm_one2 hL]
    rw [(hc l).1, one_mul] at hinv
    rw [hinv, mul_one]
  have hpos : 0 < w.norm (z.val (P.logJacobian2 fun l => ChartHeightSupport.unitTriple2 (P.x (T l)) (c l))) := by
    rw [hnorm]
    exact Finset.prod_pos fun l _ => (hc l).2.2.1
  refine ⟨fun l => ChartHeightSupport.unitTriple2 (P.x (T l)) (c l), ⟨fun l => (hInverseSmall l).2.1, fun h0 => ?_⟩, fun l => (hc l).1,
    hpos, ?_⟩
  · rw [h0, val_zero2, hNormZero] at hpos
    exact lt_irrefl _ hpos
  · rw [hnorm, log_prod fun l _ => ((hc l).2.2.1).ne', ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => (hc l).2.2.2

private theorem neg_log_le_of_lower {β j B₀ B c Q : ℝ} (e : ℕ) (hB₀ : 0 < B₀) (h : 1 ≤ B₀ * (β * j ^ e))
    (hc : e * c + log B₀ ≤ log B + Q) : -log β ≤ e * (log j - c) + log B + Q := by
  have hpos : 0 < B₀ * (β * j ^ e) := zero_lt_one.trans_le h
  have hm : β * j ^ e ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have h0 := log_nonneg h
  rw [log_mul hB₀.ne' hm, log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [mul_sub]
  linarith

private theorem neg_log_le_trivial {β j B Q : ℝ} (e : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (h : 1 ≤ β * j ^ e) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hm : β * j ^ e ≠ 0 := (zero_lt_one.trans_le h).ne'
  have h0 := log_nonneg h
  rw [log_mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), log_pow] at h0
  rw [sub_zero]
  linarith

private theorem neg_log_le_combined {β j j₀ B Λ S Q : ℝ} (e L : ℕ) (hB : 0 ≤ log B) (hQ : 0 ≤ Q) (hjPos5 : 0 < j₀)
    (h₀ : -log j₀ ≤ 2 * S) (h : exp (L * Λ) * j₀ ≤ j) (hLogLe65 : log⁺ β⁻¹ + 2 * e * S ≤ e * L * Λ) :
    -log β ≤ e * (log j - 0) + log B + Q := by
  have hl := log_le_log (mul_pos (exp_pos _) hjPos5) h
  rw [log_mul (exp_pos _).ne' hjPos5.ne', log_exp] at hl
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h1 : (e : ℝ) * (L * Λ + log j₀) ≤ e * log j := mul_le_mul_of_nonneg_left hl he
  have h2 : (e : ℝ) * (-log j₀) ≤ e * (2 * S) := mul_le_mul_of_nonneg_left h₀ he
  have h3 : -log β ≤ log⁺ β⁻¹ := by
    rw [← log_inv]
    exact log_le_pos_log
  rw [sub_zero]
  nlinarith

theorem local_height_estimate : LocalUnitHeightStep := by
  intro hL G G' hG hS hBaseCase hR g P T e s t b hreg F _ _ z w hz ht
  obtain ⟨hP, hD, hs, he, htS, hbSize, hBaseCoordNeZero, hLogHeightLe⟩ := hreg
  have hGFirst := hG.1
  have hg : 1 ≤ g := by obtain ⟨j, -⟩ := P.proper; have := j.pos; have := hP.1; omega
  have hgLeIterTwo : g ≤ G^[2] g := hGFirst.le_growth_iterate 2 g
  have hGTwo : g + 1 ≤ G^[2] g := by have := hGFirst.add_le_iterate 2 g; omega
  have hIter3 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hGG' : G g ≤ G' g := hG.le (i := 1) le_rfl (by norm_num)
  have h3 : G^[3] g ≤ G' g := hG.le le_rfl (by norm_num)
  have hmul : (e + 1) * G (G^[2] g) ≤ G' g := by
    have h1 : e + 1 ≤ G^[3] g := by have := hGFirst.add_le_iterate 3 g; omega
    exact hG.le (hGFirst.val_prod_le_add h1 hIter3.le) (by norm_num)
  have hB1 : ∀ N : ℕ+, 1 ≤ w.bound N := fun N => ((hL F).2.1 w N 1).1
  have hBoundMono : ∀ {N N' : ℕ+}, (N : ℕ) ∣ N' → log (w.bound N) ≤ log (w.bound N') := fun h =>
    log_le_log (zero_lt_one.trans_le (hB1 _)) (bound_mono_of_dvd hL w h)
  have hLogMono : log (w.bound (factorialPNat (G g))) ≤ log (w.bound (factorialPNat (G' g))) :=
    hBoundMono (Nat.factorial_dvd_factorial hGG')
  have hLogMonoIter : log (w.bound (factorialPNat (G g))) ≤ log (w.bound (factorialPNat (G (G^[2] g)))) :=
    hBoundMono (Nat.factorial_dvd_factorial (hGFirst.1 hgLeIterTwo))
  have hNB : (e + 1) * log (w.bound (factorialPNat (G (G^[2] g)))) ≤ log (w.bound (factorialPNat (G' g))) := by
    have h := hBoundMono (N := factorialPNat (G (G^[2] g)) ^ (e + 1)) (N' := factorialPNat (G' g))
      (by rw [PNat.pow_coe]
          exact (factorial_pow_dvd (G (G^[2] g)) (e + 1)).trans (Nat.factorial_dvd_factorial hmul))
    rw [bound_pow hL, log_pow] at h
    push_cast at h
    exact h
  have hLogBoundNonneg : 0 ≤ log (w.bound (factorialPNat (G' g))) := log_nonneg (hB1 _)
  have hS0 : 0 ≤ ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have hQ : 0 ≤ (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    div_nonneg (add_nonneg posLog_nonneg (mul_nonneg (by positivity) hS0)) (by positivity)
  obtain ⟨uBase, i₀, hsA, hCoordBound, hA⟩ := hBaseCase g P T s 1 e t (fun _ => b) hP hD hs hg he htS (fun _ => hbSize) ⟨0, hBaseCoordNeZero⟩
    (fun O hO hc => by obtain ⟨u, -, hu⟩ := hLogHeightLe O hO hc; exact ⟨u, 0, hu⟩) F z w
    (fun f hf => hz f (LiftedPairHeightBounds.alg_of_size_mono2 hGG' hf)) (fun j => (ht j).trans (hB1 _))
  have hfin : (e : ℝ) * nonUnitLogNorm w (z.val ∘ uBase) + log (w.bound (factorialPNat (G g))) ≤
      log (w.bound (factorialPNat (G' g))) +
        (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) →
      ∃ u, IsFrame2 (G' g) P T u ∧ -log (w.norm (z.val b)) ≤
        e * (log (w.norm (z.val (P.logJacobian2 u))) - nonUnitLogNorm w (z.val ∘ u)) + log (w.bound (factorialPNat (G' g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1) :=
    fun hc => ⟨uBase, ⟨fun l => LiftedPairHeightBounds.alg_of_size_mono2 hGG' (hsA l), hCoordBound⟩,
      neg_log_le_of_lower e (zero_lt_one.trans_le (hB1 _)) hA hc⟩
  have hΛ := local_term_bounds hL w (z.val ∘ uBase)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  cases w with
  | inl v =>
    apply hfin
    have h0 : nonUnitLogNorm (Sum.inl v : IndexSet F) (z.val ∘ uBase) = 0 := by simp [nonUnitLogNorm, IndexSet.logNorm2]
    rw [h0]
    linarith
  | inr v =>
    by_cases hN : IndexSet.bound (.inr v) (factorialPNat (G (G^[2] g))) = 1
    ·
      have h2 : IndexSet.bound (.inr v) 2 = 1 := by
        refine le_antisymm ((bound_mono_of_dvd hL _ ?_).trans hN.le) (hB1 2)
        show 2 ∣ (G (G^[2] g)).factorial
        exact Nat.dvd_factorial two_pos (by have := hGFirst.lowerTail (G^[2] g); omega)
      obtain ⟨u₀, hF₀, hU₀, hJ₀, hu0Prop⟩ := exists_unit_family hL hGFirst hS hP hD z
        (fun f hf => hz f (LiftedPairHeightBounds.alg_of_size_mono2 h3 hf)) (.inr v) h2
      have hRegular : isUnitStepSetup (G^[2] g) P T e t b := ⟨LiftedPairHeightBounds.pair_bounded_mono hgLeIterTwo hP, hD, hs.trans hgLeIterTwo,
        he.trans hgLeIterTwo, fun j => LiftedPairHeightBounds.alg_of_size_mono2 hgLeIterTwo (htS j), LiftedPairHeightBounds.alg_of_size_mono2 hgLeIterTwo hbSize, hBaseCoordNeZero, hLogHeightLe⟩
      obtain ⟨u', hF', hU', hUPrimeProp⟩ := hR (G^[2] g) (g + 1) P T e s t b u₀ trivial hGTwo hRegular hF₀ F z v
        (fun f hf => hz f (LiftedPairHeightBounds.alg_of_size_mono2 (hIter3.le.trans h3) hf)) hN (fun j => ht j) hU₀
      have hc' : nonUnitLogNorm (Sum.inr v : IndexSet F) (z.val ∘ u') = 0 := by
        unfold nonUnitLogNorm
        rw [if_neg]
        rintro ⟨i, hi⟩
        exact hi (hU' i)
      have hFramePrime : IsFrame2 (G' g) P T u' :=
        ⟨fun l => LiftedPairHeightBounds.alg_of_size_mono2 (hIter3.le.trans h3) (hF'.1 l), hF'.2⟩
      rcases hUPrimeProp with h1 | h1
      · exact ⟨u', hFramePrime, by rw [hc']; exact neg_log_le_trivial e hLogBoundNonneg hQ h1⟩
      · by_cases hLogLe65 : log⁺ (IndexSet.norm (.inr v) (z.val b))⁻¹ +
            2 * e * ∑ l, log⁺ (IndexSet.norm (.inr v) (z.val (P.x (T l)))) ≤
              e * ((g + 1 : ℕ) : ℝ) * IndexSet.logNorm2 (.inr v)
        · exact ⟨u', hFramePrime, by rw [hc']; exact neg_log_le_combined e (g + 1) hLogBoundNonneg hQ hJ₀ hu0Prop h1 hLogLe65⟩
        ·
          apply hfin
          have hg0 : (0 : ℝ) < g + 1 := by positivity
          have hWeightBound : (e : ℝ) * IndexSet.logNorm2 (.inr v) ≤
              (log⁺ (IndexSet.norm (.inr v) (z.val b))⁻¹ +
                2 * e * ∑ l, log⁺ (IndexSet.norm (.inr v) (z.val (P.x (T l))))) / (g + 1) := by
            rw [le_div_iff₀ hg0]
            push_cast at hLogLe65
            nlinarith
          have hScaledUpper := mul_le_mul_of_nonneg_left hΛ.2 he0
          linarith
    ·
      apply hfin
      have hNormBound := ((hL F).2.1 (.inr v) (factorialPNat (G (G^[2] g))) 1).2.2.2 hN
      have hScaledUpper := mul_le_mul_of_nonneg_left (hΛ.2.trans hNormBound) he0
      push_cast at hNB
      nlinarith

end ArithmeticCore.ProofSteps
