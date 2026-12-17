/- Reading edition
Defines rings of polynomially bounded and holomorphic functions, proves closure
properties, arithmetic action laws, automorphy under powers and products, and
Poincaré-series construction of bounded automorphic forms.
-/

import P.PureShimura.H.HermitianDomainChartGeometry
import P.SpecialSubvarieties.P.PoincareSeriesLimitRecovery
import P.SpecialSubvarieties.M.MeanDeterminantOfPositiveForms
import P.SpecialSubvarieties.F.FiniteIndexClosedSetTransfer

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.HasLocalProductExpansion
open Matrix Complex Set Filter Topology HermitianTransfer.B HermitianTransfer.FrameTransport
open PureShimura2.EntrywiseAnalyticAt (domainActionMatrix Control)
open Siegel4.HasPermutationExpansion
open Siegel4.FiniteIndexZilberPink (closed_iff2)
open PureShimura2.EntrywiseAnalyticAt (blockMinGram)
variable {D : Datum2} {x y : Vec2 D.n ℝ} {f f' : Vec2 D.n ℝ → ℂ} {Γ : Subgroup (IntGL D.n)} {k : ℕ}

def polynomialGrowthSubring {n : ℕ} (S : Set (Vec2 n ℝ)) (K : Type) [NormedField K] : Subring (Vec2 n ℝ → K) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), ∀ y ∈ S, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k}
  one_mem' := ⟨1, 0, fun _ _ => by simp⟩
  zero_mem' := ⟨0, 0, fun _ _ => by simp⟩
  neg_mem' := fun ⟨C, k, h⟩ => ⟨C, k, fun y u => (norm_neg _).trans_le (h y u)⟩
  mul_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨C * C', k + k', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, h⟩ ⟨C', k', h'⟩ => ⟨|C| + |C'|, k + k', fun y u => by
    have q : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ q (k.le_add_right k')) (by positivity) (abs_nonneg _)))
      ((h' y u).trans (mul_le_mul (le_abs_self C') (pow_le_pow_right₀ q (k'.le_add_left k)) (by positivity)
        (abs_nonneg _))))⟩
section
variable {n : ℕ} {S : Set (Vec2 n ℝ)} {K a b a' : Type} [NormedField K]
theorem const_mem_growth (z : K) : (fun _ => z) ∈ polynomialGrowthSubring S K := ⟨‖z‖, 0, fun _ _ => by simp⟩
theorem adjustedPlaceLogSum {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∑ i ∈ s, g i y) ∈ R := Finset.sum_fn s g ▸ R.sum_mem h
theorem prod_mem_subring {A ι : Type} {R : Subring (A → K)} {s : Finset ι} {g : ι → A → K} (h : ∀ i ∈ s, g i ∈ R) :
    (fun y => ∏ i ∈ s, g i y) ∈ R := Finset.prod_fn s g ▸ R.prod_mem h
def HeightFiniteness (S : Set (Vec2 n ℝ)) (A : Vec2 n ℝ → Matrix a b K) : Prop := ∀ i j, (fun y => A y i j) ∈ polynomialGrowthSubring S K
theorem HeightFiniteness.c (A : Matrix a b K) : HeightFiniteness S fun _ => A := fun _ _ => const_mem_growth _
theorem HeightFiniteness.mul [Fintype b] {A : Vec2 n ℝ → Matrix a b K} {B : Vec2 n ℝ → Matrix b a' K} (h : HeightFiniteness S A) (h' : HeightFiniteness S B) :
    HeightFiniteness S fun y => A y * B y := fun i j => adjustedPlaceLogSum fun l _ => mul_mem (h i l) (h' l j)
theorem HeightFiniteness.ratio_scalar_descends {A B : Vec2 n ℝ → Matrix a b K} (h : HeightFiniteness S A) (z : K) (h' : HeightFiniteness S B) : HeightFiniteness S fun y => A y + z • B y :=
  fun i j => add_mem (h i j) (mul_mem (const_mem_growth z) (h' i j))
theorem HeightFiniteness.ad (L : LieLattice2 n) {v : Vec2 n ℝ → Vec2 n K} (h : ∀ y i, ‖v y i‖ ≤ ‖y i‖) : HeightFiniteness S fun y => ad L K (v y) := fun i j => by
  simp only [PureShimura2.ad, Matrix.sum_apply]
  exact adjustedPlaceLogSum fun l _ => mul_mem ⟨1, 1, fun y _ => (h y l).trans ((norm_le_pi_norm y l).trans (by simp))⟩ (const_mem_growth _)
end
theorem isHolomorphicAtIdentity_inv (h : D.IsHolomorphicAtIdentity f) (h0 : ∀ y ∈ D.X, f y ≠ 0) : D.IsHolomorphicAtIdentity f⁻¹ :=
  let ⟨φ, a, b⟩ := h
  ⟨φ⁻¹, a.inv (forall_mem_image.2 fun y u => b y u ▸ h0 y u), fun y u => congrArg Inv.inv (b y u)⟩
def holomorphic (D : Datum2) : Subring (Vec2 D.n ℝ → ℂ) where
  carrier := {f | D.IsHolomorphicAtIdentity f}
  one_mem' := ⟨1, differentiableOn_const _, fun _ _ => rfl⟩
  zero_mem' := ⟨0, differentiableOn_const _, fun _ _ => rfl⟩
  neg_mem' := fun ⟨φ, a, b⟩ => ⟨-φ, a.neg, fun y u => congrArg Neg.neg (b y u)⟩
  mul_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ * ψ, a.mul a', fun y u => congrArg₂ (· * ·) (b y u) (b' y u)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ => ⟨φ + ψ, a.add a', fun y u => congrArg₂ (· + ·) (b y u) (b' y u)⟩
def hFinMod (D : Datum2) : Subring (Vec2 D.n ℝ → ℂ) := holomorphic D ⊓ polynomialGrowthSubring D.X ℂ
theorem const_mem_holomorphic_growth (z : ℂ) : (fun _ => z) ∈ hFinMod D := ⟨⟨fun _ => z, differentiableOn_const _, fun _ _ => rfl⟩, const_mem_growth z⟩
theorem eval_poly_mem_holomorphic_growth {κ : Type} {θ : Vec2 D.n ℝ → κ → ℂ} (h : ∀ i, (fun y => θ y i) ∈ hFinMod D) (P : MvPolynomial κ ℂ) :
    (fun y => MvPolynomial.eval (θ y) P) ∈ hFinMod D := by
  simp only [MvPolynomial.eval_eq]
  exact adjustedPlaceLogSum fun _ _ => mul_mem (const_mem_holomorphic_growth _) (prod_mem_subring fun i _ => pow_mem (h i) _)
theorem arithmeticAction_mul_apply {n : ℕ} (γ δ : IntGL n) (y) : act2 (γ * δ) y = act2 γ (act2 δ y) :=
  (congrArg (· *ᵥ y) (cast_integral_matrix_mul γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem arithmeticAction_one_apply {n : ℕ} (y) : act2 (1 : IntGL n) y = y := (congrArg (· *ᵥ y) cast_integral_matrix_one).trans (one_mulVec y)
theorem arithmetic_action_inv_apply2 {n : ℕ} (γ : IntGL n) (y) : act2 γ⁻¹ (act2 γ y) = y := by rw [← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply]
theorem isAut_unipotent_real (lv : F.CanonicalHeights2) {M : ℕ} {γ : IntGL D.n} (h : γ ∈ D.level2 M) : IsAut2 D.L D.y₀ γ := (((lv D M).1 γ).1 h).1
theorem arithmeticAction_mem_of_terms (lv : F.CanonicalHeights2) {M : ℕ} {γ : IntGL D.n} (h : γ ∈ D.level2 M) (u : y ∈ D.X) : act2 γ y ∈ D.X :=
  (isAut_unipotent_real lv h).2.le ⟨y, u, rfl⟩
theorem mem_level_one_of_isAut (lv : F.CanonicalHeights2) {γ : IntGL D.n} (h : IsAut2 D.L D.y₀ γ) : γ ∈ D.level2 1 :=
  ((lv D 1).1 γ).2 ⟨h, fun _ _ => one_dvd _⟩
theorem orbit_eq_saturation {n : ℕ} {Γ : Subgroup (IntGL n)} {W : Set (Vec2 n ℝ)} : orbitSet Γ W = W ↔ ∀ γ ∈ Γ, ∀ x ∈ W, act2 γ x ∈ W :=
  ⟨fun e γ u x v => e.le ⟨γ, u, x, v, rfl⟩, fun h => Subset.antisymm (fun _ ⟨γ, u, x, v, e⟩ => e ▸ h γ u x v)
    fun x v => ⟨1, one_mem _, x, v, (arithmeticAction_one_apply x).symm⟩⟩
theorem comp_aut_mem_holomorphic_growth (ho : HolomorphicFunctionAxioms) {γ : IntGL D.n} (a : IsAut2 D.L D.y₀ γ) (h : f ∈ hFinMod D) : (fun y => f (act2 γ y)) ∈ hFinMod D := by
  obtain ⟨C, k, b⟩ := h.2
  obtain ⟨B, hBPos, hB⟩ := (hgZero2 ℝ γ).mulVecLin.toContinuousLinearMap.bound
  refine ⟨((ho D).2.1 f h.1).2.2 γ a, |C| * (1 + B) ^ k, k, fun y u => (b _ (a.2.le ⟨y, u, rfl⟩)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  have : ‖act2 γ y‖ ≤ B * ‖y‖ := hB y
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg _)

theorem spliceComm (fr : LocalStructureStatement) {γ : IntGL D.n} (a : IsAut2 D.L D.y₀ γ) (u : y ∈ D.X) :
    ‖D.idx5 (domainActionMatrix D γ) y‖ ^ 2 * blockMinGram D (act2 γ y) = blockMinGram D y ∧ ∀ g, D.idx5 (g * domainActionMatrix D γ) y = D.idx5 g (act2 γ y) * D.idx5 (domainActionMatrix D γ) y := by
  obtain ⟨B, _, d, c, c0, -, ⟨E, e⟩, h⟩ := fr D
  obtain ⟨f, -, -, g1, hAtY, -⟩ := h y u
  obtain ⟨-, -, -, g2, hAtImage, k⟩ := h _ (a.2.le ⟨y, u, rfl⟩)
  obtain ⟨w, -, hWidthBound, periodVector3⟩ := (k _ (frame_of_aut a f)).2
  replace hWidthBound : hgZero2 ℂ γ * parameterFiber D B y = parameterFiber D B (act2 γ y) * w := hWidthBound
  replace e : ∀ F : Matrix (Fin D.n) (Fin (complexDimension2 D.L D.y₀)) ℂ, d F = (E * F).det := e
  clear h k
  rw [(hAtY (domainActionMatrix D γ)).symm.trans periodVector3]
  refine ⟨mul_left_cancel₀ c0.ne' (by rw [← g1, ← killing_form_invariant a, hWidthBound, HermitianTransfer.FrameTransport.blockMinGram, g2, mul_left_comm]), fun g => ?_⟩
  rw [← hAtY, ← hAtImage, e, e, ← det_mul]
  exact congrArg det (show E * (g * hgZero2 ℂ γ * parameterFiber D B y) = E * (g * parameterFiber D B (act2 γ y)) * w by
    simp only [Matrix.mul_assoc, hWidthBound])
theorem discriminant_estimates_le_bound : GrowthBoundImplication := fun lv cone fr D => by
  obtain ⟨-, -, -, -, C, c, c1, -⟩ := cone D
  refine ⟨⟨C, c, fun y u => (c1 y u).2.2.2.1.trans_eq (mul_right_comm _ _ _)⟩, fun Γ le =>
    ⟨fun γ _ u => arithmeticAction_mem_of_terms lv (le γ.2) u, fun y _ => arithmeticAction_one_apply y, fun γ δ y u => ⟨arithmeticAction_mul_apply _ _ y,
    (congrArg (D.idx5 · y) (cast_integral_matrix_mul γ.1 δ.1)).trans ((spliceComm fr (isAut_unipotent_real lv (le δ.2)) u).2 _)⟩, fun γ y u => ?_,
    fun y u => ⟨Real.sqrt_pos.2 (c1 y u).1, le_add_of_nonneg_right (norm_nonneg y)⟩, ⟨1 + C, 2, two_pos, fun y u => ?_⟩, ?_⟩⟩
  · rw [← (spliceComm fr (isAut_unipotent_real lv (le γ.2)) u).1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  · rw [Real.sq_sqrt (c1 y u).1.le, mul_add, mul_one, mul_comm]
    exact add_le_add (c1 y u).2.1 (c1 y u).2.2.1
  clear c1
  have a : HeightFiniteness D.X (ad D.L ℝ) := HeightFiniteness.ad D.L fun _ _ => le_rfl
  have t := (HeightFiniteness.c 1).ratio_scalar_descends 2 (a.mul a)
  obtain ⟨B, k, hB⟩ := adjustedPlaceLogSum (s := Finset.univ) fun i _ => add_mem ((HeightFiniteness.c (-killingMatrix2 D.L ℝ)).mul t i i)
    (t.mul (HeightFiniteness.c (-(killingMatrix2 D.L ℝ)⁻¹)) i i)
  have b : ∀ y ∈ D.X, ∀ i, D.twistedKillingForm y i i ≤ |B| * (1 + ‖y‖) ^ k ∧ (D.twistedKillingForm y)⁻¹ i i ≤ |B| * (1 + ‖y‖) ^ k := fun y u i => by
    have p : (D.twistedKillingForm y).PosDef := (point2 u).2
    have e : (D.twistedKillingForm y)⁻¹ = (1 + (2 : ℝ) • (ad D.L ℝ y * ad D.L ℝ y)) * -(killingMatrix2 D.L ℝ)⁻¹ := inv_eq_left_inv (by
      have := (point2 u).1
      rw [Datum2.twistedKillingForm, mul_assoc, neg_mul_neg, nonsing_inv_mul_cancel_left _ _ (killing_det_ne_zero D.mem).isUnit, two_smul, two_smul]
      linear_combination (norm := noncomm_ring) 4 * ad D.L ℝ y * this)
    have q := (le_abs_self _).trans ((hB y u).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))
    simp only [Pi.add_apply, ← e, neg_mul] at q
    rw [← sq] at q
    have r := (Finset.single_le_sum (fun l _ => (add_pos p.diag_pos p.inv.diag_pos).le) (Finset.mem_univ i)).trans q
    exact ⟨by linarith [p.inv.diag_pos (i := i)], by linarith [p.diag_pos (i := i)]⟩
  have r : ∀ γ : Γ, 0 ≤ ∑ p : Fin D.n × Fin D.n, |(γ.1.1 p.1 p.2 : ℝ)| := fun γ => by positivity
  obtain ⟨m, hm⟩ := summable_inv_pow_of_poly_bound (fun (γ : Γ) (p : Fin D.n × Fin D.n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) _ 1 1
    (fun γ => le_add_of_nonneg_right (r γ)) fun γ p => by
      linarith [Finset.single_le_sum (f := fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ p)]
  refine ⟨k * m, _, hm.mul_left ((1 + Fintype.card (Fin D.n × Fin D.n) * (2 * |B|)) ^ m), fun γ y u => ?_⟩
  have hGamma := isAut_unipotent_real lv (le γ.2)
  have u' := arithmeticAction_mem_of_terms lv (le γ.2) u
  have e : (hgZero2 ℝ γ.1)ᵀ * (D.twistedKillingForm (act2 γ.1 y) * hgZero2 ℝ γ.1) = D.twistedKillingForm y := by
    have := cast_matrix_intertwines_ad (R := ℝ) hGamma y
    conv_rhs => rw [Datum2.twistedKillingForm, ← cast_matrix_preserves_killing hGamma]
    simp only [Datum2.twistedKillingForm, sq, neg_mul, mul_neg, mul_assoc, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm]
    rw [← mul_assoc (hgZero2 ℝ γ.1), this, mul_assoc, this]
    rfl
  have p1 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg y))
  have p2 := one_le_pow₀ (n := k) (le_add_of_nonneg_right (norm_nonneg (act2 γ.1 y)))
  have hStep16 := r γ
  have hEntrySumLe := Finset.sum_le_card_nsmul Finset.univ (fun p : Fin D.n × Fin D.n => |(γ.1.1 p.1 p.2 : ℝ)|)
    (2 * |B| * ((1 + ‖y‖) ^ k * (1 + ‖act2 γ.1 y‖) ^ k)) fun p _ => by
      have c := abs_le_inv_diag_add (Q := D.twistedKillingForm (act2 γ.1 y)) (point2 u').2 (hgZero2 ℝ γ.1 *ᵥ Pi.single p.2 1) p.1
      rw [mulVec_mulVec, ← vecMul_transpose (hgZero2 ℝ γ.1), ← dotProduct_mulVec, mulVec_mulVec, e, single_dotProduct,
        one_mul, mulVec_single_one, col_apply, vecMul_transpose, mulVec_single_one] at c
      refine c.trans ((add_le_add (b _ u' _).2 (b _ u _).1).trans ?_)
      nlinarith [mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p1) (zero_le_one.trans p2)),
        mul_nonneg (abs_nonneg B) (mul_nonneg (sub_nonneg.2 p2) (zero_le_one.trans p1))]
  rw [Finset.card_univ, nsmul_eq_mul] at hEntrySumLe
  rw [pow_mul, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  rw [inv_pow, mul_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [one_le_mul_of_one_le_of_one_le p1 p2]

theorem mem_of_bounded_weight (nu : NumericalBounds) (h : D.IsHolomorphicAtIdentity f) (b : Control D k f) : f ∈ hFinMod D := by
  obtain ⟨C, n, hν⟩ := (nu D).1
  obtain ⟨B, b⟩ := b
  refine ⟨h, 1 + B * C ^ k, n * k, fun x v => ?_⟩
  have first_index_card_le_two_pow_T := one_le_pow₀ (n := n * k) (le_add_of_nonneg_right (norm_nonneg x))
  have hCPos : 0 < C := pos_of_mul_pos_left (pos_of_mul_pos_left (one_pos.trans_le (hν x v)) (by positivity)) (norm_nonneg _)
  have hNormSqLe := (le_mul_of_one_le_right (sq_nonneg ‖f x‖) (one_le_pow₀ (n := k) (hν x v))).trans (le_of_eq_of_le
    (by rw [mul_pow, mul_pow, ← pow_mul]; ring) (mul_le_mul_of_nonneg_right (b x v)
      (show 0 ≤ C ^ k * (1 + ‖x‖) ^ (n * k) by positivity)))
  nlinarith [sq_nonneg (‖f x‖ - 1), norm_nonneg (f x)]
theorem isLinearApproach_iff_bounded : Control D k f ↔ ∃ B : ℝ, ∀ y ∈ D.X, ‖f y‖ * √(blockMinGram D y) ^ k ≤ B := by
  have e : ∀ y, ‖f y‖ ^ 2 * blockMinGram D y ^ k = (‖f y‖ * √(blockMinGram D y) ^ k) ^ 2 := fun y => by
    rw [mul_pow, pow_right_comm, Real.sq_sqrt (show 0 ≤ blockMinGram D y from norm_nonneg _)]
  simp only [Control, e]
  exact ⟨fun ⟨B, h⟩ => ⟨√B, fun y u => Real.le_sqrt_of_sq_le (h y u)⟩,
    fun ⟨B, h⟩ => ⟨B ^ 2, fun y u => pow_le_pow_left₀ (by positivity) (h y u) 2⟩⟩
theorem const_mem_forms (z : ℂ) : (fun _ => z) ∈ adjugateTracePairing D Γ := ⟨0, (const_mem_holomorphic_growth z).1, fun _ _ _ _ => by simp, ‖z‖ ^ 2, fun _ _ => by simp⟩
theorem mul_mem_forms2 (h : f ∈ adjugateTracePairing D Γ) (h' : f' ∈ adjugateTracePairing D Γ) : f * f' ∈ adjugateTracePairing D Γ := by
  obtain ⟨k, a, b, C, c⟩ := h
  obtain ⟨k', a', b', C', c'⟩ := h'
  refine ⟨k + k', (holomorphic D).mul_mem a a', fun γ u y v => by rw [Pi.mul_apply, b γ u y v, b' γ u y v, Pi.mul_apply]; ring,
    C * C', fun y v => ?_⟩
  have : 0 ≤ blockMinGram D y := norm_nonneg _
  rw [Pi.mul_apply, norm_mul, mul_pow, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (c y v) (c' y v) (by positivity) (le_trans (by positivity) (c y v))
theorem map_filter_compl (ch : PeriodCoordinateTopology) (hx : x ∈ D.X) {T : Set (Vec2 D.n ℝ)} (hT : T.Finite) :
    T ⊆ D.X → ∃ f ∈ hFinMod D, f x ≠ 0 ∧ ∀ y ∈ T, y ≠ x → f y = 0 := fun s => by
  classical
  obtain ⟨-, b, -, -, ψ, -, c⟩ := ch D
  obtain ⟨B, hB⟩ := b.exists_norm_le
  have : ∀ y ∈ T, ∃ f ∈ hFinMod D, f x ≠ 0 ∧ (y ≠ x → f y = 0) := fun y u => by
    by_cases e : y = x
    · exact ⟨1, one_mem _, one_ne_zero, fun n => absurd e n⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 fun z : D.co D.y₀ x = D.co D.y₀ y => e (by rw [← c y (s u), ← z, c x hx])
    exact ⟨_, (hFinMod D).sub_mem (x := fun z => D.co D.y₀ z i) ⟨⟨_, (differentiable_apply i).differentiableOn, fun _ _ => rfl⟩, B, 0,
      fun z v => by simpa using (norm_le_pi_norm _ i).trans (hB _ ⟨z, v, rfl⟩)⟩ (const_mem_holomorphic_growth (D.co D.y₀ y i)),
      sub_ne_zero.2 hi, fun _ => sub_self _⟩
  choose! g g1 g2 hComp10 using this
  exact ⟨_, prod_mem_subring (s := hT.toFinset) fun y u => g1 y (hT.mem_toFinset.1 u),
    Finset.prod_ne_zero_iff.2 fun y u => g2 y (hT.mem_toFinset.1 u),
    fun y u n => Finset.prod_eq_zero (hT.mem_toFinset.2 u) (hComp10 y u n)⟩
theorem curve_point_gives_solution (lv : F.CanonicalHeights2) (ho : HolomorphicFunctionAxioms) (nu : NumericalBounds) (le : Γ ≤ D.level2 1) (h : f ∈ hFinMod D) : ∀ᶠ k in atTop, tensorEval D Γ k f ∈ D.polynomialGrowthFunctions ∧
    AutomorphyHypothesis D Γ k (tensorEval D Γ k f) ∧ Control D k (tensorEval D Γ k f) ∧
      ∀ y ∈ D.X, Summable fun γ : Γ => f (act2 γ.1 y) / D.idx5 (domainActionMatrix D γ.1) y ^ k := by
  have K := (nu D).2 Γ le
  obtain ⟨C, n, hν⟩ := (nu D).1
  filter_upwards [K.boundedStepPoints h.2, K.twistedKillingForm h.2] with k k2 hLower8
  have m : ∀ R : ℝ, ∃ u : Γ → ℝ, Summable u ∧ ∀ γ, ∀ y ∈ D.X, 1 + ‖y‖ ≤ R →
      ‖f (act2 γ.1 y) / D.idx5 (domainActionMatrix D γ.1) y ^ k‖ ≤ u γ := fun R => by
    obtain ⟨w, hWidthBound, periodVector3⟩ := hLower8 R
    refine ⟨_, hWidthBound.mul_right (√(C * R ^ n) ^ k), fun γ y t r => ?_⟩
    have hOneLeSqrtProd : 1 ≤ √(blockMinGram D y) * √(C * R ^ n) := by
      rw [← Real.sqrt_mul (show 0 ≤ blockMinGram D y from norm_nonneg _), Real.one_le_sqrt, ← mul_assoc, mul_comm (blockMinGram D y)]
      exact (hν y t).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r n)
        (pos_of_mul_pos_left (one_pos.trans_le (hν y t)) (by positivity)).le)
    refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) hOneLeSqrtProd)).trans ?_
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (periodVector3 γ y t r) (by positivity)
  exact ⟨mem_of_bounded_weight nu ((ho D).2.2 Γ _ (fun γ => (holomorphic D).mul_mem (comp_aut_mem_holomorphic_growth ho (isAut_unipotent_real lv (le γ.2)) h).1
    (isHolomorphicAtIdentity_inv ((holomorphic D).pow_mem ((ho D).1 (domainActionMatrix D γ.1)) k) fun y t => pow_ne_zero _ (K.automorphyFactor_ne_zero γ t))) m) (isLinearApproach_iff_bounded.2 k2),
    fun γ v y t => K.extendedGroupLaw k ⟨γ, v⟩ t, isLinearApproach_iff_bounded.2 k2, fun y t => (m _).elim fun u a =>
      a.1.of_norm_bounded fun γ => a.2 γ y t le_rfl⟩
theorem poincare_series_properties : PoincareSeriesImplication := fun lv ch ho nu D Γ le => ⟨fun _ h => curve_point_gives_solution lv ho nu le h, fun p hp => by
  have K := (nu D).2 Γ le
  obtain ⟨Q, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := map_filter_compl ch hp ((K.fin hp).image fun γ : Γ => act2 γ.1 p) (forall_mem_image.2 fun γ _ => K.mem γ p hp)
  obtain ⟨e, c, e0, c0, l⟩ := K.ultralimitFiltration hp
  exact ⟨Q, cartanForm_map_one, e, e0, fun h u => ⟨(hFinMod D).mul_mem u cartanForm_map_one, fun h0 => (l _ ((hFinMod D).mul_mem u cartanForm_map_one).2 fun γ a b =>
    mul_eq_zero_of_right _ (theta_structure_properties _ ⟨γ, a, rfl⟩ b)).eventually_ne (mul_ne_zero c0 (mul_ne_zero h0 complement_mul_add))⟩⟩⟩
theorem closed_iff_and_separation : ClosedSetReduction := fun lv ch ho nu D Γ le => by
  have K := (nu D).2 Γ le
  have s : adjugateTracePairing D Γ ⊆ D.polynomialGrowthFunctions := fun f ⟨_, a, _, b⟩ => mem_of_bounded_weight nu a b
  refine ⟨s, fun W => ⟨fun ⟨T, t, e⟩ => ⟨⟨T, t.trans s, e⟩, orbit_eq_saturation.2 fun γ u x v => e.ge ⟨K.mem ⟨γ, u⟩ x (e.le v).1,
    fun f b => (t b).elim fun k c => by rw [c.2.1 γ u x (e.le v).1, (e.le v).2 f b, mul_zero]⟩⟩, fun ⟨h, e⟩ =>
      closed_iff2.2 ⟨(closed_iff2.1 h).1, fun x u z => ?_⟩⟩, fun y hy T t1 t2 n => ?_⟩
  · obtain ⟨f, b1, b2, first_index_card_le_two_pow_T⟩ := (closed_iff2.1 h).2 x u z
    obtain ⟨Q, -, d, d0, q⟩ := (poincare_series_properties lv ch ho nu D Γ le).2 x u
    obtain ⟨m, m1, hMulBound⟩ := (((q f b1).2 b2).and ((tendsto_id.const_mul_atTop' d0).eventually
      (curve_point_gives_solution lv ho nu le (q f b1).1))).exists
    exact ⟨_, ⟨_, hMulBound.1.1, hMulBound.2.1, hMulBound.2.2.1⟩, m1, fun y t => (tsum_congr fun γ : Γ => div_eq_zero_iff.2
      (.inl (mul_eq_zero_of_left (first_index_card_le_two_pow_T _ (orbit_eq_saturation.1 e γ.1 γ.2 y t)) _))).trans tsum_zero⟩
  have : ∀ t ∈ T, ∃ f ∈ adjugateTracePairing D Γ, f y ≠ 0 ∧ f t = 0 := fun t u => by
    have ht := t1 u
    have F := ((K.fin hy).image fun γ : Γ => act2 γ.1 y).union ((K.fin ht).image fun γ : Γ => act2 γ.1 t)
    have F' := union_subset (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(blockMinGram D y) ≤ √(blockMinGram D (act2 γ.1 y))}) => K.mem γ y hy)
      (forall_mem_image.2 fun γ (_ : γ ∈ {γ : Γ | √(blockMinGram D t) ≤ √(blockMinGram D (act2 γ.1 t))}) => K.mem γ t ht)
    obtain ⟨P, p1, p2, hStep16⟩ := map_filter_compl ch hy F F'
    obtain ⟨Q, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := map_filter_compl ch ht F F'
    obtain ⟨d, c, d0, c0, l⟩ := K.ultralimitFiltration hy
    obtain ⟨e, c', e0, hCSpec, l'⟩ := K.ultralimitFiltration ht
    have n1 : ∀ γ : Γ, act2 γ.1 t ≠ y := fun γ z => n ⟨γ.1, γ.2, t, u, z.symm⟩
    have i := tendsto_id.const_mul_atTop' d0
    have i' := tendsto_id.const_mul_atTop' e0
    have a := (((l' Q cartanForm_map_one.2 fun γ a => theta_structure_properties _ (.inr ⟨γ, a, rfl⟩)).comp i).mul
      ((l P p1.2 fun γ a => hStep16 _ (.inl ⟨γ, a, rfl⟩)).comp i')).sub
      (((l' P p1.2 fun γ a _ => hStep16 _ (.inr ⟨γ, a, rfl⟩) (n1 γ)).comp i).mul
      ((l Q cartanForm_map_one.2 fun γ a _ => theta_structure_properties _ (.inl ⟨γ, a, rfl⟩) fun z => n1 γ⁻¹ (z ▸ arithmetic_action_inv_apply2 γ.1 y)).comp i'))
    rw [hStep16 t (.inr ⟨1, (congrArg (fun z => √(blockMinGram D z)) (arithmeticAction_one_apply t)).ge, arithmeticAction_one_apply t⟩) (arithmeticAction_one_apply t ▸ n1 1 :), mul_zero,
      zero_mul, sub_zero] at a
    obtain ⟨m, m1, ⟨a1, a2, a3, -⟩, b1, b2, first_index_card_le_two_pow_T, -⟩ := ((a.eventually_ne (mul_ne_zero (mul_ne_zero hCSpec complement_mul_add)
      (mul_ne_zero c0 p2))).and ((i.comp i').eventually ((curve_point_gives_solution lv ho nu le p1).and (curve_point_gives_solution lv ho nu le cartanForm_map_one)))).exists
    simp only [Function.comp, id, mul_left_comm e] at m1 a1 a2 a3 b1 b2 first_index_card_le_two_pow_T
    obtain ⟨A, a3⟩ := isLinearApproach_iff_bounded.1 a3
    obtain ⟨B, first_index_card_le_two_pow_T⟩ := isLinearApproach_iff_bounded.1 first_index_card_le_two_pow_T
    generalize d * (e * m) = k at *
    refine ⟨fun z => tensorEval D Γ k Q t * tensorEval D Γ k P z - tensorEval D Γ k P t * tensorEval D Γ k Q z, ⟨k, (holomorphic D).sub_mem
      ((holomorphic D).mul_mem (const_mem_holomorphic_growth _).1 a1.1) ((holomorphic D).mul_mem (const_mem_holomorphic_growth _).1 b1.1), fun γ v z w => by
        simp only [a2 γ v z w, b2 γ v z w]; ring, isLinearApproach_iff_bounded.2 ⟨‖tensorEval D Γ k Q t‖ * A + ‖tensorEval D Γ k P t‖ * B, fun z w => ?_⟩⟩, m1,
      sub_eq_zero.2 (mul_comm _ _)⟩
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans ?_
    rw [norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (a3 z w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (first_index_card_le_two_pow_T z w) (norm_nonneg _))
  clear t1 n
  induction T, t2 using Set.Finite.induction_on with
  | empty => exact ⟨_, const_mem_forms 1, one_ne_zero, nofun⟩
  | insert _ _ ih =>
    obtain ⟨⟨f, a, b, c⟩, h⟩ := forall_mem_insert.1 this
    obtain ⟨f', a', b', c'⟩ := ih h
    exact ⟨_, mul_mem_forms2 a a', mul_ne_zero b b', forall_mem_insert.2 ⟨mul_eq_zero_of_left c _,
      fun t u => mul_eq_zero_of_right _ (c' t u)⟩⟩
theorem pow_automorphy (h : AutomorphyHypothesis D Γ k f) (n : ℕ) : AutomorphyHypothesis D Γ (n * k) (f ^ n) := fun γ u y v => by
  rw [Pi.pow_apply, h γ u y v, Pi.pow_apply]
  ring
theorem hPrimeCase : ClosedCriterionImplication := fun lv hLevel D M κ _ θ 𝒯 _ _ b W => by
  obtain ⟨s, c, -⟩ := hLevel D (D.level2 M) fun _ u => mem_level_one_of_isAut lv (isAut_unipotent_real lv u)
  obtain ⟨k, hFullMem, hFullSpec⟩ := b.full
  refine ⟨fun ⟨T, t, e⟩ => ⟨⟨T, fun f u => ?_, e⟩, orbit_eq_saturation.2 fun γ u x v => e.ge ⟨arithmeticAction_mem_of_terms lv u (e.le v).1, fun f z => ?_⟩⟩,
    fun h => closed_iff2.2 ⟨(closed_iff2.1 h.1).1, fun x u z => ?_⟩⟩
  · obtain ⟨j, P, p, -, rfl⟩ := t u
    exact ((hFullSpec j _).2 ⟨P, p, fun _ _ => rfl⟩).1
  · obtain ⟨j, P, p, -, rfl⟩ := t z
    exact (((hFullSpec j _).2 ⟨P, p, fun _ _ => rfl⟩).2 γ u x (e.le v).1).trans (mul_eq_zero_of_right _ ((e.le v).2 _ z))
  · obtain ⟨f, f1, f2, hFAtZ⟩ := (closed_iff2.1 ((c W).2 h)).2 x u z
    obtain ⟨j, -, l, -⟩ := id f1
    obtain ⟨P, p, e⟩ := (hFullSpec j (f ^ k)).1 ⟨(hFinMod D).pow_mem (s f1) k, pow_automorphy l k⟩
    exact ⟨_, ⟨j, P, p, fun _ => trivial, rfl⟩, (e x u).symm.trans_ne (pow_ne_zero k f2), fun y v =>
      (e y ((closed_iff2.1 h.1).1 v)).symm.trans ((pow_eq_zero_iff hFullMem.ne').2 (hFAtZ y v))⟩

theorem left_supplement_of_base : AnalyticClosedComparisonImplication := fun lv fr ho D Γ le W => by
  obtain ⟨B, T, d, c, c0, hFrameAux, ⟨E, e⟩, h⟩ := fr D
  have complexDimension2 : ∀ (F : Matrix (Fin D.n) (Fin (PureShimura2.complexDimension2 D.L D.y₀)) ℂ) (u : SquareMatrix (PureShimura2.complexDimension2 D.L D.y₀) ℂ), d (F * u :) = d F * u.det := fun F u =>
    (e _).trans (((congrArg det (Matrix.mul_assoc E F u).symm).trans (det_mul _ _)).trans (congrArg (· * _) (e F).symm))
  have up : ∀ f k, IsForm2 D.L D.y₀ Γ k f → (fun y => f (parameterFiber D B y)) ∈ adjugateTracePairing D Γ ∧ ∀ y ∈ D.X, f (parameterFiber D B y) = 0 ↔
      ∀ F, IsAdaptedFrame2 D.L D.y₀ y F → f F = 0 := fun f k a => by
    obtain ⟨C, hC⟩ := a.bdd
    refine ⟨⟨k, ⟨_, a.holo.differentiableOn.comp (f := fun ξ i j => (D.e2 ξ * of B) i j) (fun ξ _ =>
      ((entrywiseAnalytic_e2 ξ).mul (HermitianTransfer.AnalyticFrames.EntrywiseAnalyticAt.const _)).stack.differentiableAt.differentiableWithinAt)
      (forall_mem_image.2 fun y u => ⟨y, (h y u).1⟩), fun _ _ => rfl⟩, fun γ v y u => ?_, C / c ^ k, fun y u => ?_⟩,
      fun y u => ⟨fun z F b => ?_, fun z => z _ (h y u).1⟩⟩
    · have u' := arithmeticAction_mem_of_terms lv (le v) u
      obtain ⟨w, w0, hWidthBound, periodVector3⟩ := ((h _ u').2.2.2.2.2 _ (frame_of_aut (isAut_unipotent_real lv (le v)) (h y u).1)).2
      exact (a.wt _ _ (h _ u').1 w w0).symm.trans ((mul_comm _ _).trans (congrArg₂ (· ^ k * ·)
        (periodVector3.symm.trans ((h y u).2.2.2.2.1 _)) ((congrArg f hWidthBound.symm).trans (a.inv γ v y _ (h y u).1))))
    · rw [le_div_iff₀ (by positivity), mul_assoc, ← mul_pow, mul_comm _ c, ← (h y u).2.2.2.1]
      exact hC y _ (h y u).1
    · obtain ⟨w, w0, hWidthBound, -⟩ := ((h y u).2.2.2.2.2 F b).2
      exact (congrArg f hWidthBound).trans ((mul_eq_zero_iff_right (pow_ne_zero k w0)).1 ((a.wt _ _ (h y u).1 w w0).trans z))
  have hExistsPullback : ∀ f ∈ adjugateTracePairing D Γ, ∃ f' k, IsForm2 D.L D.y₀ Γ k f' ∧ ∀ y ∈ D.X, f y = 0 ↔ f' (parameterFiber D B y) = 0 := by
    rintro f ⟨k, a, l, C, hC⟩
    obtain ⟨φ, p1, p2⟩ := ((ho D).2.1 f a).2.1
    have v : ∀ y F, IsAdaptedFrame2 D.L D.y₀ y F → φ (T F) = f y ∧ d F ≠ 0 := fun y F b =>
      have := (h y b.1).2.2.2.2.2 F b
      ⟨(congrArg φ this.1).trans (p2 y b.1).symm, this.2.elim fun _ w => w.2.2.trans_ne w.1⟩
    refine ⟨fun F => φ (T F) / d F ^ k, k, ⟨fun F ⟨y, b⟩ => (((p1 _ ⟨y, b.1, ((h y b.1).2.2.2.2.2 F b).1.symm⟩).comp
      ((hFrameAux F).2 (v y F b).2)).div ((hFrameAux F).1.pow k) (pow_ne_zero _ (v y F b).2)).analyticWithinAt, fun y F b u u0 => ?_,
      fun γ t y F b => ?_, C * c ^ k, fun y F b => ?_⟩, fun y u => ?_⟩
    · rw [(v y _ (mul_right3 b u0)).1, (v y F b).1, complexDimension2, mul_pow, ← div_div, div_mul_cancel₀ _ (pow_ne_zero _ u0)]
      rfl
    · obtain ⟨w, -, hWidthBound, periodVector3⟩ := ((h y b.1).2.2.2.2.2 F b).2
      obtain ⟨a1, a2⟩ := v _ _ (frame_of_aut (isAut_unipotent_real lv (le t)) b)
      have a3 : d (hgZero2 ℂ γ * of F :) = D.idx5 (domainActionMatrix D γ) y * d F :=
        (congrArg d ((congrArg (hgZero2 ℂ γ * ·) hWidthBound).trans (Matrix.mul_assoc _ _ w).symm)).trans
          ((complexDimension2 _ w).trans (congrArg₂ (· * ·) ((h y b.1).2.2.2.2.1 _) periodVector3.symm))
      rw [a3] at a2
      rw [a1, a3, (v y F b).1, l γ t y b.1, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (left_ne_zero_of_mul a2))]
    · obtain ⟨w, w0, hWidthBound, periodVector3⟩ := ((h y b.1).2.2.2.2.2 F b).2
      have := norm_pos_iff.2 w0
      have g : ‖((of F)ᴴ * killingMatrix2 D.L ℂ * of F).det‖ = ‖w.det‖ ^ 2 * (c * EntrywiseAnalyticAt.blockMinGram D y) :=
        (congrArg (fun G : Matrix (Fin D.n) (Fin (PureShimura2.complexDimension2 D.L D.y₀)) ℂ => ‖(Gᴴ * killingMatrix2 D.L ℂ * G).det‖) hWidthBound).trans
          ((HermitianTransfer.FrameTransport.blockMinGram (parameterFiber D B y) w).trans (congrArg (‖w.det‖ ^ 2 * ·) (h y b.1).2.2.2.1))
      have e2 : (‖w.det‖ ^ 2) ^ k = (‖w.det‖ ^ k) ^ 2 := pow_right_comm _ _ _
      show ‖φ (T F) / d F ^ k‖ ^ 2 * ‖((of F)ᴴ * killingMatrix2 D.L ℂ * of F).det‖ ^ k ≤ _
      rw [(v y F b).1, g, periodVector3, norm_div, norm_pow]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (hC y b.1) (by positivity))
      rw [mul_pow, mul_pow, div_pow, e2, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    · simp only [(v y _ (h y u).1).1, div_eq_zero_iff, pow_ne_zero k (v y _ (h y u).1).2, or_false]
  refine ⟨fun ⟨S, s, e⟩ => ⟨(fun f y => f (parameterFiber D B y)) '' S, forall_mem_image.2 fun f u => (s f u).elim fun k a =>
    (up f k a).1, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩, fun ⟨S, s, e⟩ => ?_⟩
  · rw [forall_mem_image]
    exact forall₂_congr fun f v => (s f v).elim fun k a => ((up f k a).2 y u).symm
  · choose! g k g1 g2 using hExistsPullback
    refine ⟨g '' S, forall_mem_image.2 fun f u => ⟨_, g1 f (s u)⟩, e.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩
    rw [forall_mem_image]
    exact forall₂_congr fun f v => (g2 f (s v) y u).trans ((up _ _ (g1 f (s v))).2 y u)

end PureShimura2.HasLocalProductExpansion
