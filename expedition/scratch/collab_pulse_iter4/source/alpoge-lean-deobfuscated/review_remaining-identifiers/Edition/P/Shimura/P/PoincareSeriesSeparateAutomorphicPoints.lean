/- Reading edition
Builds growth-controlled spaces of automorphic functions, proves they are closed under
products and powers, and uses summable Poincaré series to produce modular forms separating
inequivalent frame points.
-/

import P.Shimura.F.FrameActionAndModularFormSpaces
import P.PureShimura.R.RationalSubspaceRealSpans
import P.SpecialSubvarieties.M.MeanDeterminantOfPositiveForms
import P.SpecialSubvarieties.A.AnalyticityFromSlicesAndDomainCharts
import P.Siegel.I.IntegralSymplecticMatrixLifting

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.productCoeff
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S Set Filter Topology
open MixedShimura2 (hIdem4 local_rules)
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ μ μ' : Vec2 n ℂ} {a b : SquareMatrix n ℝ} {s : Vec2 n ℂ} {B B' B₀ : Frame2 D μ₀} {g : SquareMatrix (complexDimension2 D μ₀) ℂ}
  {k k' k₀ : ℕ} {χ χ' χ₀ : Vec2 n ℚ} {f f' E : Frame2 D μ₀ → ℂ} {Γ : Subgroup (IntGL n)} {p p' : ℤ}

theorem exists_power_sum_cross_ne_zero {ι : Type} {x x' z z' : ι → ℂ} {X X' Z Z' : ℕ → ℂ} (hx : ∀ j, HasSum (fun i => x i ^ (j + 1)) (X j))
    (hx' : ∀ j, HasSum (fun i => x' i ^ (j + 1)) (X' j)) (hz : ∀ j, HasSum (fun i => z i ^ (j + 1)) (Z j))
    (hz' : ∀ j, HasSum (fun i => z' i ^ (j + 1)) (Z' j)) {i i' : ι} (h : ∀ t t', ‖z' t' * x t‖ < ‖x' i' * z i‖) :
    ∃ j, X' j * Z j - Z' j * X j ≠ 0 := by_contra fun c => by
  refine norm_pos_iff.1 ((norm_nonneg _).trans_lt (h i i')) (eq_zero_of_powerSums_eq_of_max (z := fun t : ι × ι => x' t.1 * z t.2) (z' := fun t : ι × ι => z' t.1 * x t.2)
    (by simpa only [zero_add, pow_one] using (hx' 0).summable.norm.mul_norm (hz 0).summable.norm)
    (by simpa only [zero_add, pow_one] using (hz' 0).summable.norm.mul_norm (hx 0).summable.norm) (fun j => ?_) (i', i) fun t => h _ _)
  simp only [mul_pow]
  rw [← tsum_mul_tsum_of_summable_norm (hx' j).summable.norm (hz j).summable.norm, ← tsum_mul_tsum_of_summable_norm
    (hz' j).summable.norm (hx j).summable.norm, (hx j).tsum_eq, (hx' j).tsum_eq, (hz j).tsum_eq, (hz' j).tsum_eq]
  exact sub_eq_zero.1 (not_not.1 fun w => c ⟨j, w⟩)
theorem norm_mul_pow_le_of_norm_le_zpow {x e : ℂ} {C t : ℝ} {P r : ℕ} (C0 : 0 ≤ C) (e0 : e ≠ 0) (u : ‖x‖ ≤ C * ‖e‖ ^ (-P : ℤ)) (v : ‖e‖ ≤ t) :
    ‖x * e ^ (P + r)‖ ≤ C * t ^ r := by
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at u
  rw [norm_mul, norm_pow, pow_add, ← mul_assoc]
  gcongr
theorem eventually_norm_product_lt_of_power_bounds {ι : Type} {e e' x z' : ι → ℂ} {x' z : ℂ} {i i' : ι} {C C' : ℝ} {P : ℕ} (c : 0 ≤ C) (c' : 0 ≤ C') (n : ∀ t, e t ≠ 0)
    (n' : ∀ t, e' t ≠ 0) (m : ∀ t, ‖e t‖ ≤ ‖e i‖) (b : ∀ t, ‖x t‖ ≤ C * ‖e t‖ ^ (-P : ℤ)) (b' : ∀ t, ‖z' t‖ ≤ C' * ‖e' t‖ ^ (-P : ℤ))
    (h : ∀ t, ‖e' i'‖ / 2 ≤ ‖e' t‖ → z' t = 0) (x0 : x' ≠ 0) (z0 : z ≠ 0) : ∀ᶠ r in atTop, ∀ t t',
      ‖z' t' * e' t' ^ (P + r) * (x t * e t ^ (P + r))‖ < ‖x' * e' i' ^ (P + r) * (z * e i ^ (P + r))‖ := by
  have e₁ := n i
  have e₂ := n' i'
  refine (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul (C' * C)).eventually_lt_const
    ((mul_zero _).trans_lt (show 0 < ‖x'‖ * ‖z‖ * (‖e' i'‖ * ‖e i‖) ^ P by positivity))).mono fun r u t t' => lt_of_le_of_lt
      (b := C' * (‖e' i'‖ / 2) ^ r * (C * ‖e i‖ ^ r)) ?_ ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ (norm_mul_pow_le_of_norm_le_zpow c (n t) (b t) (m t)) (norm_nonneg _) (by positivity)
    rcases le_total (‖e' i'‖ / 2) ‖e' t'‖ with w | w
    · rw [h _ w, zero_mul, norm_zero]; positivity
    · exact norm_mul_pow_le_of_norm_le_zpow c' (n' t') (b' t') w
  · simp only [norm_mul, norm_pow]
    exact (le_of_eq (by ring)).trans_lt ((mul_lt_mul_of_pos_right u (show 0 < (‖e' i'‖ * ‖e i‖) ^ r by positivity)).trans_eq (by ring))
def IsFrameDecomposition (B₀ B : Frame2 D μ₀) (a : SquareMatrix n ℝ) (s : Vec2 n ℂ) (g : SquareMatrix (complexDimension2 D μ₀) ℂ) : Prop :=
  IsAut2 D μ₀ a ∧ s ∈ G D ℂ 2 ∧ g.det ≠ 0 ∧ B = frameRightMul (modularAction (nu2 D s) (modularAction (local_rules a) B₀)) g
def IsPolynomialGrowthCoefficient (B₀ : Frame2 D μ₀) (k : ℕ) (χ : Vec2 n ℚ) (f : Frame2 D μ₀ → ℂ) : Prop :=
  coefficientSpace D μ₀ k χ f ∧ ∃ (C : ℝ) (N : ℕ), ∀ a, IsAut2 D μ₀ a → ‖f (modularAction (local_rules a) B₀)‖ ≤ C * matrixSize a ^ N
def NonvanishingOnFrames (f : Frame2 D μ₀ → ℂ) : Prop := ∀ B ∈ frameDomain D μ₀, f B ≠ 0
structure FrameSeparationInputs (B₀ : Frame2 D μ₀) (k₀ : ℕ) (χ₀ : Vec2 n ℚ) (E : Frame2 D μ₀ → ℂ) : Prop extends KernelTestBounds D μ₀ where
  fr : B₀ ∈ frameDomain D μ₀
  loc : ∃ (Ω : Set (Vec2 (complexDimension2 D μ₀) ℂ)) (fb : _ → Frame2 D μ₀) (w : Frame2 D μ₀ → _) (d : Frame2 D μ₀ → SquareMatrix _ ℂ), IsOpen Ω ∧ (∀ x, AnalyticAt ℂ fb x) ∧
    MapsTo fb Ω (frameDomain D μ₀) ∧ (∀ B ∈ frameDomain D μ₀, AnalyticAt ℂ w B ∧ AnalyticAt ℂ (fun B => (d B).det) B ∧ w B ∈ Ω ∧ (d B).det ≠ 0 ∧
      B = frameRightMul (fb (w B)) (d B)) ∧ ∀ x ∈ Ω, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∃ a s g, IsFrameDecomposition B₀ (fb y) a s g ∧ ‖s‖ ≤ R ∧ ‖g.det⁻¹‖ ≤ R
  sec : coefficientSpace D μ₀ k₀ χ₀ E
  ne : NonvanishingOnFrames E
  dec : ∃ (C : ℝ) (N : ℕ), ∀ a, IsAut2 D μ₀ a → ∃ s ∈ G D ℝ 2, matrixSize (a * nu2 D s) * ‖E (modularAction (local_rules a) B₀)‖ ^ (N + 1) ≤ C ∧
    matrixSize (a * nu2 D s)⁻¹ * ‖E (modularAction (local_rules a) B₀)‖ ^ (N + 1) ≤ C
  sep : ∀ μ μ' B B', IsAdaptedFrame2 D μ₀ μ B → IsAdaptedFrame2 D μ₀ μ' B' → (∀ s ∈ G D ℂ 2, μ ≠ nu2 D s *ᵥ μ') → ∃ f, IsPolynomialGrowthCoefficient B₀ 0 0 f ∧ f B ≠ f B'
  ind : ∀ χ, ∃ (m : ℕ) (f f' : _), IsPolynomialGrowthCoefficient B₀ 0 (χ + m • χ₀) f ∧ IsPolynomialGrowthCoefficient B₀ 0 (m • χ₀) f' ∧ NonvanishingOnFrames f ∧ NonvanishingOnFrames f'
def translationCharacterKernel (D : ActionCompatibilityData n) (Γ : Subgroup (IntGL n)) (𝒳 : Set (Vec2 n ℚ)) : Subgroup Γ where
  carrier := {γ | ∃ s ∈ G D ℝ 2, hgZero2 ℝ γ.1 = nu2 D s ∧ ∀ χ ∈ 𝒳, hIdem4 (splitting_map ℂ χ ⬝ᵥ permutationTags s) = 1}
  one_mem' := ⟨0, zero_mem _, cast_integral_matrix_one.trans unipotent_zero.symm, fun _ _ => by simp [hIdem4, permutationTags, dotProduct]⟩
  mul_mem' := fun ⟨s, u, e, v⟩ ⟨s', u', e', v'⟩ => ⟨s + s', add_mem u u', (cast_integral_matrix_mul _ _).trans (by rw [e, e', unipotent_mul u u']), fun χ w => by
    rw [show permutationTags (s + s') = permutationTags s + permutationTags s' from funext fun _ => ofReal_add _ _, dotProduct_add, expTwoPiI_add, v χ w, v' χ w, one_mul]⟩
  inv_mem' := fun {γ} ⟨s, u, e, v⟩ => ⟨-s, neg_mem u, left_inv_eq_right_inv (cast_integral_matrix_inv_products γ.1).2 (by rw [e, unipotent_mul_neg u]), fun χ w => by
    rw [show permutationTags (-s) = -permutationTags s from funext fun _ => ofReal_neg _, dotProduct_neg, hIdem4, mul_neg, exp_neg, ← hIdem4, v χ w, inv_one]⟩
theorem expTwoPiI_int_eq_one (m : ℤ) : hIdem4 m = 1 := by rw [hIdem4, mul_comm, exp_int_mul_two_pi_mul_I]
theorem continuous_entry_size : Continuous (matrixSize : SquareMatrix n ℝ → ℝ) := by unfold matrixSize; fun_prop
theorem continuous_unipotent {R : Type} [RCLike R] : Continuous (nu2 D : Vec2 n R → _) := by unfold nu2 ad; fun_prop
theorem exists_pos_bound_on_ball {X : Type} [NormedAddCommGroup X] [ProperSpace X] {φ : X → ℝ} (h : Continuous φ) (R : ℝ) :
    ∃ C, 0 < C ∧ ∀ x, ‖x‖ ≤ R → φ x ≤ C :=
  let ⟨C, u⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn h.continuousOn
  ⟨|C| + 1, by positivity, fun x v => by linarith [le_abs_self C, (le_abs_self _).trans (u x (mem_closedBall_zero_iff.2 v))]⟩
theorem KernelTestBounds.localShiftPoint (c : KernelTestBounds D μ₀) (A : IsArithmeticSubgroup D μ₀ Γ) : ∃ M : ℕ, 0 < M ∧ ∀ z : Vec2 n ℤ, countable_algebraicClosure_rat (matrixCentralizer z) ∈ G D ℝ 2 →
    ∃ γ ∈ Γ, hgZero2 ℝ γ = nu2 D ((M : ℝ) • countable_algebraicClosure_rat (matrixCentralizer z)) := by
  obtain ⟨T, t, h⟩ := A.2
  refine (exists_pow_mem_of_finite_translates Γ t).imp fun M q => ⟨q.1, fun z u => ?_⟩
  have e : (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ z) = ad D.L ℝ (countable_algebraicClosure_rat (matrixCentralizer z)) := by
    ext; simp [ad, countable_algebraicClosure_rat, matrixCentralizer, Matrix.sum_apply, -zsmul_eq_mul]
  have z0 : ad D.L ℤ z * ad D.L ℤ z = 0 := map_injective Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _ by rw [map_mul, e, ad_mul_ad_eq_zero u u, map_zero])
  let ν : IntGL n := ⟨1 + ad D.L ℤ z, 1 - ad D.L ℤ z, by simp [mul_sub, add_mul, z0], by simp [sub_mul, mul_add, z0]⟩
  have r : ∀ j : ℕ, hgZero2 ℝ (ν ^ j) = nu2 D ((j : ℝ) • countable_algebraicClosure_rat (matrixCentralizer z)) := fun j => by
    induction j with
    | zero => rw [pow_zero, cast_integral_matrix_one, Nat.cast_zero, zero_smul, unipotent_zero]
    | succ j ih =>
      rw [pow_succ, cast_integral_matrix_mul, ih, Nat.cast_succ, add_smul, one_smul, ← unipotent_mul (Submodule.smul_mem _ _ u) u]
      exact congrArg _ (show (Int.castRingHom ℝ).mapMatrix (1 + _) = _ by rw [map_add, map_one, e, nu2])
  exact ⟨_, q.2 ν fun j => h _ (show IsAut2 D μ₀ (hgZero2 ℝ _) from r j ▸ c.isAut_unipotent_real (Submodule.smul_mem _ _ u)), r M⟩
theorem KernelTestBounds.spliceComm (c : KernelTestBounds D μ₀) (A : IsArithmeticSubgroup D μ₀ Γ) {𝒳 : Set (Vec2 n ℚ)} (h : 𝒳.Finite) : ∃ C : ℝ, ∀ s ∈ G D ℝ 2,
    ∃ γ ∈ translationCharacterKernel D Γ 𝒳, ∃ r ∈ G D ℝ 2, hgZero2 ℝ γ.1 = nu2 D s * nu2 D r ∧ matrixSize (nu2 D r) ≤ C := by
  have := h.fintype
  obtain ⟨M, M0, q⟩ := c.localShiftPoint A
  obtain ⟨F, hFProp, ρ, e⟩ := Siegel2.CongruenceAndGaloisLifting.exists_denom_bound fun p : (Fin n ⊕ 𝒳) × Fin n => p.1.elim (fun i j => BinaryPolynomial2 D ℚ i j) (fun χ => χ.1 ᵥ* BinaryPolynomial2 D ℚ) p.2
  obtain ⟨C, -, w⟩ := exists_pos_bound_on_ball (continuous_entry_size.comp ((continuous_unipotent (D := D)).comp
    ((continuous_const (y := BinaryPolynomial2 D ℝ)).matrix_mulVec continuous_id))) (M * F)
  refine ⟨C, fun s u => ?_⟩
  have p : (0 : ℝ) < M * F := by positivity
  obtain ⟨t, t1⟩ : ∃ t : Vec2 n ℤ, ‖((M * F : ℝ) • countable_algebraicClosure_rat (matrixCentralizer t)) - s‖ ≤ M * F := ⟨fun j => ⌊s j / (M * F)⌋, (pi_norm_le_iff_of_nonneg p.le).2 fun j => by
    have a1 := (le_div_iff₀ p).1 (Int.floor_le (s j / (M * F)))
    have a2 := (div_lt_iff₀ p).1 (Int.lt_floor_add_one (s j / (M * F)))
    simp only [Pi.sub_apply, Pi.smul_apply, countable_algebraicClosure_rat, matrixCentralizer, Rat.cast_intCast, smul_eq_mul, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith⟩
  have e1 : matrixCentralizer (fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℚ) • BinaryPolynomial2 D ℚ *ᵥ matrixCentralizer t := funext fun i => by
    simp [matrixCentralizer, ← e, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have e2 : countable_algebraicClosure_rat (matrixCentralizer fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℝ) • BinaryPolynomial2 D ℝ *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) := by
    rw [e1, ← ratCast_projTwo (R := ℝ)]; exact funext fun i => by simp [countable_algebraicClosure_rat, show hqMem3 ℝ (BinaryPolynomial2 D ℚ) *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = _ from ratCastMatrix_mulVec_ratCastVec _ _]
  have m := e2.symm ▸ (G D ℝ 2).smul_mem F (rho_inv_mul_rho (countable_algebraicClosure_rat (matrixCentralizer t)))
  obtain ⟨γ, g1, g2⟩ := q _ m
  refine ⟨⟨γ, g1⟩, ⟨_, Submodule.smul_mem _ _ m, g2, fun χ v => Eq.trans (congrArg hIdem4 ?_) (expTwoPiI_int_eq_one (M * ∑ j, ρ (.inr ⟨χ, v⟩, j) * t j))⟩,
    _, rho_inv_mul_rho _, by rw [g2, unipotent_mul u (rho_inv_mul_rho _), id, mulVec_sub, (projections_of_mem_grade_two u).2.2, add_sub_cancel, e2, smul_smul, mulVec_smul], w _ t1⟩
  rw [(fun y => funext fun i => by simp [permutationTags, countable_algebraicClosure_rat, splitting_map] : ∀ y, permutationTags ((M : ℝ) • countable_algebraicClosure_rat y) = (M : ℂ) • splitting_map ℂ y), dotProduct_smul, ratCast_dotProduct, e1,
    dotProduct_smul, dotProduct_mulVec, ← Rat.cast_intCast]
  simp [← e, dotProduct, matrixCentralizer, Finset.mul_sum, mul_assoc]

def cosetFrameAction {Λ : Subgroup Γ} (q : Γ ⧸ Λ) (B : Frame2 D μ₀) : Frame2 D μ₀ := modularAction (local_rules (hgZero2 ℝ q.out.1)) B
def IsInvariant3 (Λ : Subgroup Γ) (f : Frame2 D μ₀ → ℂ) : Prop := ∀ γ ∈ Λ, ∀ B ∈ frameDomain D μ₀, f (modularAction (local_rules (hgZero2 ℝ γ.1)) B) = f B
def Control (E : Frame2 D μ₀ → ℂ) (B : Frame2 D μ₀) (p : ℤ) (f : Frame2 D μ₀ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, IsAut2 D μ₀ a → ‖f (modularAction (local_rules a) B)‖ ≤ C * ‖E (modularAction (local_rules a) B)‖ ^ p
def HasSummableOrbitProductBound (E : Frame2 D μ₀ → ℂ) (B : Frame2 D μ₀) (Λ : Subgroup Γ) (c : ℕ) : Prop := ∃ u : Γ ⧸ Λ → ℝ, Summable u ∧
  ∀ a, IsAut2 D μ₀ a → ∀ γ : Γ, (‖E (modularAction (local_rules a) B)‖ * ‖E (modularAction (local_rules (a * hgZero2 ℝ γ.1)) B)‖) ^ c ≤ u γ
def invariantCoefficientSpan (E : Frame2 D μ₀ → ℂ) (B₀ : Frame2 D μ₀) (Λ : Subgroup Γ) (p : ℤ) (k : ℕ) (χ : Vec2 n ℚ) : Submodule ℂ (Frame2 D μ₀ → ℂ) :=
  Submodule.span ℂ {f | ∃ χ', coefficientSpace D μ₀ k χ' f ∧ CharactersAgreeOn D χ' χ ∧ IsInvariant3 Λ f ∧ Control E B₀ p f}
variable {Λ : Subgroup Γ} {c : ℕ} {𝒳 : Set (Vec2 n ℚ)}
theorem coefficientSpace.inv2 (h : coefficientSpace D μ₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) : IsInvariant3 (translationCharacterKernel D Γ 𝒳) f := fun γ ⟨s, v, e, w⟩ B m => by
  have : hIdem4 (splitting_map ℂ χ ⬝ᵥ permutationTags s) = 1 := by
    clear h
    induction u using AddSubmonoid.closure_induction with
    | mem χ u => exact w χ u
    | zero => simp [hIdem4, splitting_map, dotProduct]
    | add χ χ' _ _ u u' => rw [ratCast_vec_add, add_dotProduct, expTwoPiI_add, u, u', one_mul]
  rw [e, complexify_unipotent, h.index _ (ofReal_mem_weightSpace v) B m, this, one_mul]
theorem IsInvariant3.cosetFrameAction (A : IsArithmeticSubgroup D μ₀ Γ) (h : IsInvariant3 Λ f) (m : B ∈ frameDomain D μ₀) (γ : Γ) : f (cosetFrameAction (γ : Γ ⧸ Λ) B) = f (modularAction (local_rules (hgZero2 ℝ γ.1)) B) := by
  obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  rw [productCoeff.cosetFrameAction, e, Subgroup.coe_mul, cast_integral_matrix_mul, complexify_mul, ← actOn_mul, h _ l.2 _ (modularAction_mem_frameDomain (A.1 _ γ.2) m)]
variable (K : FrameSeparationInputs B₀ k₀ χ₀ E)
include K
theorem FrameSeparationInputs.one2 : IsAut2 D μ₀ 1 := unipotent_zero (D := D) (R := ℝ) ▸ K.isAut_unipotent_real (zero_mem _)
theorem FrameSeparationInputs.scaled_adjoint_product_nonneg (h : B ∈ frameDomain D μ₀) : ∃ a s g, IsFrameDecomposition B₀ B a s g := by
  obtain ⟨Ω, fb, w, d, -, -, -, l, l'⟩ := K.loc
  obtain ⟨-, -, u, v, e⟩ := l B h
  obtain ⟨R, r⟩ := l' _ u
  obtain ⟨a, s, g, ⟨p1, p2, hStep16, hNear⟩, -⟩ := r.self_of_nhds
  exact ⟨a, s, g * d B, p1, p2, by rw [det_mul]; exact mul_ne_zero hStep16 v, e.trans (by rw [hNear]; exact Matrix.mul_assoc _ g _)⟩
theorem FrameSeparationInputs.val (h : IsFrameDecomposition B₀ B a s g) (q : coefficientSpace D μ₀ k χ f) (u : IsAut2 D μ₀ b) :
    ‖f (modularAction (local_rules b) B)‖ = ‖hIdem4 (splitting_map ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k * ‖f (modularAction (local_rules (a * b)) B₀)‖ := by
  obtain ⟨p1, p2, hStep16, rfl⟩ := h
  obtain ⟨μ, m⟩ := modularAction_mem_frameDomain (K.grp a b p1 u).1 K.fr
  have := q.wt _ ⟨_, K.isFrame_unipotent_shift p2 m⟩ g hStep16
  rw [q.index s p2 _ ⟨μ, m⟩] at this
  rw [modularAction_rightMul_comm, actOn_mul, ← aut_commutes_unipotent u p2, ← actOn_mul, actOn_mul (local_rules a), ← complexify_mul, ← norm_pow, ← norm_mul, ← norm_mul, mul_right_comm, ← this,
    mul_assoc, ← mul_pow, mul_inv_cancel₀ hStep16, one_pow, mul_one]
theorem FrameSeparationInputs.norm_eval_translate_pos (m : B ∈ frameDomain D μ₀) (u : IsAut2 D μ₀ a) : 0 < ‖E (modularAction (local_rules a) B)‖ := norm_pos_iff.2 (K.ne _ (modularAction_mem_frameDomain u m))
theorem FrameSeparationInputs.translateWitt (m : B ∈ frameDomain D μ₀) : ∃ a, IsAut2 D μ₀ a ∧ ∀ k χ, ∃ κ : ℝ, 0 < κ ∧ ∀ f, coefficientSpace D μ₀ k χ f → ∀ b, IsAut2 D μ₀ b →
    ‖f (modularAction (local_rules b) B)‖ = κ * ‖f (modularAction (local_rules (a * b)) B₀)‖ :=
  let ⟨a, _, _, h⟩ := K.scaled_adjoint_product_nonneg m
  ⟨a, h.1, fun _ _ => ⟨_, mul_pos (norm_pos_iff.2 (expTwoPiI_ne_zero _)) (pow_pos (norm_pos_iff.2 (inv_ne_zero h.2.2.1)) _), fun _ q _ => K.val h q⟩⟩
theorem FrameSeparationInputs.mono (h : Control E B₀ p f) (u : p' ≤ p) : Control E B₀ p' f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨C', C0, h⟩ := h
  obtain ⟨m, rfl⟩ := Int.le.dest u
  refine ⟨C' * max 1 C ^ m, by positivity, fun a v => (h a v).trans ?_⟩
  obtain ⟨s, -, q, -⟩ := d a v
  have e := K.norm_eval_translate_pos K.fr v
  have : ‖E (modularAction (local_rules a) B₀)‖ ≤ max 1 C := (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right
    (((le_self_pow₀ w N.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) (one_le_entryNorm _))).trans q)
  rw [zpow_add₀ e.ne', zpow_natCast, mul_comm (_ ^ p'), mul_assoc]
  gcongr
theorem FrameSeparationInputs.rowSchedule (h : IsPolynomialGrowthCoefficient B₀ k χ f) : ∀ᶠ m : ℕ in atTop, Control E B₀ (-m) f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨q, C', N', h⟩ := h
  refine (eventually_ge_atTop ((N + 1) * N')).mono fun m u => K.mono (p := -((N + 1) * N' : ℕ)) ⟨|C'| * |C| ^ N', by positivity,
    fun a v => ?_⟩ (by omega)
  obtain ⟨s, w, r, -⟩ := d a v
  have e := K.norm_eval_translate_pos K.fr v
  have := h _ (K.grp _ _ v (K.isAut_unipotent_real w)).1
  rw [complexify_mul, ← actOn_mul, complexify_unipotent, q.index _ (ofReal_mem_weightSpace w) _ (modularAction_mem_frameDomain v K.fr), norm_mul, norm_expTwoPiI,
    show (splitting_map ℂ χ ⬝ᵥ permutationTags s).im = 0 by simp [dotProduct, splitting_map, permutationTags]] at this
  have z := one_le_entryNorm (a * nu2 D s)
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_mul]
  refine (mul_le_mul_of_nonneg_right ((le_of_eq (by simp)).trans (this.trans (mul_le_mul_of_nonneg_right (le_abs_self C')
    (by positivity)))) (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (r.trans (le_abs_self C)) _) (abs_nonneg _)
theorem FrameSeparationInputs.scaleChain (A : IsArithmeticSubgroup D μ₀ Γ) (h : 𝒳.Finite) : ∃ c, ∀ B ∈ frameDomain D μ₀, HasSummableOrbitProductBound E B (translationCharacterKernel D Γ 𝒳) c := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨R, r⟩ := K.spliceComm A h
  obtain ⟨m, hm⟩ := Siegel4.HasPermutationExpansion.summable_inv_pow_of_poly_bound (fun (γ : Γ) (p : Fin n × Fin n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) (fun γ => matrixSize (hgZero2 ℝ γ.1)) 1 1
    (fun γ => one_le_entryNorm _) fun γ p => by simpa using abs_entry_le_matrix_size (hgZero2 ℝ γ.1) p.1 p.2
  refine ⟨(N + 1) * m, fun B u => ?_⟩
  obtain ⟨a₁, a1, t⟩ := K.translateWitt u
  obtain ⟨κ, hKappaPos4, t⟩ := t k₀ χ₀
  refine ⟨_, (hm.hasSum.tsum_fiberwise (QuotientGroup.mk (s := translationCharacterKernel D Γ 𝒳))).summable.mul_left (((κ * κ) ^ (N + 1) * (C * C * R)) ^ m),
    fun a v γ => ?_⟩
  have v1 := (K.grp _ _ a1 v).1
  have v' := (K.grp _ _ v (A.1 _ γ.2)).1
  have v2 := (K.grp _ _ a1 v').1
  obtain ⟨s, w, -, q⟩ := d _ v1
  obtain ⟨s', w', q', -⟩ := d _ v2
  obtain ⟨l, l1, ρ, routing_lower_bound, exists_singleton_norm_lower_bound, locUnif⟩ := r _ (add_mem (neg_mem w) w')
  have cm : nu2 D s * hgZero2 ℝ γ.1 = hgZero2 ℝ γ.1 * nu2 D s := by
    rw [nu2, mul_add, add_mul, (A.1 _ γ.2).2.1, (A.1 _ γ.2).2.2.1 s w, mul_one, one_mul]
  have e : hgZero2 ℝ (γ * l).1 = (a₁ * a * nu2 D s)⁻¹ * (a₁ * (a * hgZero2 ℝ γ.1) * nu2 D s') * nu2 D ρ := by
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left (a₁ * a * nu2 D s) (hgZero2 ℝ (γ * l).1) (K.grp _ _ v1 (K.isAut_unipotent_real w)).1.1.isUnit,
      Subgroup.coe_mul, cast_integral_matrix_mul, exists_singleton_norm_lower_bound, ← unipotent_mul (neg_mem w) w', mul_assoc (a₁ * a), ← mul_assoc (nu2 D s), cm]
    simp only [mul_assoc, ← mul_assoc (nu2 D s), unipotent_mul_neg w, one_mul]
  have z := fun a : SquareMatrix n ℝ => zero_le_one.trans (one_le_entryNorm a)
  have e1 := e ▸ (matrix_size_mul_le _ _).trans (mul_le_mul (matrix_size_mul_le _ _) locUnif (z _) (mul_nonneg (z _) (z _)))
  have hNonnegTrans := (z _).trans locUnif
  have C0 := le_trans (mul_nonneg (z _) (by positivity)) q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hm.subtype _).le_tsum ⟨γ * l, QuotientGroup.mk_mul_of_mem γ l1⟩ fun _ _ =>
    pow_nonneg (inv_nonneg.2 (z _)) _) (by positivity))
  rw [pow_mul, Function.comp_apply, ← mul_pow, t E K.sec _ v, t E K.sec _ v', mul_mul_mul_comm, mul_pow, mul_assoc]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) m
  rw [← div_eq_mul_inv, le_div_iff₀ (one_pos.trans_le (one_le_entryNorm _)), mul_pow]
  exact (mul_le_mul_of_nonneg_left e1 (by positivity)).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul q q' (mul_nonneg (z _) (by positivity)) C0) hNonnegTrans))
theorem FrameSeparationInputs.poincare_series_modular_and_summable (A : IsArithmeticSubgroup D μ₀ Γ) (S : HasSummableOrbitProductBound E B₀ Λ c) (q : coefficientSpace D μ₀ k χ f) (i : IsInvariant3 Λ f) (h : Control E B₀ (2 * c) f) :
    IsForm2 D μ₀ Γ k χ (fun B => ∑' q : Γ ⧸ Λ, f (cosetFrameAction q B)) ∧ ∀ B ∈ frameDomain D μ₀, Summable fun q : Γ ⧸ Λ => f (cosetFrameAction q B) := by
  obtain ⟨u, hu, S⟩ := S
  have o : ∀ q : Γ ⧸ Λ, IsAut2 D μ₀ (hgZero2 ℝ q.out.1) := fun q => A.1 _ q.out.2
  replace S : ∀ a, IsAut2 D μ₀ a → ∀ q : Γ ⧸ Λ, (‖E (modularAction (local_rules a) B₀)‖ * ‖E (modularAction (local_rules (a * hgZero2 ℝ q.out.1)) B₀)‖) ^ c ≤ u q :=
    fun a v q => by simpa only [QuotientGroup.out_eq'] using S a v q.out
  obtain ⟨C, C0, h1⟩ := K.mono h (p' := c) (by omega)
  have hNormBound : ∀ {B a s g} {κ r : ℝ}, IsFrameDecomposition B₀ B a s g → ‖hIdem4 (splitting_map ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k ≤ κ → 0 < r → r ≤ ‖E (modularAction (local_rules a) B₀)‖ →
      ∀ q : Γ ⧸ Λ, ‖f (cosetFrameAction q B)‖ ≤ κ * (C * (u q / r ^ c)) := fun {B a s g κ r} P v hrPos8 w t => by
    rw [cosetFrameAction, K.val P q (o t)]
    refine mul_le_mul v ((h1 _ (K.grp _ _ P.1 (o t)).1).trans (mul_le_mul_of_nonneg_left ?_ C0)) (norm_nonneg _) (le_trans (by positivity) v)
    rw [zpow_natCast, le_div_iff₀' (by positivity), ← mul_pow]
    exact le_trans (by gcongr) (S a P.1 t)
  have hSummable : ∀ κ r : ℝ, Summable fun q => κ * (C * (u q / r ^ c)) := fun κ r => ((hu.div_const _).mul_left _).mul_left _
  have wt : ∀ B ∈ frameDomain D μ₀, ∀ g : SquareMatrix _ ℂ, g.det ≠ 0 → (∑' t : Γ ⧸ Λ, f (cosetFrameAction t (frameRightMul B g))) * g.det ^ k = ∑' t : Γ ⧸ Λ, f (cosetFrameAction t B) :=
    fun B m g d => tsum_mul_right.symm.trans (tsum_congr fun t => by rw [cosetFrameAction, modularAction_rightMul_comm, q.wt _ (modularAction_mem_frameDomain (o t) m) g d, cosetFrameAction])
  have F : coefficientSpace D μ₀ k χ fun B => ∑' q : Γ ⧸ Λ, f (cosetFrameAction q B) := ⟨?_, wt, fun s v B m => (tsum_congr fun t => by
    rw [cosetFrameAction, actOn_mul, ← aut_commutes_unipotent (o t) v, ← actOn_mul, q.index s v _ (modularAction_mem_frameDomain (o t) m), cosetFrameAction]).trans tsum_mul_left⟩
  · have hInvariant : ∀ δ : Γ, ∀ B ∈ frameDomain D μ₀, ∑' t : Γ ⧸ Λ, f (cosetFrameAction t (modularAction (local_rules (hgZero2 ℝ δ.1)) B)) = ∑' t : Γ ⧸ Λ, f (cosetFrameAction t B) := fun δ B m =>
      (tsum_congr fun t => by
        rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, i.cosetFrameAction A m, smul_eq_mul, Subgroup.coe_mul, cast_integral_matrix_mul, complexify_mul, ← actOn_mul, cosetFrameAction]
        ).trans ((MulAction.toPerm δ).tsum_eq fun t : Γ ⧸ Λ => f (cosetFrameAction t B))
    refine ⟨⟨F.holo, fun μ B m => wt B ⟨μ, m⟩, fun γ v μ B m => by rw [← hInvariant ⟨γ, v⟩ B ⟨μ, m⟩, complexify_intMatrix]; rfl,
      fun s v μ B m => F.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun B m => ?_⟩
    · obtain ⟨a₁, a1, t⟩ := K.translateWitt ⟨μ, m⟩
      obtain ⟨κ, hKappaPos4, t⟩ := t k χ
      obtain ⟨C', C1, h2⟩ := h
      obtain ⟨Z, -, z⟩ := K.mono (f := E) (p := 1) (p' := 0) ⟨1, zero_le_one, fun _ _ => by simp⟩ zero_le_one
      refine ⟨κ * ∑' t, C' * (2 ^ c * u t), fun b v => (t _ F b v).trans_le (mul_le_mul_of_nonneg_left ?_ hKappaPos4.le)⟩
      have v := (K.grp _ _ a1 v).1
      generalize a₁ * b = a at v
      have v' := fun γ : Γ => (K.grp _ _ v (A.1 _ γ.2)).1
      have hBddAbove : BddAbove (range fun γ : Γ => ‖E (modularAction (local_rules (a * hgZero2 ℝ γ.1)) B₀)‖) := ⟨Z, forall_mem_range.2 fun γ => by simpa using z _ (v' γ)⟩
      obtain ⟨δ, hδ⟩ := exists_lt_of_lt_ciSup (half_lt_self ((K.norm_eval_translate_pos K.fr (v' 1)).trans_le (le_ciSup hBddAbove 1)))
      rw [← hInvariant δ _ (modularAction_mem_frameDomain v K.fr)]
      refine tsum_of_norm_bounded ((hu.mul_left _).mul_left _).hasSum fun t => ?_
      have := le_ciSup hBddAbove (δ * t.out)
      rw [Subgroup.coe_mul, cast_integral_matrix_mul, ← mul_assoc] at this
      rw [cosetFrameAction, actOn_mul (local_rules a), ← complexify_mul, actOn_mul, ← complexify_mul]
      refine (h2 _ (K.grp _ _ (v' δ) (o t)).1).trans (mul_le_mul_of_nonneg_left (le_trans ?_
        (mul_le_mul_of_nonneg_left (S _ (v' δ) t) (by positivity))) C1)
      rw [_root_.zpow_mul, zpow_natCast, ← mul_pow, zpow_two, ← mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) c
    · obtain ⟨a, s, g, P⟩ := K.scaled_adjoint_product_nonneg m
      exact (hSummable _ _).of_norm_bounded (hNormBound P le_rfl (K.norm_eval_translate_pos K.fr P.1) le_rfl)
  obtain ⟨Ω, fb, w, d, op, hLocProp, mp, l, l'⟩ := K.loc
  have hAnalytic : ∀ x ∈ Ω, AnalyticAt ℂ (fun y => ∑' t : Γ ⧸ Λ, f (cosetFrameAction t (fb y))) x := fun x m => by
    obtain ⟨R, r⟩ := l' x m
    have b : ∀ χ k, ∃ κ : ℝ, 0 < κ ∧ ∀ (s : Vec2 n ℂ) (δ : ℂ), ‖s‖ ≤ R → ‖δ‖ ≤ R → ‖hIdem4 (splitting_map ℂ χ ⬝ᵥ s)‖ * ‖δ‖ ^ k ≤ κ := fun χ k =>
      (exists_pos_bound_on_ball (φ := fun p : Vec2 n ℂ × ℂ => ‖hIdem4 (splitting_map ℂ χ ⬝ᵥ p.1)‖ * ‖p.2‖ ^ k) (by unfold hIdem4 dotProduct; fun_prop) R).imp fun κ v =>
        ⟨v.1, fun s δ a b => v.2 (s, δ) (max_le a b)⟩
    obtain ⟨κ, -, b1⟩ := b χ k
    obtain ⟨bConst, hKappaPos4, b2⟩ := b χ₀ k₀
    have e0 := norm_pos_iff.2 (K.ne _ (mp m))
    have ev := ((K.sec.holo.continuousOn.comp (fun y _ => (hLocProp y).continuousAt.continuousWithinAt) mp).continuousAt
      (op.mem_nhds m)).norm.eventually_const_lt (half_lt_self e0)
    refine HermitianTransfer.DomainAnalyticity.analytic_at_tsum_of_summable_bound (fun t => ((q.holo.comp (fun y _ => ((analyticAt_modularAction _ _).comp (hLocProp y)).analyticWithinAt) fun y v =>
      modularAction_mem_frameDomain (o t) (mp v)).differentiableOn.mono fun y v => v.1)) (inter_mem (op.mem_nhds m) (r.and ev)) (hSummable κ (‖E (fb x)‖ / 2 / bConst))
      fun t y ⟨_, ⟨a, s, g, P, p1, p2⟩, v⟩ => hNormBound P (b1 _ _ p1 p2) (by positivity) ?_ t
    have := K.val P K.sec K.one2
    rw [complexify_one, modular_action_one2, mul_one] at this
    exact (div_le_iff₀' hKappaPos4).2 (v.le.trans (this.trans_le (mul_le_mul_of_nonneg_right (b2 _ _ p1 p2) (norm_nonneg _))))
  refine AnalyticOn.congr (f := fun B => (∑' t : Γ ⧸ Λ, f (cosetFrameAction t (fb (w B)))) / (d B).det ^ k) (fun B m => ?_) fun B m => ?_
  · obtain ⟨l1, routing_lower_bound, exists_singleton_norm_lower_bound, locUnif, -⟩ := l B m
    exact (((hAnalytic _ exists_singleton_norm_lower_bound).comp l1).div (routing_lower_bound.pow k) (pow_ne_zero _ locUnif)).analyticWithinAt
  · obtain ⟨-, -, exists_singleton_norm_lower_bound, locUnif, hMulEq⟩ := l B m
    exact eq_div_of_mul_eq (pow_ne_zero _ locUnif) (by rw [← wt _ (mp exists_singleton_norm_lower_bound) _ locUnif, ← hMulEq])
theorem FrameSeparationInputs.tensorEval (A : IsArithmeticSubgroup D μ₀ Γ) (S : HasSummableOrbitProductBound E B₀ Λ c) (h : f ∈ invariantCoefficientSpan E B₀ Λ (2 * c) k χ) :
    ∃ F ∈ formSpan D μ₀ Γ k χ, ∀ B ∈ frameDomain D μ₀, HasSum (fun q : Γ ⧸ Λ => f (cosetFrameAction q B)) (F B) := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨χ', q, a, i, b⟩ := h
    exact ⟨_, Submodule.subset_span ⟨χ', (K.poincare_series_modular_and_summable A S q i b).1, a⟩, fun B m => ((K.poincare_series_modular_and_summable A S q i b).2 B m).hasSum⟩
  | zero => exact ⟨0, zero_mem _, fun _ _ => hasSum_zero⟩
  | add f f' _ _ h h' =>
    obtain ⟨F, u, v⟩ := h
    obtain ⟨F', u', v'⟩ := h'
    exact ⟨_, add_mem u u', fun B m => (v B m).add (v' B m)⟩
  | smul z f _ h =>
    obtain ⟨F, u, v⟩ := h
    exact ⟨_, Submodule.smul_mem _ z u, fun B m => (v B m).mul_left z⟩
theorem FrameSeparationInputs.mul_mem4 (h : f ∈ invariantCoefficientSpan E B₀ Λ p k χ) (h' : f' ∈ invariantCoefficientSpan E B₀ Λ p' k' χ') : f * f' ∈ invariantCoefficientSpan E B₀ Λ (p + p') (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a, i, C, C0, b⟩, f', ⟨ψ', q', a', i', C', C1, b'⟩, rfl⟩
  refine ⟨_, q.mul q', fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v],
    fun γ v B m => congrArg₂ (· * ·) (i γ v B m) (i' γ v B m), C * C', by positivity, fun t v => ?_⟩
  rw [zpow_add₀ (K.norm_eval_translate_pos K.fr v).ne', mul_mul_mul_comm]
  exact (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) (by positivity))
theorem FrameSeparationInputs.mem_of_order_le (h : f ∈ invariantCoefficientSpan E B₀ Λ p k χ) (u : p' ≤ p) : f ∈ invariantCoefficientSpan E B₀ Λ p' k χ :=
  Submodule.span_mono (by rintro _ ⟨ψ, q, a, i, b⟩; exact ⟨ψ, q, a, i, K.mono b u⟩) h
theorem FrameSeparationInputs.one_mem_growth_space : 1 ∈ invariantCoefficientSpan E B₀ Λ 0 0 0 :=
  Submodule.subset_span ⟨0, .c 1, fun _ _ => rfl, fun _ _ _ _ => rfl, 1, zero_le_one, fun _ _ => by simp⟩
theorem FrameSeparationInputs.pow_mem_growth_space (h : f ∈ invariantCoefficientSpan E B₀ Λ p k χ) (j : ℕ) : f ^ j ∈ invariantCoefficientSpan E B₀ Λ (j * p) (j * k) (j • χ) := by
  induction j with
  | zero => simpa using K.one_mem_growth_space
  | succ j ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul, succ_nsmul] using K.mul_mem4 ih h
theorem FrameSeparationInputs.eventually_mem_growth_space (h : IsPolynomialGrowthCoefficient B₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) (v : CharactersAgreeOn D χ χ') :
    ∀ᶠ m : ℕ in atTop, f ∈ invariantCoefficientSpan E B₀ (translationCharacterKernel D Γ 𝒳) (-m) k χ' := (K.rowSchedule h).mono fun _ w => Submodule.subset_span ⟨χ, h.1, v, h.1.inv2 u, w⟩
theorem FrameSeparationInputs.pow_mul_pow_mem_of_order_le (u : χ₀ ∈ 𝒳) (h : f ∈ invariantCoefficientSpan E B₀ (translationCharacterKernel D Γ 𝒳) p k χ) {m : ℕ} (v : 2 * c ≤ p + m) (j : ℕ) :
    (f * E ^ m) ^ (j + 1) ∈ invariantCoefficientSpan E B₀ (translationCharacterKernel D Γ 𝒳) (2 * c) ((j + 1) * (k + m * k₀)) ((j + 1) • (χ + m • χ₀)) :=
  K.mem_of_order_le (K.pow_mem_growth_space (K.mul_mem4 h (K.pow_mem_growth_space (p := 1) (Submodule.subset_span ⟨χ₀, K.sec, fun _ _ => rfl, K.sec.inv2 (AddSubmonoid.subset_closure u),
    1, zero_le_one, fun _ _ => by simp⟩) m)) _) (by push_cast; nlinarith)
theorem FrameSeparationInputs.invariant_and_linear_approach_of_mem (h : f ∈ invariantCoefficientSpan E B₀ Λ p k χ) (m : B ∈ frameDomain D μ₀) : IsInvariant3 Λ f ∧ Control E B p f := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨ψ, q, -, i, C, C0, b⟩ := h
    obtain ⟨a, a1, t⟩ := K.translateWitt m
    obtain ⟨κ, hKappaPos4, t1⟩ := t k ψ
    obtain ⟨κ', hKappaPos, t2⟩ := t k₀ χ₀
    refine ⟨i, κ * C / κ' ^ p, by positivity, fun z v => ?_⟩
    rw [t1 f q z v, t2 E K.sec z v, mul_zpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (b _ (K.grp _ _ a1 v).1) hKappaPos4.le
  | zero => exact ⟨fun _ _ _ _ => rfl, 0, le_rfl, fun _ _ => by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨i, C, C0, b⟩ := h
    obtain ⟨i', C', C1, b'⟩ := h'
    exact ⟨fun γ v B m => congrArg₂ (· + ·) (i γ v B m) (i' γ v B m), C + C', by positivity, fun z v =>
      (norm_add_le _ _).trans ((add_le_add (b z v) (b' z v)).trans_eq (add_mul _ _ _).symm)⟩
  | smul z f _ h =>
    obtain ⟨i, C, C0, b⟩ := h
    exact ⟨fun γ v B m => congrArg (z * ·) (i γ v B m), ‖z‖ * C, by positivity, fun t v =>
      (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (b t v) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩
variable (A : IsArithmeticSubgroup D μ₀ Γ)
include A
omit K in
theorem exists_frame_of_translate (y : IsAdaptedFrame2 D μ₀ μ B) (q : Γ ⧸ Λ) : ∃ μ', IsAdaptedFrame2 D μ₀ μ' (cosetFrameAction q B) ∧ μ = hgZero2 ℂ q.out.1 *ᵥ μ' ∧ μ' = hgZero2 ℂ q.out.1⁻¹ *ᵥ μ := by
  obtain ⟨μ', e, v⟩ := exists_preimage_isFrame_aut (a := hgZero2 ℝ q.out.1) (A.1 _ q.out.2) y
  rw [complexify_intMatrix] at e
  exact ⟨μ', v, e, by rw [e, mulVec_mulVec, (cast_integral_matrix_inv_products _).2, one_mulVec]⟩
theorem FrameSeparationInputs.closed_forms_of_closed_growth_of_saturated {W} (h : Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (polynomialGrowthFunctions D μ₀) W) (e : MixedShimura2.hull2 (Eqv D Γ) W = W) :
    Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) W := by
  refine Siegel4.FiniteIndexZilberPink.closed_iff2.2 ⟨(Siegel4.FiniteIndexZilberPink.closed_iff2.1 h).1, fun μ u z => ?_⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, b2, first_index_card_le_two_pow_T⟩ := (Siegel4.FiniteIndexZilberPink.closed_iff2.1 h).2 μ u z
  obtain ⟨B, y⟩ := K.ex μ u
  replace b2 := mt (q μ B y).2 b2
  obtain ⟨χ₁, o⟩ := Finset.nonempty_of_sum_ne_zero b2
  obtain ⟨c, S⟩ := K.scaleChain A (σ.finite_toSet.insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := ((σ.eventually_all).2 fun χ v => K.eventually_mem_growth_space (Γ := Γ) (𝒳 := insert χ₀ σ) ⟨coeffSpace_of_strong (p χ v).1, (p χ v).1.tagCoordMap μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr v)) ((p χ v).2 χ₁ o)).exists
  have G := K.pow_mul_pow_mem_of_order_le (c := c) (m := 2 * c + m) (mem_insert _ _) (sum_mem g) (by omega)
  choose Φ a1 a2 using fun j => K.tensorEval A (S _ K.fr) (G j)
  obtain ⟨j, ne⟩ : ∃ j, Φ j B ≠ 0 := by_contra fun c => by
    have := eq_zero_of_powerSums_eq_of_max (z' := fun i : Empty => i.elim) (by simpa only [zero_add, pow_one] using (a2 0 B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.invariant_and_linear_approach_of_mem (G 0) K.fr).1.cosetFrameAction A ⟨μ, y⟩ 1
    rw [zero_add, pow_one, this, Subgroup.coe_one, cast_integral_matrix_one, complexify_one, modular_action_one2, Pi.mul_apply, Finset.sum_apply] at i
    exact mul_ne_zero b2 (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  obtain ⟨Ψ, c1, c2⟩ := K.forms2 (a1 j)
  refine ⟨Ψ, c1, mt (c2 μ B y).1 ne, fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := K.ex μ' ((Siegel4.FiniteIndexZilberPink.closed_iff2.1 h).1 u')
  refine (c2 μ' B' y').2 ((a2 j B' ⟨μ', y'⟩).tsum_eq.symm.trans ((tsum_congr fun t => ?_).trans tsum_zero))
  obtain ⟨μ'', v, -, w⟩ := exists_frame_of_translate A y' t
  rw [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply, (q _ _ v).1 (first_index_card_le_two_pow_T _ (e.le ⟨μ', u', _, inv_mem t.out.2, 0, zero_mem _, by
    rw [ad_zero, add_zero, mul_one]; exact w⟩)), zero_mul, zero_pow j.succ_ne_zero]
theorem FrameSeparationInputs.exists_finite_characters_separating_orbits : ∃ 𝒳 : Set (Vec2 n ℚ), 𝒳.Finite ∧ χ₀ ∈ 𝒳 ∧ ∀ μ μ' B B', IsAdaptedFrame2 D μ₀ μ B → IsAdaptedFrame2 D μ₀ μ' B' → ¬ Eqv D Γ μ' μ →
    ∃ p χ h R, h ∈ invariantCoefficientSpan E B₀ (translationCharacterKernel D Γ 𝒳) p 0 χ ∧ R ∈ invariantCoefficientSpan E B₀ (translationCharacterKernel D Γ 𝒳) p 0 χ ∧ h B ≠ 0 ∧ h B' = 0 ∧ NonvanishingOnFrames R := by
  obtain ⟨M, M0, localShiftPoint⟩ := K.localShiftPoint A
  obtain ⟨l, hl⟩ := D.u.subtype.exists_leftInverse_of_injective D.u.ker_subtype
  obtain ⟨π, hPiMem, hPiFix⟩ : ∃ π : SquareMatrix n ℚ, (∀ x, π *ᵥ x ∈ D.u) ∧ ∀ x ∈ D.u, π *ᵥ x = x := ⟨LinearMap.toMatrix' (D.u.subtype ∘ₗ l), fun x => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact (l x).2, fun x v => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact congrArg Subtype.val (LinearMap.congr_fun hl ⟨x, v⟩)⟩
  refine ⟨insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j), (finite_range _).insert _, mem_insert _ _, fun μ μ' B B' y y' ne => ?_⟩
  by_cases e : ∀ s ∈ G D ℂ 2, μ ≠ nu2 D s *ᵥ μ'
  · obtain ⟨f, f1, f2⟩ := K.sep μ μ' B B' y y' e
    obtain ⟨m, g⟩ := (K.eventually_mem_growth_space (Γ := Γ) f1 (zero_mem _) fun _ _ => rfl).exists
    have o := K.mem_of_order_le (K.one_mem_growth_space (Λ := translationCharacterKernel D Γ (insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j)))) (p' := -m) (by omega)
    exact ⟨_, _, f - f B' • 1, 1, sub_mem g (Submodule.smul_mem _ _ o), o, by simpa [sub_eq_zero] using f2, by simp, fun _ _ => one_ne_zero⟩
  push Not at e
  obtain ⟨s, u, rfl⟩ := e
  obtain ⟨i, hi⟩ : ∃ i, hIdem4 (splitting_map ℂ (fun j => ((M : ℚ)⁻¹ • (1 - π)) i j) ⬝ᵥ s) ≠ 1 := by_contra fun c => by
    push Not at c
    choose z hz using fun i => exp_eq_one_iff.1 (c i)
    have u' : hqMem3 ℂ π *ᵥ s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ)) := mem_span_iff_functionals.2 fun φ => dual_comp_ratCast_mulVec φ π s ▸ hPiMem _
    have e : permutationTags ((M : ℝ) • countable_algebraicClosure_rat (matrixCentralizer z)) + hqMem3 ℂ π *ᵥ s = s := funext fun i => by
      have := mul_left_cancel₀ two_pi_I_ne_zero ((hz i).trans (mul_comm _ _))
      have hMNeZero : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
      simp [permutationTags, countable_algebraicClosure_rat, matrixCentralizer, ← this, splitting_map, dotProduct, mulVec, hqMem3, one_apply, apply_ite (Rat.cast : ℚ → ℂ), mul_assoc, ← Finset.mul_sum,
        sub_mul, hMNeZero]
    have m : permutationTags ((M : ℝ) • countable_algebraicClosure_rat (matrixCentralizer z)) ∈ G D ℂ 2 := eq_sub_of_add_eq e ▸ sub_mem u (mem_weightTwo_of_mem_span u')
    obtain ⟨γ, g1, g2⟩ := localShiftPoint z (((G D ℝ 2).smul_mem_iff (Nat.cast_ne_zero.2 M0.ne')).1 (funext fun i => ofReal_injective (by
      have := congrFun (mem_grade_iff2.1 m) i
      rw [← mapMatrix_grading ofRealHom, show ofRealHom.mapMatrix _ *ᵥ _ = _ from (complexify_mulVec2 _ _).symm] at this
      exact this.trans (by simp [permutationTags]))))
    exact ne ⟨γ, g1, _, u', by rw [show γ.1.map _ = _ from (complexify_intMatrix γ).symm, g2, complexify_unipotent, ← nu2, unipotent_mul m (mem_weightTwo_of_mem_span u'), e]⟩
  obtain ⟨m, f, f', f1, f2, n1, hDecomp⟩ := K.ind fun j => ((M : ℚ)⁻¹ • (1 - π)) i j
  have c0 := AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j))) m
  obtain ⟨p, g1, g2⟩ := ((K.eventually_mem_growth_space (Γ := Γ) (χ' := m • χ₀) f1 (add_mem (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) c0) fun x v => by
    rw [add_dotProduct, add_eq_right]
    show (((M : ℚ)⁻¹ • (1 - π)) *ᵥ x) i = 0
    rw [smul_mulVec, sub_mulVec, one_mulVec, hPiFix x v, sub_self, smul_zero]; rfl).and (K.eventually_mem_growth_space f2 c0 fun _ _ => rfl)).exists
  have z := isFrame_modularAction (unipotent_preserves_lie u) (unipotent_det_ne_zero u) y'.1 y
  obtain ⟨g, d, rfl⟩ := K.two _ _ _ z y'
  have hF1Bound := (f1.1.wt _ ⟨_, z⟩ g d).trans (f1.1.index s u B ⟨_, y⟩)
  have hF2Bound := (f2.1.wt _ ⟨_, z⟩ g d).trans (f2.1.index s u B ⟨_, y⟩)
  rw [pow_zero, mul_one] at hF1Bound hF2Bound
  refine ⟨_, _, f' _ • f - f _ • f', f', sub_mem (Submodule.smul_mem _ _ g1) (Submodule.smul_mem _ _ g2), g2, fun c => hi ?_,
    sub_eq_zero.2 (mul_comm _ _), hDecomp⟩
  rw [hF1Bound, hF2Bound, ratCast_vec_add, add_dotProduct, expTwoPiI_add] at c
  refine mul_right_cancel₀ (mul_ne_zero (expTwoPiI_ne_zero (splitting_map ℂ (m • χ₀) ⬝ᵥ s)) (mul_ne_zero (n1 B ⟨_, y⟩) (hDecomp B ⟨_, y⟩))) ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at c
  linear_combination -c
theorem FrameSeparationInputs.top (m : B ∈ frameDomain D μ₀) (S : HasSummableOrbitProductBound E B Λ c) : (∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (cosetFrameAction q B)‖}.Finite) ∧
    ∃ q₀ : Γ ⧸ Λ, ∀ q : Γ ⧸ Λ, ‖E (cosetFrameAction q B)‖ ≤ ‖E (cosetFrameAction q₀ B)‖ := by
  obtain ⟨u, hu, S⟩ := S
  have e := K.norm_eval_translate_pos m K.one2
  have f : ∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (cosetFrameAction q B)‖}.Finite := fun r hrPos8 =>
    (finite_setOf_ge_of_summable hu (r := (‖E (modularAction (local_rules 1) B)‖ * r) ^ c) (by positivity)).subset fun q v => by
      have := S 1 K.one2 q.out
      rw [one_mul, QuotientGroup.out_eq'] at this
      exact le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v e.le) c) this
  obtain ⟨q, hqMem, hqMax⟩ := exists_max_image _ (fun q : Γ ⧸ Λ => ‖E (cosetFrameAction q B)‖) (f ‖E (cosetFrameAction ((1 : Γ) : Γ ⧸ Λ) B)‖ (K.norm_eval_translate_pos m (A.1 _ (Subtype.prop _))))
    ⟨(1 : Γ), le_refl ‖E (cosetFrameAction _ B)‖⟩
  exact ⟨f, q, fun t => (le_total _ _).elim (hqMax t) fun v => v.trans hqMem⟩
omit K in
theorem translates_remain_inequivalent (y : IsAdaptedFrame2 D μ₀ μ B) (y' : IsAdaptedFrame2 D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) (q q' : Γ ⧸ Λ) :
    ∃ ν ν', IsAdaptedFrame2 D μ₀ ν (cosetFrameAction q B) ∧ IsAdaptedFrame2 D μ₀ ν' (cosetFrameAction q' B') ∧ ¬ Eqv D Γ ν' ν := by
  obtain ⟨ν, v, e, -⟩ := exists_frame_of_translate A y q
  obtain ⟨ν', v', -, e'⟩ := exists_frame_of_translate A y' q'
  refine ⟨ν, ν', v, v', fun ⟨γ, g, s, u, w⟩ => ne ⟨_, mul_mem (mul_mem q.out.2 g) (inv_mem q'.out.2), s, u, ?_⟩⟩
  have := aut_commutes_unipotent (a := hgZero2 ℝ q'.out.1⁻¹) (A.1 _ (inv_mem q'.out.2)) (mem_weightTwo_of_mem_span u)
  rw [complexify_intMatrix, nu2] at this
  show μ = (hgZero2 ℂ (q.out.1 * γ * q'.out.1⁻¹) * _) *ᵥ μ'
  rw [cast_integral_matrix_mul, cast_integral_matrix_mul, mul_assoc, this, e, w, e']
  simp only [mulVec_mulVec, mul_assoc]
omit A in
theorem FrameSeparationInputs.abelianProd {ι : Type} {T : Set ι} (t : T.Finite) {β : ι → Frame2 D μ₀} (h : ∀ i, ∃ p χ h R, h ∈ invariantCoefficientSpan E B₀ Λ p 0 χ ∧ R ∈ invariantCoefficientSpan E B₀ Λ p 0 χ ∧
    h B ≠ 0 ∧ h (β i) = 0 ∧ NonvanishingOnFrames R) : ∃ p χ h R, h ∈ invariantCoefficientSpan E B₀ Λ p 0 χ ∧ R ∈ invariantCoefficientSpan E B₀ Λ p 0 χ ∧ h B ≠ 0 ∧ (∀ i ∈ T, h (β i) = 0) ∧ NonvanishingOnFrames R := by
  induction T, t using Set.Finite.induction_on with
  | empty => exact ⟨0, 0, 1, 1, K.one_mem_growth_space, K.one_mem_growth_space, one_ne_zero, fun _ v => v.elim, fun _ _ => one_ne_zero⟩
  | @insert i T _ _ ih =>
    obtain ⟨p, χ, f, R, h1, r1, h2, h3, r2⟩ := ih
    obtain ⟨p', χ', f', R', hFirst, hDetIm, h2', hTLe, hCycleSum⟩ := h i
    have a := And.intro (K.mul_mem4 h1 hFirst) (K.mul_mem4 r1 hDetIm)
    rw [Nat.add_zero] at a
    exact ⟨_, _, _, _, a.1, a.2, mul_ne_zero h2 h2', forall_mem_insert.2 ⟨mul_eq_zero_of_right _ hTLe, fun q v =>
      mul_eq_zero_of_left (h3 q v) _⟩, fun B m => mul_ne_zero (r2 B m) (hCycleSum B m)⟩
theorem FrameSeparationInputs.exists_form_separating_points (y : IsAdaptedFrame2 D μ₀ μ B) (y' : IsAdaptedFrame2 D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) :
    ∃ k χ, ∃ F ∈ formSpan D μ₀ Γ k χ, F B ≠ 0 ∧ F B' = 0 := by
  obtain ⟨𝒳, x1, hX, kl⟩ := K.exists_finite_characters_separating_orbits A
  obtain ⟨c, S⟩ := K.scaleChain A x1
  obtain ⟨-, q₁, t₁⟩ := K.top A ⟨μ, y⟩ (S B ⟨μ, y⟩)
  have o : ∀ q : Γ ⧸ translationCharacterKernel D Γ 𝒳, IsAut2 D μ₀ (hgZero2 ℝ q.out.1) := fun q => A.1 _ q.out.2
  have n : ∀ B ∈ frameDomain D μ₀, ∀ q : Γ ⧸ translationCharacterKernel D Γ 𝒳, E (cosetFrameAction q B) ≠ 0 := fun B m q => K.ne _ (modularAction_mem_frameDomain (o q) m)
  obtain ⟨p, χ, h, R, h1, r1, h2, h3, r2⟩ := K.abelianProd (β := fun q => cosetFrameAction q B') ((K.top A ⟨μ', y'⟩ (S B' ⟨μ', y'⟩)).1 _
    (half_pos (norm_pos_iff.2 (n _ ⟨_, y'⟩ q₁)))) fun q => let ⟨ν, ν', v, v', w⟩ := translates_remain_inequivalent A y y' ne q₁ q; kl ν ν' _ _ v v' w
  obtain ⟨P, hP⟩ : ∃ P : ℕ, -(P : ℤ) ≤ p := ⟨p.natAbs, by omega⟩
  obtain ⟨C₁, c₁, b₁⟩ := (K.invariant_and_linear_approach_of_mem (K.mem_of_order_le r1 hP) ⟨μ, y⟩).2
  obtain ⟨C₂, c₂, b₂⟩ := (K.invariant_and_linear_approach_of_mem (K.mem_of_order_le h1 hP) ⟨μ', y'⟩).2
  obtain ⟨r, hrFirst, hrSecond⟩ := ((eventually_norm_product_lt_of_power_bounds (x := fun t => R (cosetFrameAction t B)) (x' := R (cosetFrameAction q₁ B')) c₁ c₂ (n _ ⟨_, y⟩) (n _ ⟨_, y'⟩) t₁ (fun t => b₁ _ (o t))
    (fun t => b₂ _ (o t)) h3 (r2 _ (modularAction_mem_frameDomain (o _) ⟨_, y'⟩)) h2).and (eventually_ge_atTop (2 * c))).exists
  choose Φ a1 a2 using fun j => K.tensorEval A (S _ K.fr) (K.pow_mul_pow_mem_of_order_le (m := P + r) hX r1 (by omega) j)
  choose Ψ b1 b2 using fun j => K.tensorEval A (S _ K.fr) (K.pow_mul_pow_mem_of_order_le (m := P + r) hX h1 (by omega) j)
  simp only [Pi.pow_apply, Pi.mul_apply] at a2 b2
  obtain ⟨j, w⟩ := exists_power_sum_cross_ne_zero (fun j => a2 j B ⟨_, y⟩) (fun j => a2 j B' ⟨_, y'⟩) (fun j => b2 j B ⟨_, y⟩) (fun j => b2 j B' ⟨_, y'⟩) hrFirst
  exact ⟨_, _, Φ j B' • Ψ j - Ψ j B' • Φ j, sub_mem (Submodule.smul_mem _ _ (b1 j)) (Submodule.smul_mem _ _ (a1 j)), w,
    sub_eq_zero.2 (mul_comm _ _)⟩
omit K A in
theorem mul_mem_form_space (h : f ∈ formSpan D μ₀ Γ k χ) (h' : f' ∈ formSpan D μ₀ Γ k' χ') : f * f' ∈ formSpan D μ₀ Γ (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a⟩, f', ⟨ψ', q', a'⟩, rfl⟩
  have := (coeffSpace_of_strong (strong_of_isForm q)).mul (coeffSpace_of_strong (strong_of_isForm q'))
  refine ⟨_, ⟨this.holo, fun μ B m => this.wt B ⟨μ, m⟩, fun γ v μ B m => congrArg₂ (· * ·) (q.inv γ v μ B m) (q'.inv γ v μ B m),
    fun s v μ B m => this.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v]⟩
  obtain ⟨C, b⟩ := q.bdd μ B m
  obtain ⟨C', b'⟩ := q'.bdd μ B m
  exact ⟨C * C', fun t v => (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) ((norm_nonneg _).trans (b t v)))⟩
theorem FrameSeparationInputs.closed_iff_and_separation : (∀ W, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) W ↔ Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (polynomialGrowthFunctions D μ₀) W ∧ MixedShimura2.hull2 (Eqv D Γ) W = W) ∧
    ∀ μ ∈ hermitianDomain2 D μ₀, ∀ T ⊆ hermitianDomain2 D μ₀, T.Finite → μ ∉ MixedShimura2.hull2 (Eqv D Γ) T → ∃ F ∈ forms2 D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0 := by
  refine ⟨fun W => ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, K.hull2 A h⟩, fun h => K.closed_forms_of_closed_growth_of_saturated A h.1 h.2⟩, fun μ u T t1 t2 ne => ?_⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨strong_of_isForm (p χ o).1, (p χ o).2⟩, q⟩
  choose! β y using K.ex
  obtain ⟨k, χ, F, a1, a2, a3⟩ : ∃ k χ, ∃ F ∈ formSpan D μ₀ Γ k χ, F (β μ) ≠ 0 ∧ ∀ t ∈ T, F (β t) = 0 := by
    refine t2.induction_on_subset _ ⟨0, 0, 1, Submodule.subset_span ⟨0, ⟨analyticOn_const, fun μ B m => (coefficientSpace.c 1).wt B ⟨μ, m⟩,
      fun _ _ _ _ _ => rfl, fun s v μ B m => (coefficientSpace.c 1).index s v B ⟨μ, m⟩, fun _ _ _ => ⟨1, fun _ _ => norm_one.le⟩⟩, fun _ _ => rfl⟩,
      one_ne_zero, fun _ v => v.elim⟩ ?_
    rintro t S v - - ⟨k, χ, F, a1, a2, a3⟩
    obtain ⟨k', χ', F', b1, b2, first_index_card_le_two_pow_T⟩ := K.exists_form_separating_points A (y μ u) (y t (t1 v)) fun w => ne ⟨t, v, w⟩
    exact ⟨_, _, _, mul_mem_form_space a1 b1, mul_ne_zero a2 b2, forall_mem_insert.2 ⟨mul_eq_zero_of_right _ first_index_card_le_two_pow_T, fun q w => mul_eq_zero_of_left (a3 q w) _⟩⟩
  obtain ⟨Ψ, c1, c2⟩ := K.forms2 a1
  exact ⟨Ψ, c1, mt (c2 μ _ (y μ u)).1 a2, fun t v => (c2 t _ (y t (t1 v))).2 (a3 t v)⟩
end MixedShimura3.productCoeff
