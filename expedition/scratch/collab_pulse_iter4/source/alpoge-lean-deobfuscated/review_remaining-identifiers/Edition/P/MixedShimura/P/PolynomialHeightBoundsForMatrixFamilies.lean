/- Reading edition
Defines entrywise bounds ‖f i‖ ≤ B i^k for families of scalars and matrices, proves
closure under algebraic and block operations, and assembles exponent bounds for heights of
translated period matrices.
-/

import P.Siegel.S.SiegelComparisonAndSliceStatements
import P.Siegel.E.ExplicitEstimateStatements
import P.AdditionalResults.T.TowerBoundsForReciprocalsAndTheta
import P.MixedShimura.P.ParabolicElementDecomposition
import P.MixedShimura.P.PairedMonodromyActions
import P.MixedShimura.E.EffectiveExponentBounds
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.N
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)
open MixedShimura2.Special2.MainReduction3 (imaginaryCornerShift hInitialBound3 EffectiveLiftStatement EffectiveReductionHeightStatement)
variable {g r : ℕ}

def NormBoundedByPower {ι E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (f : ι → E) : Prop := ∀ i, ‖f i‖ ≤ B i ^ k
def BoundedEntries {ι m n E : Type} [Norm E] (k : ℕ) (B : ι → ℝ) (F : ι → Matrix m n E) : Prop := ∀ p q, NormBoundedByPower k B fun i => F i p q
def BaseLowerBound {ι : Type} (R : ℕ) (B : ι → ℝ) : Prop := ∀ i, 2 ≤ B i ∧ (R : ℝ) ≤ B i
section
variable {ι E E' m n l k : Type} {B : ι → ℝ} [NormedRing E] [NormedRing E'] {f f' : ι → E} {a b c d R : ℕ}
theorem NormBoundedByPower.of_le2 {f' : ι → E'} (h : NormBoundedByPower a B f) (e : ∀ i, ‖f' i‖ ≤ ‖f i‖) : NormBoundedByPower a B f' := fun i => (e i).trans (h i)
theorem NormBoundedByPower.self (h : ∀ i, ‖f i‖ ≤ B i) : NormBoundedByPower 1 B f := fun i => by simpa using h i
theorem NormBoundedByPower.mul (h : NormBoundedByPower a B f) (h' : NormBoundedByPower b B f') : NormBoundedByPower (a + b) B fun i => f i * f' i := fun i => (norm_mul_le _ _).trans (by
  rw [pow_add]; exact mul_le_mul (h i) (h' i) (norm_nonneg _) ((norm_nonneg _).trans (h i)))
theorem NormBoundedByPower.pow {f : ι → ℝ} (h : NormBoundedByPower a B f) (c : ℕ) : NormBoundedByPower (a * c) B fun i => f i ^ c := fun i => by
  rw [norm_pow, pow_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (h i) c
theorem NormBoundedByPower.const_of_norm_le_one {x : E} (h : ‖x‖ ≤ 1) : NormBoundedByPower 0 B fun _ => x := fun _ => by rwa [pow_zero]
theorem BoundedEntries.congr {F F' : ι → Matrix m n E} (h : BoundedEntries a B F) (e : ∀ i, F' i = F i) : BoundedEntries a B F' := by rwa [funext e]
theorem BoundedEntries.neg2 {F : ι → Matrix m n E} (h : BoundedEntries a B F) : BoundedEntries a B fun i => -F i := fun p q =>
  (h p q).of_le2 fun _ => (norm_neg _).le
theorem BoundedEntries.translateWitt {F : ι → Matrix m n E} (h : BoundedEntries a B F) : BoundedEntries a B fun i => (F i)ᵀ := fun p q => h q p
theorem BoundedEntries.sub' {F : ι → Matrix m n E} (h : BoundedEntries a B F) (x : l → m) (y : k → n) : BoundedEntries a B fun i => (F i).submatrix x y :=
  fun _ _ => h _ _
theorem BoundedEntries.map {F : ι → Matrix m n E} (h : BoundedEntries a B F) {φ : E → E'} (e : ∀ x, ‖φ x‖ ≤ ‖x‖) : BoundedEntries a B fun i => (F i).map φ :=
  fun p q => (h p q).of_le2 fun _ => e _
theorem BoundedEntries.zero9 : BoundedEntries 0 B fun _ => (0 : Matrix m n E) := fun _ _ => NormBoundedByPower.const_of_norm_le_one (norm_zero.trans_le zero_le_one)
theorem BoundedEntries.one2 [DecidableEq m] [NormOneClass E] : BoundedEntries 0 B fun _ => (1 : Matrix m m E) := fun p q => NormBoundedByPower.const_of_norm_le_one (by
  rw [Matrix.one_apply]; split_ifs <;> simp)
theorem BoundedEntries.symplectic_form {E : Type} [NormedCommRing E] [NormOneClass E] : BoundedEntries 0 B fun _ => J (Fin g) E := by
  rintro (p | p) (q | q)
  exacts [BoundedEntries.zero9 p q, BoundedEntries.one2.neg2 p q, BoundedEntries.one2 p q, BoundedEntries.zero9 p q]
theorem BoundedEntries.smul {F : ι → Matrix m n E} (h : BoundedEntries a B F) {x : E} (e : ‖x‖ ≤ 1) : BoundedEntries (0 + a) B fun i => x • F i := fun p q =>
  (NormBoundedByPower.const_of_norm_le_one e).mul (h p q)
theorem BoundedEntries.of_entrywise_bound {F : ι → Matrix m n E} {K : ι → ℝ} (h : NormBoundedByPower a B K) (e : ∀ i, Control (K i) (F i)) :
    BoundedEntries a B F := fun p q => h.of_le2 fun i => (e i p q).trans (le_abs_self _)
theorem BoundedEntries.map_re {F : ι → Matrix m n ℂ} (h : BoundedEntries a B F) : BoundedEntries a B fun i => (F i).map re := h.map abs_re_le_norm
theorem BoundedEntries.map_im {F : ι → Matrix m n ℂ} (h : BoundedEntries a B F) : BoundedEntries a B fun i => (F i).map im := h.map abs_im_le_norm
theorem BoundedEntries.local_rules {F : ι → Matrix m n ℝ} (h : BoundedEntries a B F) : BoundedEntries a B fun i => local_rules (F i) := h.map fun x => (norm_real x).le
theorem BoundedEntries.rowSchedule {F : ι → Matrix m n E} (h : BoundedEntries a B F) (e : a ≤ 65536 := by decide) :
    ∃ c ≤ 65536, ∀ i, Control (B i ^ c) (F i) := ⟨a, e, fun i p q => h p q i⟩
variable (hB : BaseLowerBound R B)
include hB
theorem NormBoundedByPower.mono (h : NormBoundedByPower a B f) (e : a ≤ b) : NormBoundedByPower b B f := fun i =>
  (h i).trans (pow_le_pow_right₀ (one_le_two.trans (hB i).1) e)
theorem NormBoundedByPower.const_of_norm_le_nat (x : E) (c : ℕ) (h : ‖x‖ ≤ c := by norm_num) : NormBoundedByPower c B fun _ => x := fun i =>
  h.trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two (hB i).1 c))
theorem NormBoundedByPower.const (x : ℝ) (h0 : 0 ≤ x) (h : x ≤ R) : NormBoundedByPower 1 B fun _ => x := NormBoundedByPower.self fun i =>
  (Real.norm_of_nonneg h0).trans_le (h.trans (hB i).2)
theorem NormBoundedByPower.base7 : NormBoundedByPower 1 B B := NormBoundedByPower.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i).1)).le
theorem NormBoundedByPower.add (h : NormBoundedByPower a B f) (h' : NormBoundedByPower b B f') : NormBoundedByPower (a + b + 1) B fun i => f i + f' i := fun i => by
  have a1 := h.mono hB (Nat.le_add_right a b) i
  have a2 := h'.mono hB (Nat.le_add_left b a) i
  refine (norm_add_le _ _).trans ?_
  rw [pow_succ]
  nlinarith [(hB i).1, (norm_nonneg _).trans a1]
theorem BoundedEntries.from_blocks {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} {F₃ : ι → Matrix l n E} {F₄ : ι → Matrix l k E}
    (h₁ : BoundedEntries a B F₁) (h₂ : BoundedEntries b B F₂) (h₃ : BoundedEntries c B F₃) (h₄ : BoundedEntries d B F₄) :
    BoundedEntries (a + b + c + d) B fun i => fromBlocks (F₁ i) (F₂ i) (F₃ i) (F₄ i) := by
  rintro (p | p) (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega), (h₃ p q).mono hB (by omega), (h₄ p q).mono hB (by omega)]
theorem BoundedEntries.from_cols2 {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix m k E} (h₁ : BoundedEntries a B F₁) (h₂ : BoundedEntries b B F₂) :
    BoundedEntries (a + b) B fun i => fromCols (F₁ i) (F₂ i) := by
  rintro p (q | q)
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem BoundedEntries.stackRows {F₁ : ι → Matrix m n E} {F₂ : ι → Matrix k n E} (h₁ : BoundedEntries a B F₁) (h₂ : BoundedEntries b B F₂) :
    BoundedEntries (a + b) B fun i => fromRows (F₁ i) (F₂ i) := by
  rintro (p | p) q
  exacts [(h₁ p q).mono hB (by omega), (h₂ p q).mono hB (by omega)]
theorem BoundedEntries.add {F F' : ι → Matrix m n E} (h : BoundedEntries a B F) (h' : BoundedEntries b B F') : BoundedEntries (a + b + 1) B fun i => F i + F' i :=
  fun p q => NormBoundedByPower.add hB (h p q) (h' p q)
theorem BoundedEntries.sub2 {F F' : ι → Matrix m n E} (h : BoundedEntries a B F) (h' : BoundedEntries b B F') : BoundedEntries (a + b + 1) B fun i => F i - F' i :=
  (BoundedEntries.add hB h h'.neg2).congr fun _ => sub_eq_add_neg _ _
theorem BoundedEntries.mul [Fintype n] {F : ι → Matrix m n E} {F' : ι → Matrix n k E} (h : BoundedEntries a B F) (h' : BoundedEntries b B F')
    (e : Fintype.card n ≤ R := by simp only [Fintype.card_sum, Fintype.card_fin]; omega) :
    BoundedEntries (a + b + 1) B fun i => F i * F' i := fun p q i => by
  refine (norm_sum_le_of_le Finset.univ fun x _ => (h p x).mul (h' x q) i).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_succ', Finset.card_univ]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 e).trans (hB i).2) (pow_nonneg (zero_le_two.trans (hB i).1) _)
theorem BoundedEntries.hcLe2 {τ : ι → CoordinateFamily g} (h : BoundedEntries a B τ) (h' : BoundedEntries b B fun i => ((τ i).map Complex.im)⁻¹) (e : g + 1 ≤ R := by omega) :
    BoundedEntries (5 * (a + b + 1)) B fun i => hcLe2 (τ i) := fun p q => (BoundedEntries.from_blocks hB (h.map_re.mul hB h')
  (h.map_im.add hB ((h.map_re.mul hB h').mul hB h.map_re)).neg2 h' (h'.mul hB h.map_re).neg2 p q).mono hB (by omega)
theorem BoundedEntries.grid_corner_smul_one {x : ι → ℂ} (h : NormBoundedByPower a B x) : BoundedEntries (0 + 0 + 0 + (a + 0)) B fun i => idempotent_combination_mul g (x i • (1 : CoordinateFamily r)) :=
  (BoundedEntries.from_blocks hB BoundedEntries.zero9 BoundedEntries.zero9 BoundedEntries.zero9 fun p q => h.mul (BoundedEntries.one2 p q)).sub' _ _
theorem BoundedEntries.exists_point5 {τ : ι → CoordinateFamily g} (h : ∀ i, τ i ∈ siegelProof g ∧ Control (B i) (Siegel2.hcLe2 (τ i))) (e : g + 1 ≤ R := by omega) :
    BoundedEntries (1 + 1 * 2) B τ := BoundedEntries.of_entrywise_bound ((NormBoundedByPower.const hB ((g : ℝ) + 1) (by positivity) (by exact_mod_cast e)).mul
  ((NormBoundedByPower.base7 hB).pow 2)) fun i => entryBound_period _ (h i).1 _ (one_le_two.trans (hB i).1) (h i).2
end
theorem hcBound3 : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by norm_num
theorem hDivUpper : ‖(2 * I)⁻¹‖ ≤ 1 := by norm_num
theorem hR5 : ‖(2 : ℝ)⁻¹‖ ≤ 1 := by norm_num
theorem hTwoLe7 : ‖(2 : ℚ)⁻¹‖ ≤ 1 := by rw [← Rat.norm_cast_real]; norm_num
theorem base_le_pow_of_two_le {B : ℝ} {R : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R) (h : 2 ≤ B) : B ≤ B ^ R ∧ 2 ≤ B ^ R ∧ (R : ℝ) ≤ B ^ R :=
  have a := le_self_pow₀ (one_le_two.trans h) (lt_of_lt_of_le (by norm_num) hR).ne'
  ⟨a, h.trans a, le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h R)⟩
theorem mul_le_tower_of_le_65536 {R c : ℕ} (hR : GrowthBounds.ScaleAtLeast65536 R) (h : c ≤ 65536) : R * c ≤ GrowthBounds.E 1 R :=
  GrowthBounds.le_E_one_of_Le hR (GrowthBounds.Le.mul (GrowthBounds.Le.pairSub le_rfl) (GrowthBounds.Le.of_nat2 h))

theorem polynomial_bound_statement_of_inputs (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) : EffectiveLiftStatement := by
  intro g r R₀ hF₀
  have hl := hF₀.lin
  let ι := {x : ℝ × Point3 (g + r) × ℝ // x.2.1 ∈ heightSubmodule (g + r) ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ |x.1| ≤ x.2.2 ∧ Control x.2.2 (imagPartMatrix x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : BaseLowerBound R₀ B := fun i => i.2.2.1
  let T : ι → CoordinateFamily (g + r) := fun i => imaginaryCornerShift i.1.1 i.1.2.1
  have p1 : BoundedEntries _ B T := (BoundedEntries.exists_point5 hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (BoundedEntries.grid_corner_smul_one hB (NormBoundedByPower.self fun i => by simpa using i.2.2.2.1))
  have p2 : BoundedEntries _ B fun i => tau2 (T i) := p1.sub' _ _
  have hStep16 : BoundedEntries _ B fun i => ((tau2 (T i)).map im)⁻¹ := BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) fun i => by
    rw [show tau2 (T i) = tau2 (sym i.1.2.1) from tau_add_corner _ _]
    refine inv_bound_of_coord_sq_le (mem_mixed_of_mem_siegel i.2.1).2.2 (zero_le_two.trans (hB i).1) fun x a => ?_
    have := sq_le_of_imag_bound l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [append_zero_quadratic_form, Fin.append_left] at this
  have hLowerBounded : BoundedEntries _ B fun i => traceOrthogonalCenter (T i) := p1.sub' _ _
  have hUnitBounded : BoundedEntries _ B fun i => lowerUnit (T i) := BoundedEntries.stackRows hB (hLowerBounded.map_re.sub2 hB (p2.map_re.mul hB (hStep16.mul hB hLowerBounded.map_im))) (hStep16.mul hB hLowerBounded.map_im).neg2
  have hBudgetBounded : BoundedEntries _ B fun i => local_rules (lowerUnit (T i)).toRows₂ := BoundedEntries.local_rules fun p q => hUnitBounded (.inr p) q
  have hSubspaceBounded : BoundedEntries _ B fun i => hSignSq (T i) := (p1.sub' _ _).add hB (((hBudgetBounded.translateWitt.mul hB hLowerBounded).add hB (hLowerBounded.translateWitt.mul hB hBudgetBounded)).smul hcBound3)
  obtain ⟨c, k₁, hc⟩ := (BoundedEntries.from_blocks hB (BoundedEntries.from_blocks hB p1 BoundedEntries.zero9 BoundedEntries.zero9 hSubspaceBounded) BoundedEntries.zero9 BoundedEntries.zero9
    (BoundedEntries.from_cols2 hB (p2.hcLe2 hB hStep16).local_rules hUnitBounded.local_rules)).rowSchedule
  refine ⟨R₀ * c, mul_le_tower_of_le_65536 hF₀.hundred_le_lam k₁, fun lam w hw => ⟨add_corner_mem_mixed (mem_mixed_of_mem_siegel hw) (isSymm_smul_one _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [imaginaryCornerShift, imaginaryCornerShift, sym_action_eq hSum8 γ w hw, (action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hγ (mem_mixed_of_mem_siegel hw)).2.2 _ (isSymm_smul_one _)]
  · have b := base_le_pow_of_two_le hF₀.hundred_le_lam h1
    have := hc ⟨(lam, w, B ^ R₀), hw, b.2, h2.trans b.1, bound_mono8 h3 b.1⟩
    rw [pow_mul]
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem exists_exponent_shifted_height_bound (l1 : coefficientNorm2) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (g r R₀ : ℕ) (hF₀ : IsSufficientlyLarge (g + r) R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
    ∀ T ∈ siegelBlockMatrices g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    upImagPosSemidef lam T → Control B (inducedMap T) → Control (B ^ c) (hcLe2 (up (lam + 1) T)) := by
  have hl := hF₀.lin
  let ι := {x : ℝ × CoordinateFamily (g + r) × ℝ // x.2.1 ∈ siegelBlockMatrices g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧
    |x.1 + 1| ≤ x.2.2 ∧ upImagPosSemidef x.1 x.2.1 ∧ Control x.2.2 (inducedMap x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : BaseLowerBound R₀ B := fun i => i.2.2.1
  let T : ι → CoordinateFamily (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, Control (B i) (toSubmodule2 I (local_rules (hcLe2 (tau2 (T i)))) (I • local_rules (lowerUnit (T i)) - local_rules (hcLe2 (tau2 (T i)) * lowerUnit (T i)))
      ((2 * I) • hSignSq (T i) - (2 : ℂ)⁻¹ • local_rules (scaledBoxBudget (lowerUnit (T i)) (hcLe2 (tau2 (T i)) * lowerUnit (T i))))) := fun i =>
    (hPullData g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have b1 : ∀ i, Control (B i) (hcLe2 (tau2 (T i))) := fun i p q => by
    have := hg i (e3 g r (.inl p)) (e3 g r (.inl q))
    rw [(toSubmodule_blocks_apply _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : BoundedEntries _ B fun i => hcLe2 (tau2 (T i)) := BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) b1
  have p2 : BoundedEntries _ B fun i => tau2 (T i) := BoundedEntries.exists_point5 hB fun i => ⟨i.2.1.2, b1 i⟩
  have hStep16 : BoundedEntries _ B fun i => lowerUnit (T i) := BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (e3 g r (.inl p)) (e3 g r (.inr (.inr q))))
    rw [(toSubmodule_blocks_apply _ _ _ _).2.1] at this
    simpa [local_rules] using this
  have hLowerBounded : BoundedEntries _ B fun i => (2 * I) • hSignSq (T i) - (2 : ℂ)⁻¹ • local_rules (scaledBoxBudget (lowerUnit (T i)) (hcLe2 (tau2 (T i)) * lowerUnit (T i))) :=
    BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) fun i p q => by
      have := hg i (e3 g r (.inr (.inl p))) (e3 g r (.inr (.inr q)))
      rwa [(toSubmodule_blocks_apply _ _ _ _).2.2] at this
  have hUnitBounded := p1.mul hB hStep16
  have hBudgetBounded : BoundedEntries _ B fun i => scaledBoxBudget (lowerUnit (T i)) (hcLe2 (tau2 (T i)) * lowerUnit (T i)) :=
    ((hUnitBounded.translateWitt.mul hB BoundedEntries.symplectic_form).mul hB hStep16).sub2 hB ((hStep16.translateWitt.mul hB BoundedEntries.symplectic_form).mul hB hUnitBounded)
  have hSubspaceBounded : BoundedEntries _ B fun i => hSignSq (T i) := ((hLowerBounded.add hB (hBudgetBounded.local_rules.smul hcBound3)).smul hDivUpper).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have hBoundedProd : BoundedEntries _ B fun i => periodGraphQuotient (tau2 (T i)) * local_rules (lowerUnit (T i)) := (BoundedEntries.from_cols2 hB BoundedEntries.one2 p2.neg2).mul hB hStep16.local_rules
  have hBoundedRows : BoundedEntries _ B fun i => local_rules (lowerUnit (T i)).toRows₂ := BoundedEntries.local_rules fun p q => hStep16 (.inr p) q
  have hEntryBound19 : BoundedEntries _ B fun i => point2 (tau2 (T i)) (lowerUnit (T i)) (hSignSq (T i)) :=
    (BoundedEntries.from_blocks hB p2 hBoundedProd hBoundedProd.translateWitt (hSubspaceBounded.sub2 hB (((hBoundedRows.translateWitt.mul hB hBoundedProd).add hB (hBoundedProd.translateWitt.mul hB hBoundedRows)).smul hcBound3))).sub' _ _
  have hBounded24 : BoundedEntries _ B fun i => up (i.1.1 + 1) (T i) := (hEntryBound19.congr fun i => ((base_ad_cube_mul_vec g r).1 _ i.2.1).1.symm).add hB
    (BoundedEntries.grid_corner_smul_one hB (NormBoundedByPower.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  have n1 := NormBoundedByPower.const hB ((g + r : ℕ) : ℝ) (Nat.cast_nonneg _) (Nat.cast_le.2 hF₀.s)
  have hBounded25 : BoundedEntries _ B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := BoundedEntries.of_entrywise_bound
    ((NormBoundedByPower.const_of_norm_le_nat hB 1 1).add hB ((NormBoundedByPower.base7 hB).mul ((NormBoundedByPower.const_of_norm_le_nat hB 2 2).add hB ((NormBoundedByPower.const_of_norm_le_nat hB 2 2).mul (n1.mul
      (n1.mul ((NormBoundedByPower.base7 hB).pow _))))))) fun i =>
    inverse_imag_bound_of_succ l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i).1) (pow_nonneg (zero_le_two.trans (hB i).1) _) (b1 i)
      fun p q => hBounded24.map_im p q i
  obtain ⟨c', k₁, hc'⟩ := (hBounded24.hcLe2 hB hBounded25).rowSchedule
  refine ⟨R₀ * c', mul_le_tower_of_le_65536 hF₀.hundred_le_lam k₁, fun T h1 lam B h2 h3 h4 h5 => ?_⟩
  have b := base_le_pow_of_two_le hF₀.hundred_le_lam h2
  rw [pow_mul]
  exact hc' ⟨(lam, T, B ^ R₀), h1, b.2, h3.trans b.1, h4, bound_mono8 h5 b.1⟩

theorem exists_exponent_translated_height_bound (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (g r R₀ : ℕ) (hF₀ : IsSufficientlyLarge (g + r) R₀) :
    ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧ ∀ T ∈ siegelBlockMatrices g r, ∀ (lam B : ℝ)
    (γ : SubFamily (g + r)), FixesLowVectors γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ siegelProof (g + r) → Control B (inducedMap (act2 γ.1 T)) →
    Control (B ^ c) (hcLe2 (act2 γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, k₁, H⟩ := exists_exponent_shifted_height_bound l1 base_ad_cube_mul_vec hPullData g r R₀ hF₀
  refine ⟨c, k₁, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hγ hT
  have := (arithmeticAction_mem_and_inv_cancel routing_lower_bound γ h3).1
  rw [up, a3 _ (isSymm_smul_one _)] at this ⊢
  exact H _ a1 lam B h1 h2 (upImagPosSemidef_of_mem this) h4

theorem exists_bounded_symplectic_multiplier (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hInput39 : ExplicitReducedMetricBounds) (g : ℕ) {c : ℝ} (hc : 0 < c) (R₀ : ℕ) (hR₀ : GrowthBounds.ScaleAtLeast65536 R₀)
    (hg₀ : g ≤ R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ K : ℝ, K ≤ GrowthBounds.E 3 R₀ ∧ 1 ≤ K ∧ ∀ τ ∈ siegelProof g,
    ∀ (γ : SubFamily g) (B : ℝ), 1 ≤ B → Control B (hcLe2 τ) → IsReduced3 c (act2 γ.1 τ) → Control (K * B) (repMatrix ℝ γ) := by
  obtain ⟨c', k₁, h', hInput39⟩ := hInput39 g c hc R₀ hR₀ hg₀ hc₀
  have hRatioPos : 0 < c⁻¹ / c' := by positivity
  have hInvDivPos : 0 < c'⁻¹ / c' := by positivity
  refine ⟨1 + c⁻¹ / c' + c'⁻¹ / c', (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.AbsLe.pairSub (j := j) (inv_nonneg.2 h'.le) (GrowthBounds.real_le_E_of_le_E (k := 2) k₁)
    have b1 := fun j => GrowthBounds.AbsLe.pairSub (j := j) (inv_nonneg.2 hc.le) (GrowthBounds.real_le_E_of_le_base 2 hc₀)
    refine GrowthBounds.real_le_E_of_le_E (GrowthBounds.real_le_E_succ_of_abs_le (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.AbsLe.isBetweenAt_of_affine
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), by linarith, fun τ hτ γ B hB hb hr => ?_⟩
  clear k₁ hc₀ hg₀ hR₀
  obtain ⟨⟨-, -, hFrameIm, -⟩, -⟩ := hInput39 _ hr
  have hImPos : ∀ i, 0 < (act2 γ.1 τ i i).im := fun i => hc.trans_le (hr.2.1 i)
  have yb : ∀ i, (act2 γ.1 τ i i).im ≤ c'⁻¹ * B := fun i => by
    have e : repMatrix ℝ γ *ᵥ repMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = Pi.single (.inl i) 1 := by
      rw [mulVec_mulVec, ← repMatrix_mul2, mul_inv_cancel, repMatrix_one, one_mulVec]
    obtain ⟨a, ha⟩ : ∃ a, γ⁻¹.1 a (.inl i) ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [show repMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1 = 0 from funext fun a => by simp only [mulVec_single_one, col_apply, repMatrix, map_apply, h0, Int.cast_zero, Pi.zero_apply], mulVec_zero] at e
      simpa using congrFun e (.inl i)
    have a1 := (coord_sq_le_hodge_form l1 τ hτ B hb (repMatrix ℝ γ⁻¹ *ᵥ Pi.single (.inl i) 1) a).2
    rw [← hodge_form_action_invariant routing_lower_bound γ τ hτ, e, hodge_form_single, mulVec_single_one] at a1
    have a2 : (1 : ℝ) ≤ (γ⁻¹.1 a (.inl i) : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs ha)
    have a3 : c' * extendModuli (act2 γ.1 τ) (.inl i) (.inl i) ≤ (act2 γ.1 τ i i).im⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) h'.le).trans (hFrameIm (.inl i) (.inl i))
    have hCLe : c' ≤ B * (act2 γ.1 τ i i).im⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_left (a2.trans a1) h'.le, mul_le_mul_of_nonneg_left a3 (zero_le_one.trans hB)]
    rw [← div_eq_mul_inv, le_div_iff₀ (hImPos i)] at hCLe
    rwa [le_inv_mul_iff₀ h']
  have hEntryBound19 : Control ((1 + c⁻¹ / c' + c'⁻¹ / c') * B) (extendModuli (act2 γ.1 τ)) := by
    rintro (i | i) j
    · have := (le_div_iff₀' h').2 ((hFrameIm (.inl i) j).trans (inv_anti₀ hc (hr.2.1 i)))
      exact this.trans (by nlinarith)
    · have := (le_div_iff₀' h').2 ((hFrameIm (.inr i) j).trans (yb i))
      exact this.trans (by rw [mul_div_right_comm]; nlinarith)
  have hBounded24 := entryBound_J_mul2 _ _ hEntryBound19
  rw [extendModuli, mul_neg, ← mul_assoc, J_squared, neg_one_mul, neg_neg] at hBounded24
  have := entryBound_of_form_comparison l1 τ _ hr.1 _ 1 (repMatrix ℝ γ) zero_le_one (fun p q => (hb p q).trans (by nlinarith)) hBounded24
    (fun x => by rw [hodge_form_action_invariant routing_lower_bound γ τ hτ, one_pow, one_mul]) 1 le_rfl
  rwa [one_mul, mul_one] at this

theorem reduced_bound_statement_of_inputs (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (hInput39 : ExplicitReducedMetricBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) : EffectiveReductionHeightStatement := by
  intro g r c hc R₁ hF₁ hc₁
  obtain ⟨K, k₀, hK, H⟩ := exists_bounded_symplectic_multiplier l1 routing_lower_bound hInput39 g hc R₁ hF₁.hundred_le_lam hF₁.le_of_restriction hc₁
  have hF₀ := hF₁.up 3
  rw [← GrowthBounds.E_comp 1 3]
  generalize GrowthBounds.E 3 R₁ = R₀ at k₀ hF₀ ⊢
  have hl := hF₀.lin
  let ι := {x : CoordinateFamily (g + r) × SubFamily (g + r) × ℝ // x.1 ∈ siegelBlockMatrices g r ∧ (2 ≤ x.2.2 ∧ R₀ ≤ x.2.2) ∧ hInitialBound3 x.2.2 x.1 ∧ FixesLowVectors x.2.1 ∧
    IsReducedMixedPoint c (act2 x.2.1.1 x.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : BaseLowerBound R₀ B := fun i => i.2.2.1
  choose γ₀ b s e1 e2 e3 hDivEq8 using fun i : ι => exists_parabolic_decomposition routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec i.2.2.2.2.1 i.2.1
  have p1 : BoundedEntries _ B fun i => repMatrix ℝ (γ₀ i) := BoundedEntries.of_entrywise_bound ((NormBoundedByPower.const hB K (by linarith) k₀).mul (NormBoundedByPower.base7 hB)) fun i =>
    H _ i.2.1.2 _ _ (one_le_two.trans (hB i).1) i.2.2.2.1.1 (by have := i.2.2.2.2.2.2.1; rwa [e2 i] at this)
  have p2 := p1.mul hB (BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) fun i : ι => i.2.2.2.1.2.1)
  have hStep16 : BoundedEntries _ B fun i => realMatrix (b i) := ((BoundedEntries.of_entrywise_bound (F := fun i : ι => lowerUnit (act2 i.1.2.1.1 i.1.1)) (NormBoundedByPower.const_of_norm_le_nat hB 1 1)
    fun i => i.2.2.2.2.2.2.2.1).sub2 hB p2).congr e3
  have hLowerBounded : BoundedEntries _ B fun i => (hSignSq (act2 i.1.2.1.1 i.1.1)).map re := BoundedEntries.of_entrywise_bound (NormBoundedByPower.const_of_norm_le_nat hB 1 1) fun i => i.2.2.2.2.2.2.2.2
  have hUnitBounded : BoundedEntries _ B fun i => realMatrix (s i) := ((hLowerBounded.sub2 hB (BoundedEntries.of_entrywise_bound (NormBoundedByPower.base7 hB) fun i : ι => i.2.2.2.1.2.2).map_re).sub2 hB
    ((((p2.translateWitt.mul hB BoundedEntries.symplectic_form).mul hB hStep16).sub2 hB ((hStep16.translateWitt.mul hB BoundedEntries.symplectic_form).mul hB p2)).smul hR5)).congr hDivEq8
  have hEntryBound19 : BoundedEntries _ B fun i => intToRat (γ₀ i).1 := fun p q => (p1 p q).of_le2 fun i =>
    ((Int.norm_cast_rat _).trans (Int.norm_cast_real _).symm).le
  have hBounded25 : BoundedEntries _ B b := fun p q => (hStep16 p q).of_le2 fun i => (Rat.norm_cast_real _).ge
  have hBoundedS : BoundedEntries _ B s := fun p q => (hUnitBounded p q).of_le2 fun i => (Rat.norm_cast_real _).ge
  have hBoundedMul := hBounded25.translateWitt.mul hB (BoundedEntries.symplectic_form (g := g) (E := ℚ))
  have hBoundedSub : BoundedEntries _ B fun i => jacobiBlockMatrix (intToRat (γ₀ i).1) (b i) (s i) := BoundedEntries.sub' (BoundedEntries.from_blocks hB hEntryBound19 (BoundedEntries.from_cols2 hB BoundedEntries.zero9 hBounded25)
    (BoundedEntries.stackRows hB (hBoundedMul.mul hB hEntryBound19).neg2 BoundedEntries.zero9)
    (BoundedEntries.from_blocks hB BoundedEntries.one2 (hBoundedS.sub2 hB ((hBoundedMul.mul hB hBounded25).smul hTwoLe7)) BoundedEntries.zero9 BoundedEntries.one2)) _ _
  have hBoundedCoord : BoundedEntries _ B fun i => i.1.2.1.1 := fun p q => ((hBoundedSub.congr e1) p q).of_le2 fun i => (Int.norm_cast_rat _).ge
  have hBoundedInv : BoundedEntries _ B fun i => i.1.2.1⁻¹.1 := (BoundedEntries.symplectic_form.neg2.mul hB hBoundedCoord.translateWitt).mul hB BoundedEntries.symplectic_form
  obtain ⟨e, k₁, he⟩ := (BoundedEntries.from_cols2 hB hBoundedCoord hBoundedInv).rowSchedule
  refine ⟨R₀ * e, mul_le_tower_of_le_65536 hF₀.hundred_le_lam k₁, fun T h1 γ B h2 h3 h4 h5 => ?_⟩
  have x := base_le_pow_of_two_le hF₀.hundred_le_lam h2
  have := he ⟨(T, γ, B ^ R₀), h1, x.2, ⟨bound_mono8 h3.1 x.1, bound_mono8 h3.2.1 x.1, bound_mono8 h3.2.2 x.1⟩, h4, h5⟩
  rw [pow_mul]
  exact ⟨fun p q => this p (.inl q), fun p q => this p (.inr q)⟩

theorem conjugated_element_height_bound (routing_lower_bound : GramDeterminantBounds) (gram_bound_holds : SiegelQuadraticNormComparisons) (G R₀ : ℕ) (hF₀ : IsSufficientlyLarge G R₀) : ∃ C : ℝ, C ≤ GrowthBounds.E 1 R₀ ∧
    1 ≤ C ∧ ∀ τ ∈ siegelProof G, ∀ τ' ∈ siegelProof G, ∀ (α α' κ : SubFamily G) (B K : ℝ),
    1 ≤ K → Control B (hcLe2 (act2 α.1 τ)) → Control B (hcLe2 (act2 α'.1 τ')) → Eqv K τ' (act2 κ.1 τ) → Control (C * B * K) (α' * κ * α⁻¹).1 := by
  obtain ⟨C, k₁, hC, E⟩ := gram_bound_holds G R₀ hF₀.hundred_le_lam hF₀.s
  have am : ∀ (γ : SubFamily G), ∀ τ ∈ siegelProof G, act2 γ.1 τ ∈ siegelProof G := fun γ τ h => by
    rw [(routing_lower_bound G).1]; exact (((routing_lower_bound G).2.2.2 _ ((routing_lower_bound G).2.1 γ).1).2 τ h).1
  refine ⟨C, k₁, hC, fun τ h τ' h' α α' κ B K hK b1 b2 e p q => ?_⟩
  have := ((E _ (am α τ h)).2.2.2 _ (am α' τ' h')).1 B K (repMatrix ℝ (α' * κ * α⁻¹)) (by linarith) b1 b2 (fun x => ?_) p q
  · rw [Int.norm_eq_abs]; exact this
  have a1 := (E τ h).1 α (repMatrix ℝ α⁻¹ *ᵥ x)
  rw [mulVec_mulVec, ← repMatrix_mul2, mul_inv_cancel, repMatrix_one, one_mulVec] at a1
  rw [repMatrix_mul2, repMatrix_mul2, ← mulVec_mulVec, ← mulVec_mulVec, (E τ' h').1, a1]
  have a2 : quadraticForm3 τ' _ ≤ K * quadraticForm3 (act2 κ.1 τ) _ := (e (repMatrix ℝ κ *ᵥ repMatrix ℝ α⁻¹ *ᵥ x)).2
  rw [(E τ h).1] at a2
  exact a2.trans (mul_le_mul_of_nonneg_right (by nlinarith) (quadratic_form_nonneg τ h _))

theorem exists_exponent_dominating_expression (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) (R₀ : ℕ) (hR₀ : GrowthBounds.ScaleAtLeast65536 R₀) (k₀ : c₀ ≤ R₀) (k₁ : c₁ ≤ R₀) (k₂ : c₂ ≤ R₀)
    (k₄ : c₄ ≤ R₀) (h0 : 0 ≤ C) (hCLe23 : C ≤ R₀) : ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧ ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : BaseLowerBound 0 fun i : {X : ℝ // 2 ≤ X} => i.1 := fun i => ⟨i.2, Nat.cast_zero.trans_le (zero_le_two.trans i.2)⟩
  have x := NormBoundedByPower.base7 hB
  have w := x.pow c₁
  have y := (((NormBoundedByPower.const_of_norm_le_nat hB (c₂ : ℝ) c₂).mul (((((x.add hB w).pow c₀).add hB (x.mul w))).add hB (NormBoundedByPower.const_of_norm_le_nat hB 1 1))).add hB
    ((NormBoundedByPower.const_of_norm_le_nat hB 4 4).mul ((w.add hB ((NormBoundedByPower.const_of_norm_le_nat hB 2 2).mul x)).add hB (NormBoundedByPower.const_of_norm_le_nat hB 2 2)))).add hB
    (NormBoundedByPower.const_of_norm_le_nat hB C R₀ ((Real.norm_of_nonneg h0).trans_le hCLe23))
  have hc := (NormBoundedByPower.const_of_norm_le_nat hB 2 2).mul (y.add hB (y.pow c₄))
  refine ⟨_, ?_, fun X Y hX e =>
    (congrArg (fun Y => 2 * (Y + Y ^ c₄)) e).trans_le ((le_abs_self _).trans (hc ⟨X, hX⟩))⟩
  exact (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 k₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 k₁)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 k₂)
    have hTowerLe := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 k₄)
    have hTowerLeRefl := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 (le_refl R₀))
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact hTowerLe _
      | with_reducible exact hTowerLeRefl _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done))

end MixedShimura2.Special2.N
