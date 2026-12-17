/- Reading edition
Establishes monotonicity of bounded data and the growth factor (b(1+‖y‖))^b, with product,
power and composition estimates, and derives bounded witnesses and cardinality bounds for
definable real and complex sets.
-/

import P.SpecialPoints.F.FieldResultBoundStatements
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules
import P.SpecialPoints.A.AckermannIterationScaleCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds
open PureShimura2 PureShimura2.Datum2 Filter K
variable {D : Datum2} {R a a' b i j k n : ℕ} {F : ℕ → ℕ}

theorem bounded_coords_mono2 {K β : Type} [Field K] [FiniteCoords K β] {x : β} (h : hasBoundedCoords K a x) (l : a ≤ b) : hasBoundedCoords K b x := fun j => AlgebraicHeight.alg_bound_mono (h j) l
theorem bounded_datum_mono2 (h : isBoundedDatum D a) (l : a ≤ b) : isBoundedDatum D b :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, bounded_coords_mono2 h.2.2 l⟩
theorem rational_matrix_bound_mono2 {σ τ : Type} {α : Matrix σ τ ℚ} (h : ReducedFourVertexData a α) (l : a ≤ b) : ReducedFourVertexData b α := fun i j => AlgebraicHeight.alg_bound_mono (h i j) l
theorem integral_matrix_bound_mono {γ : IntGL n} (h : CellAssignment a γ) (l : a ≤ b) : CellAssignment b γ := fun i j => (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem boundedEquivariant_mono {α : SquareMatrix D.n ℚ} (h : HasBoundedDenominator2 D a α) (l : a ≤ b) : HasBoundedDenominator2 D b α := ⟨h.1, rational_matrix_bound_mono2 h.2 l⟩
theorem boundedSet_mono (l : a ≤ b) : boundedLocus D a ⊆ boundedLocus D b := fun _ h => ⟨h.1, h.2.trans (Nat.cast_le.2 l)⟩
theorem boundedCoordinates_mono {c : D.NilpotentConeData} (h : smallCols a c) (l : a ≤ b) : smallCols b c := ⟨fun j i => (h.N j i).trans (Nat.cast_le.2 l),
  h.K.imp fun _ k => ⟨k.1.trans l, k.2⟩, h.inducedMap.imp fun _ k => ⟨fun i => rational_matrix_bound_mono2 (k.1 i) l, k.2⟩⟩

theorem bounded_datum_iterate (g : MonotoneWithAckermannLowerBound F) (h : isBoundedDatum D R) (j : ℕ) : isBoundedDatum D (F^[j] R) := bounded_datum_mono2 h (J.ground_iterate_mono_count g j.zero_le R)
theorem A_iterate_le_iterate (g : MonotoneWithAckermannLowerBound F) (R : ℕ) (h : j + 9 * i ≤ 9 * k := by omega) : A j (F^[i] R) ≤ F^[k] R := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : i ≤ k)
  rw [Function.iterate_add_apply]
  exact aLeM g (by omega) _
theorem iterate_le_of_scale_le (g : MonotoneWithAckermannLowerBound F) (l : hxPolar F R ≤ b) (h : j ≤ 99 := by omega) : F^[j] R ≤ b := (J.ground_iterate_mono_count g h R).trans l
theorem forAllPeriodPoints.at {P} (h : forAllPeriodPoints F P) (g : MonotoneWithAckermannLowerBound F) (s : isBoundedDatum D R) (i j : ℕ) (l : i < j := by omega) : P D (F^[i] R) (F^[j] R) :=
  h D _ _ (bounded_datum_iterate g s i) ((Function.iterate_succ_apply' F i R).ge.trans (J.ground_iterate_mono_count g l R))

section
variable {E E' : Type} [SeminormedAddGroup E] [SeminormedAddGroup E'] {y : E} {y' : E'}
theorem one_le_mul_one_add_norm (h : 1 ≤ b) : 1 ≤ b * (1 + ‖y‖) := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 h) (le_add_of_nonneg_right (norm_nonneg _))
theorem one_le_growth : 1 ≤ bracket2 b y := b.eq_zero_or_pos.elim (· ▸ (pow_zero _).ge) fun h => one_le_pow₀ (one_le_mul_one_add_norm h)
theorem growth_pos : 0 < bracket2 b y := one_pos.trans_le one_le_growth
theorem pow_le_growth2 (l : k ≤ b) : (b * (1 + ‖y‖)) ^ k ≤ bracket2 b y :=
  b.eq_zero_or_pos.elim (fun h => by subst h; rw [Nat.le_zero.1 l]; rfl) fun h => pow_le_pow_right₀ (one_le_mul_one_add_norm h) l
theorem growth_le_pow (l : a ≤ b) : bracket2 a y ≤ (b * (1 + ‖y‖)) ^ a := by unfold bracket2; gcongr
theorem growth_mono (l : a ≤ b) : bracket2 a y ≤ bracket2 b y := (growth_le_pow l).trans (pow_le_growth2 l)
theorem linear_le_growth (h : 1 ≤ b) : b * (1 + ‖y‖) ≤ bracket2 b y := (pow_one _).ge.trans (pow_le_growth2 h)
theorem natCast_le_growth (h : 1 ≤ b) : b ≤ bracket2 b y := (le_mul_of_one_le_right b.cast_nonneg (le_add_of_nonneg_right (norm_nonneg _))).trans (linear_le_growth h)
theorem growth_mul_le (l : a + a' ≤ b) : bracket2 a y * bracket2 a' y ≤ bracket2 b y :=
  (mul_le_mul (growth_le_pow (by omega)) (growth_le_pow (by omega)) growth_pos.le (by positivity)).trans ((pow_add _ _ _).ge.trans (pow_le_growth2 l))
theorem growth_pow_le (l : a * (k + 1) ≤ b) : bracket2 a y ^ k ≤ bracket2 b y :=
  (pow_le_pow_left₀ growth_pos.le (growth_le_pow (by nlinarith)) k).trans ((pow_mul _ _ _).ge.trans (pow_le_growth2 (by nlinarith)))
theorem growth_mono_norm (h : ‖y'‖ ≤ ‖y‖) : bracket2 b y' ≤ bracket2 b y := by unfold bracket2; gcongr
theorem growth_comp_le (h : ‖y'‖ ≤ bracket2 a y) (l : (a + 2 * a' + 1) * (a' + 1) ≤ b) : bracket2 a' y' ≤ bracket2 b y := by
  refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (growth_mul_le (a := 2 * a' + 1) (a' := a) (by omega))) a') (growth_pow_le l)
  have := natCast_le_growth (y := y) (b := 2 * a' + 1) (by omega)
  have u := one_le_growth (y := y) (b := a)
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left h a'.cast_nonneg, mul_le_mul_of_nonneg_left u a'.cast_nonneg]
theorem growth_le_of_norm_le (h : ‖y‖ ≤ a) (l : (a' * (1 + a)) ^ a' ≤ b) : bracket2 a' y ≤ b :=
  le_trans (by unfold bracket2; push_cast; gcongr) (Nat.cast_le.2 l)
end

variable (B : ScaleAtLeast65536 R)
include B
theorem real_eventual_of_bound {S : ℝ → Prop} (h : PointedDifferentialAlgebra R S) (e : ∀ᶠ u in atTop, S u) (l : A 1 R ≤ b) {u : ℝ} (k : b ≤ u := by rfl) : S u :=
  (everyAtom.upperRay R B).1 S h e.frequently u ((Nat.cast_le.2 l).trans k)
theorem real_eventual_pair_of_bound {S : ℝ × ℝ → Prop} (h : PointedDifferentialAlgebra R S) (e : ∀ t, ∀ᶠ u in atTop, S (t, u)) (m : ∀ t t' u, 0 ≤ t → t ≤ t' → S (t', u) → S (t, u))
    (l : A 1 R ≤ b) {t u : ℝ} (t0 : 0 ≤ t) (k : (b * (1 + t)) ^ b ≤ u) : S (t, u) := by
  have hOneLeB : (1 : ℝ) ≤ b := Nat.one_le_cast.2 ((Setup6.constantLift B (by omega)).trans l)
  refine m t (b * (1 + t)) u t0 (by nlinarith) ((everyAtom.upperRay R B).2 S h _ ((Nat.cast_le.2 l).trans (by nlinarith)) (e _).frequently u ?_)
  exact (pow_le_pow_right₀ (by nlinarith) l).trans k
theorem bounded_witness_of_definable {K β : Type} [Field K] [FiniteCoords K β] {T : thetaChar K} (w : boundedFiberWitnesses T) (v : T.W) (c : lexKey K β ≤ R) {S : β → Prop} (h : isTypeInvariant T R fun _ => S)
    (r : ∀ x : β, firstRadius K (A 4 R) () x → hasBoundedCoords K (A 5 R) x) {x : β} (m : S x) :
    (∃ x', S x' ∧ hasBoundedCoords K (A 5 R) x') ∧ ({x | S x}.Countable → hasBoundedCoords K (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) := by
  have : levelPowerOperator (hcLe3 B) (lexKey K β) 0 := ⟨c⟩
  obtain ⟨⟨x', p, q⟩, u⟩ := w Unit β _ (Setup6.hundred_le_lam B) (le_affineLineGrading_of_le (hcLe3 B) _ 2) (le_affineLineGrading_of_le (hcLe3 B) _ 2) (fun _ p => S p.2)
    ((IsBoundedDefinable.of_dist_le2 (s := hcLe3 B) h).comp (Unit × β) Prod.snd _).up.h v () x m
  exact ⟨⟨x', p, r _ q⟩, fun k => ⟨r _ (u k).1, Setup6.up (j := 4) (u k).2⟩⟩
theorem real_bounded_witness {β : Type} [FiniteCoords ℝ β] (c : lexKey ℝ β ≤ R) {S : β → Prop} (h : PointedDifferentialAlgebra R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ hasBoundedCoords ℝ (A 5 R) x') ∧ ({x | S x}.Countable → hasBoundedCoords ℝ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  bounded_witness_of_definable B everyAtom.real_fiber_witnesses () c h (fun x => everyAtom.coordinate_height_transfer.2.1 Unit β _ (Setup6.hundred_le_lam B) (le_affineLineGrading_of_le (hcLe3 B) _ 4) (Setup6.standardProductBasis c) () x (·.elim)) m
theorem complex_bounded_witness {β : Type} [FiniteCoords ℂ β] (c : lexKey ℂ β ≤ R) {S : β → Prop} (h : coeffBound2 R S) {x : β} (m : S x) :
    (∃ x', S x' ∧ hasBoundedCoords ℂ (A 5 R) x') ∧ ({x | S x}.Countable → hasBoundedCoords ℂ (A 5 R) x ∧ {x | S x}.ncard ≤ A 5 R) :=
  bounded_witness_of_definable B everyAtom.complex_fiber_witnesses () c h (fun x => everyAtom.coordinate_height_transfer.1 Unit β _ (Setup6.hundred_le_lam B) (le_affineLineGrading_of_le (hcLe3 B) _ 4) (Setup6.standardProductBasis c) () x (·.elim)) m

end PureShimuraBounds2.ValuationMatrixBounds
