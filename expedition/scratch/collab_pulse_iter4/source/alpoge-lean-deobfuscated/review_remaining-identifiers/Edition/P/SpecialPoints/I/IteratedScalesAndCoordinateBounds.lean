/- Reading edition
Defines iterated growth scales and type classes that propagate bounds through arithmetic,
finite cardinalities, coordinate counts and algebraic operations on constants.
-/

import P.SpecialPoints.P.PolynomialMapBoundsAndPredicateTransfer

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K
open Finset AlgebraicHeight Matrix P
attribute [local irreducible] scale2

structure Sc where
  F : ℕ → ℕ
  R : ℕ
  mono : Monotone F
  le : ∀ x, ScaleAtLeast65536 x → scale2^[99] x ≤ F x
  hundred_le_lam : ScaleAtLeast65536 R
def ackScale (m : ℕ) {R : ℕ} (b : ScaleAtLeast65536 R) : Sc := ⟨ack (m + 4), R, ack_mono_right _, fun _ b => (ground_iterate_mono_count (eq_zero_of_zsmul_eq_zero b)).trans (ack_le_ack (by omega) le_rfl), b⟩
def hcLe3 {R : ℕ} (b : ScaleAtLeast65536 R) : Sc := ackScale 2 b
def scaleOfGrowthBound {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {R : ℕ} (b : ScaleAtLeast65536 R) : Sc := ⟨F, R, g.mono, fun x b => ((iterate_le_A_one_of_large b).trans (le_ack_iterate2 8 _)).trans (g.le x), b⟩
namespace Sc
variable (s : Sc) {i j : ℕ}
def affineLineGrading (j : ℕ) : ℕ := s.F^[j] s.R
theorem succ_of_scale_by_q (j : ℕ) : s.affineLineGrading (j + 1) = s.F (s.affineLineGrading j) := Function.iterate_succ_apply' _ _ _
theorem exists_model_with_given_periods (j : ℕ) : ScaleAtLeast65536 (s.affineLineGrading j) := j.rec s.hundred_le_lam fun j b => b.trans (((ground_le_iterated_scale _ _).trans (s.le _ b)).trans (s.succ_of_scale_by_q j).ge)
theorem intStep (j : ℕ) (k : ℕ) (h : k ≤ 99 := by omega) : scale2^[k] (s.affineLineGrading j) ≤ s.affineLineGrading (j + 1) :=
  (iterated_scale_mono h _).trans ((s.le _ (s.exists_model_with_given_periods j)).trans (s.succ_of_scale_by_q j).ge)
theorem up (h : i ≤ j := by omega) : s.affineLineGrading i ≤ s.affineLineGrading j := monotone_nat_of_le_succ (s.intStep · 0) h
end Sc
theorem aLeM {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {j n : ℕ} (h : j ≤ 9 * n) (R : ℕ) : A j R ≤ F^[n] R :=
  (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R).trans ((congrFun (Function.iterate_mul _ 9 n) R).trans_le
    (g.mono.le_iterate_of_le g.le n R))

class levelPowerOperator (s : Sc) (n : ℕ) (j : outParam ℕ) : Prop where le : n ≤ s.affineLineGrading j
variable {s : Sc} {i j k l m n : ℕ} {K α β γ σ τ υ ι E : Type}
theorem le_affineLineGrading_of_le (s : Sc) (n k : ℕ) {j : ℕ} [h : levelPowerOperator s n j] (l : j ≤ k := by first | decide | omega) : n ≤ s.affineLineGrading k := h.le.trans (s.up l)
namespace levelPowerOperator
class IsTrueBool (b : Bool) : Prop where h : b = true
instance : IsTrueBool (no_index true) := ⟨rfl⟩
instance (priority := 10) of_nat2 [h : IsTrueBool (Nat.ble n 65536)] : levelPowerOperator s (no_index (OfNat.ofNat n)) 0 := ⟨eq_zero_of_zsmul_eq_zero s.hundred_le_lam (Nat.le_of_ble_eq_true h.h)⟩
instance affineLineGrading : levelPowerOperator s (s.affineLineGrading j) j := ⟨le_rfl⟩
instance ackSixBase {R : ℕ} {b : ScaleAtLeast65536 R} : levelPowerOperator (hcLe3 b) R 0 := ⟨le_rfl⟩
instance growthScaleBase {F R} {g : MonotoneWithAckermannLowerBound F} {b : ScaleAtLeast65536 R} : levelPowerOperator (scaleOfGrowthBound g b) R 0 := ⟨le_rfl⟩
instance ackScaleBase {R : ℕ} {b : ScaleAtLeast65536 R} : levelPowerOperator (ackScale k b) R 0 := ⟨le_rfl⟩
section
variable [a : levelPowerOperator s m i] [b : levelPowerOperator s n j]
instance mul : levelPowerOperator s (m * n) (max i j + 1) := ⟨(val_prod_le_add (le_affineLineGrading_of_le s m _) (le_affineLineGrading_of_le s n _)).trans (s.intStep _ 1)⟩
instance add : levelPowerOperator s (m + n) (max i j + 1) := ⟨le_trans (by nlinarith [le_affineLineGrading_of_le s m (max i j), le_affineLineGrading_of_le s n (max i j)]) ((square_le_bound _).trans (s.intStep _ 1))⟩
instance pow : levelPowerOperator s (m ^ n) (max i j + 1) := ⟨(twice_pow_le ((le_affineLineGrading_of_le s m _).trans (Nat.le_add_right _ _)) ((le_affineLineGrading_of_le s n _).trans (Nat.le_add_right _ _))).trans
  (s.intStep _ 1)⟩
instance hMax2 : levelPowerOperator s (max m n) (max i j) := ⟨max_le (le_affineLineGrading_of_le s m _) (le_affineLineGrading_of_le s n _)⟩
omit b
instance branchSelector : levelPowerOperator s m.factorial (i + 1) := ⟨((Nat.factorial_le a.le).trans (factorial_le_tensorPow _)).trans (s.intStep _ 1)⟩
instance sub2 : levelPowerOperator s (m - n) i := ⟨(Nat.sub_le _ _).trans a.le⟩
instance isBetweenAt_of_affine : levelPowerOperator s (m / n) i := ⟨(Nat.div_le_self _ _).trans a.le⟩
instance pieceRange : levelPowerOperator s (range m).card i := ⟨(card_range m).trans_le a.le⟩
instance val (x : Fin m) : levelPowerOperator s x.1 i := ⟨x.2.le.trans a.le⟩
theorem isFormula_congr {σ : Type} {u v : Fintype σ} (e : @Fintype.card σ v = m) : levelPowerOperator s (@Fintype.card σ u) i :=
  ⟨(Subsingleton.elim u v ▸ e :).trans_le a.le⟩
instance fin {_ : Fintype (Fin m)} : levelPowerOperator s (Fintype.card (Fin m)) i := isFormula_congr (Fintype.card_fin m)
end
instance scaleParameter {_ : Fintype Unit} : levelPowerOperator s (Fintype.card Unit) 0 := isFormula_congr (a := ⟨eq_zero_of_zsmul_eq_zero s.hundred_le_lam⟩) Fintype.card_unit
instance empty {_ : Fintype Empty} : levelPowerOperator s (Fintype.card Empty) 0 := isFormula_congr (a := ⟨eq_zero_of_zsmul_eq_zero s.hundred_le_lam⟩) Fintype.card_empty
instance cardBool {_ : Fintype Bool} : levelPowerOperator s (Fintype.card Bool) 0 := isFormula_congr (a := ⟨eq_zero_of_zsmul_eq_zero s.hundred_le_lam⟩) Fintype.card_bool
section
variable [Fintype σ] [Fintype τ] [a : levelPowerOperator s (Fintype.card σ) i] [levelPowerOperator s (Fintype.card τ) j]
instance levelPowerOperator_prod {_ : Fintype (σ × τ)} : levelPowerOperator s (Fintype.card (σ × τ)) (max i j + 1) := isFormula_congr (Fintype.card_prod σ τ)
instance scaleChain {_ : Fintype (σ ⊕ τ)} : levelPowerOperator s (Fintype.card (σ ⊕ τ)) (max i j + 1) := isFormula_congr (Fintype.card_sum (α := σ) (β := τ))
instance card_fun2 {_ : Fintype (τ → σ)} : levelPowerOperator s (Fintype.card (τ → σ)) (max i j + 1) := by classical exact isFormula_congr Fintype.card_fun
instance opt {_ : Fintype (Option σ)} : levelPowerOperator s (Fintype.card (Option σ)) (max i 0 + 1) := isFormula_congr (a := add (b := ⟨eq_zero_of_zsmul_eq_zero s.hundred_le_lam⟩)) Fintype.card_option
instance cardSubtype {p : σ → Prop} {_ : Fintype {x // p x}} : levelPowerOperator s (Fintype.card {x // p x}) i := ⟨(Fintype.card_subtype_le p).trans a.le⟩
instance (priority := 100) instCardLeUniv (t : Finset σ) : levelPowerOperator s t.card i := ⟨t.card_le_univ.trans a.le⟩
end
instance lexKey_pi : levelPowerOperator s (lexKey K K) 0 := ⟨eq_zero_of_zsmul_eq_zero s.hundred_le_lam (k := 1)⟩
instance lexKey_prod : levelPowerOperator s (lexKey ℝ ℂ) 0 := ⟨eq_zero_of_zsmul_eq_zero s.hundred_le_lam (k := 2)⟩
instance unitCoordCount : levelPowerOperator s (lexKey K Unit) 0 := ⟨Fintype.card_empty.trans_le (Nat.zero_le _)⟩
variable [FiniteCoords K α] [FiniteCoords K β] [levelPowerOperator s (lexKey K α) i] [levelPowerOperator s (lexKey K β) j] {_ : Fintype σ} {_ : Fintype τ} [levelPowerOperator s (Fintype.card σ) k]
  [levelPowerOperator s (Fintype.card τ) l]
instance prodCoordCount : levelPowerOperator s (lexKey K (α × β)) (max i j + 1) := isFormula_congr (m := lexKey K α + lexKey K β) Fintype.card_sum
instance funCoordCount : levelPowerOperator s (lexKey K (σ → α)) (max k i + 1) := isFormula_congr (m := Fintype.card σ * lexKey K α) (Fintype.card_prod _ _)
instance complementDigitSum_mono : levelPowerOperator s (lexKey K (Matrix σ τ α)) (max k (max l i + 1) + 1) := funCoordCount (α := τ → α)
end levelPowerOperator

variable [Field K] [FiniteCoords K α] [FiniteCoords K β] [FiniteCoords K γ] [FiniteCoords K E]
class smallCols (K : Type) [Field K] (s : Sc) {β : Type} [FiniteCoords K β] (b : β) (j : outParam ℕ) : Prop where al : hasBoundedCoords K (s.affineLineGrading j) b
class Place2 (K : Type) [Field K] (s : Sc) {α β : Type} [FiniteCoords K α] [FiniteCoords K β] (f : α → β) (j : outParam ℕ) : Prop where
  c : lexKey K α ≤ s.affineLineGrading j
  h : ArithmeticCompatibleForms K (s.affineLineGrading j) f
class polyQbar (K : Type) [Field K] (s : Sc) {α β : Type} [FiniteCoords K α] [FiniteCoords K β] (f : α → β) (j : outParam ℕ) : Prop where p : Place2 K s f j
variable (K β) in
class IsScaledLinearChange [AddCommGroup β] : Prop where add : ∀ x y : β, FiniteCoords.e (K := K) (x + y) = FiniteCoords.e x + FiniteCoords.e y
variable (K E) in
class generatedSubalgebra [CommRing E] : Prop extends IsScaledLinearChange K E where
  prod : ∀ {α ι : Type} [FiniteCoords K α] {R : ℕ}, ScaleAtLeast65536 R → lexKey K α ≤ R → ∀ {t : Finset ι} {f : ι → α → E}, t.card ≤ R → (∀ i ∈ t, ArithmeticCompatibleForms K R (f i)) →
    ArithmeticCompatibleForms K (scale2^[28] R) fun a => ∏ i ∈ t, f i a
  al : ∀ {R : ℕ} {z : E}, ScaleAtLeast65536 R → flagWeightsSatisfy R z → hasBoundedCoords K (scale2^[8] R) z
  la : ∀ {R : ℕ} {z : E}, ScaleAtLeast65536 R → hasBoundedCoords K R z → flagWeightsSatisfy (scale2^[8] R) z
instance : generatedSubalgebra K K where
  add _ _ := rfl
  prod _ n _ _ c h := mono (abelianProd n c h) (iterated_scale_mono (by omega) _)
  al _ h _ := alg_bound_mono h (ground_le_iterated_scale _ _)
  la _ h := alg_bound_mono (h ()) (ground_le_iterated_scale _ _)
instance : generatedSubalgebra ℝ ℂ where
  add _ _ := funext fun j => by fin_cases j <;> rfl
  prod b n _ _ := complex_prod_over_real b n
  al b := real_coordinates_of_complex_bound b
  la {R z} b h := (congrArg _ (Complex.re_add_im z)).mp (bounded_add4 (R := scale2^[4] R) (alg_bound_mono (height_bound_map Complex.ofRealHom (h (0 : Fin 2))) (ground_le_iterated_scale 4 R))
    (bounded_mul6 (height_bound_map Complex.ofRealHom (h (1 : Fin 2))) (height_bound_of_mul_fourth_pow_eq_one b 1 (by omega) (by simp)) (eq_zero_of_zsmul_eq_zero b)) ((eq_zero_of_zsmul_eq_zero b).trans (ground_le_iterated_scale 4 R)))
section
variable [AddCommGroup α] [AddCommGroup β] [u : IsScaledLinearChange K α] [v : IsScaledLinearChange K β] [Fintype σ] [Fintype τ]
instance : IsScaledLinearChange K (α × β) := ⟨fun x y => funext (Sum.rec (congrFun (u.add x.1 y.1)) (congrFun (v.add x.2 y.2)))⟩
instance : IsScaledLinearChange K (σ → α) := ⟨fun x y => funext fun j => congrFun (u.add (x j.1) (y j.1)) j.2⟩
instance : IsScaledLinearChange K (Matrix σ τ α) := inferInstanceAs (IsScaledLinearChange K (σ → τ → α))
instance smallCols.topPath : smallCols K s (0 : β) 0 := ⟨fun j => (congrFun (AddMonoidHom.mk' _ v.add).map_zero j).symm ▸ bounded_zero3 (eq_zero_of_zsmul_eq_zero s.hundred_le_lam)⟩
end
namespace smallCols
theorem up {b : β} (h : smallCols K s b i) (l : i ≤ j := by omega) : hasBoundedCoords K (s.affineLineGrading j) b := fun x => alg_bound_mono (h.al x) (s.up l)
instance mk' {a : α} {b : β} [h : smallCols K s a i] [h' : smallCols K s b j] : smallCols K s (a, b) (max i j) := ⟨Sum.rec h.up h'.up⟩
instance (priority := 100) map_mem2 [Fintype σ] {b : σ → β} {x : σ} [h : smallCols K s b i] : smallCols K s (b x) i := ⟨fun y => h.al (x, y)⟩
instance (priority := 100) row [Fintype σ] [Fintype τ] {b : Matrix σ τ β} {x : σ} [h : smallCols K s b i] : smallCols K s (b x : τ → β) i :=
  ⟨fun y => h.al (x, y)⟩
instance inv2 [Field E] [r : generatedSubalgebra K E] {z : E} [h : smallCols K s z i] : smallCols K s z⁻¹ (i + 1) :=
  ⟨fun y => alg_bound_mono (r.al ((s.exists_model_with_given_periods i).trans (ground_le_iterated_scale 8 _)) (bounded_inv (r.la (s.exists_model_with_given_periods i) h.al)) y) (s.intStep i 16)⟩
variable [CommRing E] [r : generatedSubalgebra K E]
theorem of_dist_le2 {z : E} (h : flagWeightsSatisfy (s.affineLineGrading i) z) : smallCols K s z (i + 1) := ⟨fun y => alg_bound_mono (r.al (s.exists_model_with_given_periods i) h y) (s.intStep i 8)⟩
instance int {c : ℤ} [h : levelPowerOperator s c.natAbs i] : smallCols K s (c : E) (i + 1) := of_dist_le2 (of_int_cast_abs_le ((Int.natCast_natAbs c).ge.trans (Int.ofNat_le.2 h.le)) (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods i)))
instance exists_aux_bound_of_ack_estimates [h : levelPowerOperator s n i] : smallCols K s (n : E) (i + 1) := Int.cast_natCast (R := E) n ▸ int (c := n) (h := h)
instance one2 : smallCols K s (1 : E) 1 := Nat.cast_one (R := E) ▸ exists_aux_bound_of_ack_estimates (h := ⟨eq_zero_of_zsmul_eq_zero s.hundred_le_lam⟩)
instance of_nat2 [n.AtLeastTwo] [levelPowerOperator.IsTrueBool (Nat.ble n 65536)] : smallCols K s (no_index (OfNat.ofNat n) : E) 1 := exists_aux_bound_of_ack_estimates (h := .of_nat2)
instance endoRange [FiniteCoords K ℂ] [generatedSubalgebra K ℂ] : smallCols K s Complex.I 1 := of_dist_le2 (height_bound_of_mul_fourth_pow_eq_one (s.exists_model_with_given_periods 0) 1 (by omega) (by simp))
end smallCols

end PureShimuraBounds2.K
