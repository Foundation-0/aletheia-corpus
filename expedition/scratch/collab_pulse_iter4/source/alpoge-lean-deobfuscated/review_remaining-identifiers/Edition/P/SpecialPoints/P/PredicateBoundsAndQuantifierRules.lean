/- Reading edition
Defines scale bounds for predicates and derives closure rules for logical connectives,
quantification, polynomial substitution, real inequalities and valuation comparisons.
-/

import P.SpecialPoints.C.ComplexPartsComplexityInstances

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K
open Finset AlgebraicHeight Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ : Type} [Field K] [FiniteCoords K α] [FiniteCoords K β] [FiniteCoords K γ] {T : thetaChar K}

class IsBoundedDefinable {K : Type} [Field K] (T : thetaChar K) (s : Sc) {α : Type} [FiniteCoords K α] (S : T.W → α → Prop) (j : outParam ℕ) : Prop where
  c : lexKey K α ≤ s.affineLineGrading j
  h : isTypeInvariant T (s.affineLineGrading j) S
class CompatibleData {K : Type} [Field K] (T : thetaChar K) (s : Sc) : Prop where
  h : On2 K fun α β _ _ R => ∀ w (a : α) w' a', Eqv T (s.F R) w a w' a' → ∀ b : β, ∃ b', Eqv T R w (a, b) w' (a', b')
theorem equivalenceExtension.hcLe3 (h : equivalenceExtension T) {R : ℕ} (b : ScaleAtLeast65536 R) : CompatibleData T (hcLe3 b) := ⟨h⟩
theorem equivalenceExtension.scaleOfGrowthBound (h : equivalenceExtension T) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {R : ℕ} (b : ScaleAtLeast65536 R) : CompatibleData T (scaleOfGrowthBound g b) :=
  ⟨fun α β _ _ R b n n' w a w' a' e => h α β R b n n' w a w' a' (eqv_of_le e ((le_ack_iterate2 8 _).trans (g.le R)))⟩
variable (T) in
class ZeroDetectedByRelation : Prop where h : ∀ w x, x = 0 ↔ T.r w x 0 ∧ T.r w 0 x
instance : ZeroDetectedByRelation complexEquality := ⟨fun _ _ => ⟨fun h => ⟨h, h.symm⟩, And.left⟩⟩
instance : ZeroDetectedByRelation realOrder := ⟨fun _ _ => le_antisymm_iff⟩
instance : ZeroDetectedByRelation valuationOrder := ⟨fun _ _ => by simp [valuationOrder]⟩
theorem predicate_bound_at_level (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : IsBoundedDefinable T s S j] (l : j ≤ n := by first | decide | omega) : isTypeInvariant T (s.affineLineGrading n) S :=
  predicate_bound_mono h.h (s.up l)
theorem coordWeight (s : Sc) (n : ℕ) {α : Type} [FiniteCoords ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ} [IsBoundedDefinable valuationOrder s (fun O a => S O.1 a) j]
    (l : j ≤ n := by first | decide | omega) : valuedInvariant (s.affineLineGrading n) S := predicate_bound_at_level s n l
namespace IsBoundedDefinable
variable {S S' : T.W → α → Prop}
theorem up (h : IsBoundedDefinable T s S i) (l : i ≤ j := by omega) : IsBoundedDefinable T s S j := ⟨h.c.trans (s.up l), predicate_bound_mono h.h (s.up l)⟩
theorem of_dist_le2 [levelPowerOperator s (lexKey K α) i] {R : ℕ} (h : isTypeInvariant T R S) [levelPowerOperator s R j] : IsBoundedDefinable T s S (max i j) := ⟨le_affineLineGrading_of_le s _ _, predicate_bound_mono h (le_affineLineGrading_of_le s _ _)⟩
theorem isFormula_congr (h : IsBoundedDefinable T s S i) (e : ∀ w a, S' w a ↔ S w a) : IsBoundedDefinable T s S' i := ⟨h.c, fun _ _ _ _ q k => (e _ _).2 (h.h _ _ _ _ q ((e _ _).1 k))⟩
theorem comp {S : T.W → β → Prop} (h : IsBoundedDefinable T s S i) (α : Type) [FiniteCoords K α] (f : α → β) (j : ℕ) [h' : polyQbar K s f j] :
    IsBoundedDefinable T s (fun w a => S w (f a)) (max i j + 1) :=
  ⟨h'.p.up.c, predicate_bound_mono (predicate_comp h'.p.up.c h.up.c (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods _)) h'.p.up.h h.up.h) (s.intStep _ 28)⟩
theorem comp₂ {S : T.W → β → γ → Prop} (h : IsBoundedDefinable T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [FiniteCoords K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [polyQbar K s f j] [polyQbar K s g k] : IsBoundedDefinable T s (fun w a => S w (f a) (g a)) (max i (max j k) + 1) :=
  h.comp α (fun a => (f a, g a)) _ (h' := .mk')
instance (priority := 50) hIntegralAux5 {ι : Sort*} {S : T.W → α → ι → Prop} [levelPowerOperator s (lexKey K α) i] [h : ∀ x, IsBoundedDefinable T s (fun w a => S w a x) j] :
    IsBoundedDefinable T s (fun w a => ∀ x, S w a x) (max i j) := ⟨le_affineLineGrading_of_le s _ _, fun _ _ _ _ e k x => (h x).up.h _ _ _ _ e (k x)⟩
instance (priority := 50) instSectionDefectForall {ι : Sort*} {S : T.W → α → ι → Prop} [levelPowerOperator s (lexKey K α) i] [h : ∀ x, IsBoundedDefinable T s (fun w a => S w a x) j] :
    IsBoundedDefinable T s (fun w a => Exists (S w a)) (max i j) := ⟨le_affineLineGrading_of_le s _ _, fun _ _ _ _ e => .imp fun x => (h x).up.h _ _ _ _ e⟩
instance (priority := 2000) const {p : Prop} [h : levelPowerOperator s (lexKey K α) i] : IsBoundedDefinable T s (fun _ (_ : α) => p) i := ⟨h.le, fun _ _ _ _ _ => id⟩
section
variable [h : IsBoundedDefinable T s S i] [h' : IsBoundedDefinable T s S' j]
instance conj2 : IsBoundedDefinable T s (fun w a => S w a ∧ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance disjunction : IsBoundedDefinable T s (fun w a => S w a ∨ S' w a) (max i j) := ⟨h.up.c, fun _ _ _ _ e => .imp (h.up.h _ _ _ _ e) (h'.up.h _ _ _ _ e)⟩
instance imp_of_const : IsBoundedDefinable T s (fun w a => S w a → S' w a) (max i j) :=
  ⟨h.up.c, fun _ _ _ _ e k u => h'.up.h _ _ _ _ e (k (h.up.h _ _ _ _ (eqv_symm2 e) u))⟩
instance iff : IsBoundedDefinable T s (fun w a => S w a ↔ S' w a) (max i j) := (conj2 (h := imp_of_const) (h' := imp_of_const)).up.isFormula_congr fun _ _ => iff_def
omit h' in
instance (priority := 1100) leDefinable : IsBoundedDefinable T s (fun w a => ¬S w a) i := ⟨h.c, fun _ _ _ _ e k u => k (h.h _ _ _ _ (eqv_symm2 e) u)⟩
end
instance sector_and_auxiliary_inputs {f : α → γ} {p : T.W → α → γ → Prop} [h : IsBoundedDefinable T s (fun w a => p w a (f a)) i] : IsBoundedDefinable T s (fun w a => f a ∈ {x | p w a x}) i := h
section
variable [b : CompatibleData T s] {S : T.W → α → β → Prop} [h : IsBoundedDefinable T s (fun w (p : α × β) => S w p.1 p.2) i]
instance (priority := 100) ex : IsBoundedDefinable T s (fun w a => Exists (S w a)) (i + 1) :=
  have c : lexKey K α + lexKey K β ≤ s.affineLineGrading i := Fintype.card_sum.ge.trans h.c
  ⟨(le_of_add_le_left c).trans s.up, fun w a w' a' e ⟨x, k⟩ => (b.h α β _ (s.exists_model_with_given_periods i) (le_of_add_le_left c) (le_of_add_le_right c) w a w' a'
    (s.succ_of_scale_by_q i ▸ e) x).imp fun _ q => h.h _ _ _ _ q k⟩
instance (priority := 100) all : IsBoundedDefinable T s (fun w a => ∀ x, S w a x) (i + 1) :=
  (leDefinable (h := ex (S := fun w a x => ¬S w a x) (h := leDefinable))).isFormula_congr fun _ _ => not_exists_not.symm
end
theorem rel {f g : α → K} [h : Place2 K s f i] [h' : Place2 K s g j] : IsBoundedDefinable T s (fun w a => T.r w (f a) (g a)) (max i j) :=
  ⟨h.up.c, P.rel h.up.h h'.up.h⟩
instance eq [t : ZeroDetectedByRelation T] {f g : α → β} [h : polyQbar K s f i] [h' : polyQbar K s g j] : IsBoundedDefinable T s (fun _ a => f a = g a) (max i j + 2) :=
  have h := h.p; have h' := h'.p
  have : levelPowerOperator s (lexKey K α) i := ⟨h.c⟩
  (hIntegralAux5 (h := fun x =>
    have : Place2 K s (fun a => FiniteCoords.e (K := K) (f a) x - FiniteCoords.e (K := K) (g a) x) _ := .sub2 (h := ⟨h.c, co h.h x⟩) (h' := ⟨h'.c, co h'.h x⟩)
    conj2 (h := rel (h := this) (g := fun _ => 0)) (h' := rel (h' := this) (f := fun _ => 0)))).up.isFormula_congr fun w _ =>
      (FiniteCoords.e (K := K)).injective.eq_iff.symm.trans (funext_iff.trans (forall_congr' fun _ => sub_eq_zero.symm.trans (t.h w _)))
section
variable {α : Type} [FiniteCoords ℝ α] {f g : α → ℝ} [h : Place2 ℝ s f i] [Place2 ℝ s g j]
instance le : IsBoundedDefinable realOrder s (fun _ a => f a ≤ g a) (max i j) := rel (T := realOrder)
instance lt2 : IsBoundedDefinable realOrder s (fun _ a => f a < g a) (max j i) := (leDefinable (h := le)).isFormula_congr fun _ _ => lt_iff_not_ge
instance (priority := 1100) abs2 : IsBoundedDefinable realOrder s (fun _ a => |f a| ≤ g a) (max i j + 1) := conj2.up.isFormula_congr fun _ _ => abs_le
instance (priority := 1100) norm2 {f : α → ℂ} [h : Place2 ℝ s f i] : IsBoundedDefinable realOrder s (fun _ a => ‖f a‖ ≤ g a) (max i j + 2) :=
  have : levelPowerOperator s (lexKey ℝ α) i := ⟨h.c⟩
  (inferInstance : IsBoundedDefinable realOrder s (fun _ a => 0 ≤ g a ∧ ‖f a‖ ^ 2 ≤ g a * g a) _).up.isFormula_congr fun _ a =>
    ⟨fun k => ⟨(norm_nonneg _).trans k, by nlinarith [norm_nonneg (f a)]⟩, fun k => by nlinarith [norm_nonneg (f a), k.1, k.2]⟩
instance posDef_succ_smul_sub_of_form_le [CompatibleData realOrder s] {σ : Type} [Fintype σ] [levelPowerOperator s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [h : Place2 ℝ s f i] :
    IsBoundedDefinable realOrder s (fun _ a => (f a).PosDef) (max i k + 9) :=
  have : levelPowerOperator s (lexKey ℝ α) i := ⟨h.c⟩
  have := h.comp
  (inferInstance : IsBoundedDefinable realOrder s (fun _ a => (f a)ᵀ = f a ∧ ∀ x, x ≠ 0 → 0 < x ⬝ᵥ f a *ᵥ x) _).up.isFormula_congr fun _ _ => posDef_iff_dotProduct_mulVec
omit h [Place2 ℝ s g j]
theorem realPeriodCoords [FiniteCoords ℂ α] [ComplexRealCoordsCompat α] {S : α → Prop} (h : IsBoundedDefinable complexEquality s (fun _ => S) i) [levelPowerOperator s (lexKey ℝ α) j] : IsBoundedDefinable realOrder s (fun _ => S) (max i j + 1) :=
  ⟨le_affineLineGrading_of_le s _ _, predicate_bound_mono (real_predicate_of_complex (s.exists_model_with_given_periods _) h.up.c (le_affineLineGrading_of_le s _ _) h.up.h) (s.intStep _ 48)⟩
end
variable {α : Type} [FiniteCoords ℂ α] {f g : α → ℂ}
theorem intCast_mulVec_eq {S : α → Prop} (h : IsBoundedDefinable complexEquality s (fun _ => S) i) : IsBoundedDefinable valuationOrder s (fun _ => S) (i + 1) :=
  ⟨h.up.c, predicate_bound_mono (valuation_predicate_of_complex (s.exists_model_with_given_periods _) h.c h.h) (s.intStep _ 12)⟩
variable [h : Place2 ℂ s f i]
section
variable [Place2 ℂ s g j]
instance valuation_le : IsBoundedDefinable valuationOrder s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j) := rel (T := valuationOrder)
instance valuationLt : IsBoundedDefinable valuationOrder s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max j i) := (leDefinable (h := valuation_le)).isFormula_congr fun _ _ => lt_iff_not_ge
instance valuationEq : IsBoundedDefinable valuationOrder s (fun O a => O.1.valuation (f a) = O.1.valuation (g a)) (max i j) :=
  (conj2 (h := valuation_le) (h' := valuation_le)).up.isFormula_congr fun _ _ => le_antisymm_iff
end
include h in
theorem one2 : Place2 ℂ s (fun _ : α => (1 : ℂ)) (max i 1) := have : levelPowerOperator s (lexKey ℂ α) i := ⟨h.c⟩; .const
instance valuationLeOne : IsBoundedDefinable valuationOrder s (fun O a => O.1.valuation (f a) ≤ 1) (i + 1) :=
  have := one2 (h := h); (valuation_le (f := f) (g := fun _ => 1)).up.isFormula_congr fun _ _ => by rw [map_one]
instance valuationLtOne : IsBoundedDefinable valuationOrder s (fun O a => O.1.valuation (f a) < 1) (i + 1) :=
  have := one2 (h := h); (valuationLt (f := f) (g := fun _ => 1)).up.isFormula_congr fun _ _ => by rw [map_one]
instance valuationEqOne : IsBoundedDefinable valuationOrder s (fun O a => O.1.valuation (f a) = 1) (i + 1) :=
  have := one2 (h := h); (valuationEq (f := f) (g := fun _ => 1)).up.isFormula_congr fun _ _ => by rw [map_one]
instance mem_hom_iff_intertwines : IsBoundedDefinable valuationOrder s (fun O a => f a ∈ O.1) (i + 1) := valuationLeOne.isFormula_congr fun O _ => (O.1.valuation_le_one_iff _).symm
end IsBoundedDefinable
theorem modular_uniform_below_budget (c : lexKey K (α × Unit) ≤ s.affineLineGrading j) : polyQbar K s (fun a : α => (a, ())) j :=
  ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c), Sum.rec (identity_bound (eq_zero_of_zsmul_eq_zero (s.exists_model_with_given_periods j))) (·.elim)⟩
theorem polynomial_bound_of_prod_unit (s : Sc) (n : ℕ) {f : α → β} {j : ℕ} [h : polyQbar K s (fun p : α × Unit => f p.1) j] (l : j < n := by first | decide | omega) :
    ArithmeticCompatibleForms K (s.affineLineGrading n) f := (h.p.comp α _ _ (h' := modular_uniform_below_budget h.p.c)).up.h
theorem predicate_bound_of_prod_unit (s : Sc) (n : ℕ) {S : T.W → α → Prop} {j : ℕ} [h : IsBoundedDefinable T s (fun w (p : α × Unit) => S w p.1) j]
    (l : j < n := by first | decide | omega) : isTypeInvariant T (s.affineLineGrading n) S := (h.comp α _ _ (h' := modular_uniform_below_budget h.c)).up.h
theorem valuation_bound_of_prod_unit (s : Sc) (n : ℕ) {α : Type} [FiniteCoords ℂ α] {S : ValuationSubring ℂ → α → Prop} {j : ℕ}
    [IsBoundedDefinable valuationOrder s (fun O (p : α × Unit) => S O.1 p.1) j] (l : j < n := by first | decide | omega) : valuedInvariant (s.affineLineGrading n) S := predicate_bound_of_prod_unit s n l

section
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
variable {R n : ℕ} (b : ScaleAtLeast65536 R) (l : n ≤ R)
example (adjugateTracePairing : valuationEquivalenceExtension) (c : Fin n → Matrix (Fin n) (Fin n) ℤ) (h : ∀ i j k, (c i j k).natAbs ≤ R) :
    valuedInvariant (A 30 R) fun O (x : Fin n → ℂ) => ∀ g : Matrix (Fin n) (Fin n) ℂ, (∀ i j, g i j ∈ O) → g.det ≠ 0 → ∃ t : ℂ, O.valuation t < 1 ∧
      g *ᵥ x = t • x + ∑ i, x i • (fun j => (c i j j : ℂ)) ∧ ¬(g * g - 1).trace = 2 := by
  have := adjugateTracePairing.hcLe3 b
  have : levelPowerOperator (hcLe3 b) n 0 := ⟨l⟩
  have : ∀ i j k, levelPowerOperator (hcLe3 b) (c i j k).natAbs 0 := fun i j k => ⟨h i j k⟩
  exact coordWeight (hcLe3 b) 30
example (adjugateTracePairing : realEquivalenceExtension) (S : (Fin n → ℂ) → Prop) (h : coeffBound2 R S) : PointedDifferentialAlgebra (A 30 R) fun p : ℝ × (Fin n → ℂ) =>
    ∀ ε : ℝ, 0 < ε → ∃ y, S (fun j => y j + 1) ∧ (p.1, y) ≠ p ∧ ∀ i, ‖y i - p.2 i‖ ≤ ε ∧ (y i * star (y i)).re < p.1 ^ 3 := by
  have := adjugateTracePairing.hcLe3 b
  have : levelPowerOperator (hcLe3 b) n 0 := ⟨l⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hcLe3 b) h).realPeriodCoords.comp
  exact predicate_bound_at_level (hcLe3 b) 30
example [levelPowerOperator s n 0] [CompatibleData realOrder s] (M : Matrix (Fin n) (Fin n) ℝ) [smallCols ℝ s M 1] :
    PointedDifferentialAlgebra (s.affineLineGrading 30) fun x : Matrix (Fin n) (Fin n) ℝ => (-(M * (1 + (2 : ℝ) • x ^ 2))).PosDef ∧ x ^ 3 = -x := predicate_bound_of_prod_unit s 30
end

end PureShimuraBounds2.K
