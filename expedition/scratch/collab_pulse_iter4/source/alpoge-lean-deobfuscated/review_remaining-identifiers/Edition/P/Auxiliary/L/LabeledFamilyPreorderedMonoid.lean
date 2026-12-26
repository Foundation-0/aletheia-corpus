/- Reading edition
Packages graded families with positions as a monoid under outer product with a
reachability preorder, and studies monotone subadditive functions on it including a
logarithmic representation of multiplicative ones.
-/

module

public import P.Auxiliary.G.GradedValuationBasicProperties
public import Q.Analytic.C.CompactConeOfFunctionalsAndMultiplicativity

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory

structure LabeledGradedFamily (P B : Type) : Type 1 where
  Z : Type
  W : Type
  V : Type
  X : V → Type
  [fintypeLeft : Fintype Z]
  [fintypeRight : Fintype W]
  [fintypeVertex : Fintype V]
  [decEqVertex : DecidableEq V]
  [coordinateInstance : ∀ v, Fintype (X v)]
  T : StructuralData B Z W V X
  y : V → P

attribute [instance] LabeledGradedFamily.fintypeLeft LabeledGradedFamily.fintypeRight LabeledGradedFamily.fintypeVertex LabeledGradedFamily.decEqVertex LabeledGradedFamily.coordinateInstance

set_option linter.unusedSectionVars false
variable {B P : Type} [Fintype B] [DecidableEq B]

theorem scalar_restricts_of_ne_zero [Nonempty P] (c : ℚ) {c' : ℚ} (h : c' ≠ 0) (y : Empty → P) :
    LocallyRestricts (scalarFamily B c) y (scalarFamily B c') y := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine LocallyRestricts.of_grade_equiv_and_local_kernel (fun _ => .refl _) (fun _ _ w => w) (fun _ _ _ => 1) (K := fun _ _ => c / c')
    (DependsOnlyOnLabel.compare_of_coordinate_dependence (p := p) fun _ _ _ _ _ _ => rfl) fun _ _ _ => ?_
  simp [scalarFamily, StructuralData.trivialGrading, applyKernel, h]

namespace LabeledGradedFamily

instance : Mul (LabeledGradedFamily P B) :=
  ⟨fun S T => ⟨S.Z × T.Z, S.W × T.W, S.V ⊕ T.V, sumFamily S.X T.X, gradedOuterProduct S.T T.T, Sum.elim S.y T.y⟩⟩

instance : One (LabeledGradedFamily P B) := ⟨⟨Unit, Unit, Empty, fun _ => Unit, scalarFamily B 1, Empty.elim⟩⟩

abbrev withTensor (S : LabeledGradedFamily P B) (T : StructuralData B S.Z S.W S.V S.X) : LabeledGradedFamily P B := ⟨S.Z, S.W, S.V, S.X, T, S.y⟩

def Le (S T : LabeledGradedFamily P B) : Prop := LocallyRestricts S.T S.y T.T T.y

def size (S : LabeledGradedFamily P B) : ℕ := Fintype.card ((B → S.Z) × (B → S.W) × ∀ v, S.X v)

variable {S T U : LabeledGradedFamily P B}

theorem Le.trans (h : S.Le T) (h' : T.Le U) : S.Le U := LocallyRestricts.trans h h'
theorem Le.mul_left2 (h : S.Le T) (U : LabeledGradedFamily P B) : (U * S).Le (U * T) := LocallyRestricts.outerProduct_left h
theorem mul_comm_le (S T : LabeledGradedFamily P B) : (S * T).Le (T * S) := LocallyRestricts.outerProduct_comm
theorem Le.mul_right2 (h : S.Le T) (U : LabeledGradedFamily P B) : (S * U).Le (T * U) := LocallyRestricts.outerProduct_right h

theorem mul_assoc_le (S T U : LabeledGradedFamily P B) : (S * T * U).Le (S * (T * U)) :=
  LocallyRestricts.reindex_pullback (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (g := fun a => exists_pow_eval_lower_bound (fun v => a (.inl (.inl v)))
      (exists_pow_eval_lower_bound (fun v => a (.inl (.inr v))) fun v => a (.inr v)))
    (fun v a a' H => by
      rcases v with v | v | v
      exacts [H (.inl (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr v) rfl])
    fun _ _ _ => mul_assoc ..

theorem le_mul_assoc (S T U : LabeledGradedFamily P B) : (S * (T * U)).Le (S * T * U) :=
  (mul_comm_le S _).trans <| (mul_assoc_le T U S).trans <| (mul_comm_le T _).trans <|
    (mul_assoc_le U S T).trans (mul_comm_le U _)

theorem mul_left_comm_le (S T U : LabeledGradedFamily P B) : (S * (T * U)).Le (T * (S * U)) :=
  (le_mul_assoc S T U).trans <| ((mul_comm_le S T).mul_right2 U).trans (mul_assoc_le T S U)

theorem mul_one_le (S : LabeledGradedFamily P B) : (S * 1).Le S :=
  LocallyRestricts.reindex_pullback (Equiv.prodPUnit _) Prod.fst (g := fun a v => a (.inl v))
    (fun v _ _ H => H (.inl v) rfl)
    fun _ _ _ => mul_one _

theorem le_mul_one (S : LabeledGradedFamily P B) : S.Le (S * 1) :=
  LocallyRestricts.reindex_pullback (Equiv.prodPUnit _).symm (·, ()) (g := fun a => exists_pow_eval_lower_bound a fun _ => ())
    (fun v _ _ H => by rcases v with v | v; exacts [H v rfl, v.elim]) fun _ _ _ => (mul_one _).symm

theorem one_mul_le (S : LabeledGradedFamily P B) : (1 * S).Le S := (mul_comm_le 1 S).trans (mul_one_le S)
theorem le_one_mul (S : LabeledGradedFamily P B) : S.Le (1 * S) := (le_mul_one S).trans (mul_comm_le S 1)

theorem single_entry_le_one [Nonempty P] (S : LabeledGradedFamily P B) (i c) : (S.withTensor (singleEntry i c)).Le 1 :=
  (single_entry_restricts_scalar i c S.y Empty.elim).trans (scalar_restricts_of_ne_zero c one_ne_zero _)

theorem one_le_height [Nonempty P] (h : S.T ≠ 0) : Le 1 S := by
  obtain ⟨z, w, x, hx⟩ := graded_ne_zero_iff.1 h
  exact (scalar_restricts_of_ne_zero 1 hx _).trans (scalar_entry_restricts _ _ _ z w x)

end LabeledGradedFamily

structure IsMonotoneSubadditive (f : LabeledGradedFamily P B → ℝ) : Prop where
  nonneg : ∀ S, 0 ≤ f S
  mono : ∀ S T, S.Le T → f S ≤ f T
  add : ∀ (S : LabeledGradedFamily P B) (T T' : StructuralData B S.Z S.W S.V S.X),
    f (S.withTensor (T + T')) ≤ f (S.withTensor T) + f (S.withTensor T')

theorem IsMonotoneSubadditive.congr {f : LabeledGradedFamily P B → ℝ} (h : IsMonotoneSubadditive f) {S T : LabeledGradedFamily P B} (h1 : S.Le T) (h2 : T.Le S) :
    f S = f T := le_antisymm (h.mono _ _ h1) (h.mono _ _ h2)

theorem IsMonotoneSubadditive.le_size_add_one_mul [Nonempty P] {f : LabeledGradedFamily P B → ℝ} (h : IsMonotoneSubadditive f) (S : LabeledGradedFamily P B) :
    f S ≤ (S.size + 1) * f 1 := by
  classical
  have key : ∀ s : Finset ((B → S.Z) × (B → S.W) × ∀ v, S.X v),
      f (S.withTensor (∑ i ∈ s, singleEntry i (S.T i.1 i.2.1 i.2.2))) ≤ (s.card + 1) * f 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h.mono (S.withTensor 0) 1 LocallyRestricts.topPath
    | insert a s ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha]
      have := h.add S (singleEntry a (S.T a.1 a.2.1 a.2.2)) (∑ i ∈ s, singleEntry i (S.T i.1 i.2.1 i.2.2))
      have := h.mono _ _ (LabeledGradedFamily.single_entry_le_one S a (S.T a.1 a.2.1 a.2.2))
      push_cast
      linarith
  have := key univ
  rw [← eq_sum_single_entries S.T, card_univ] at this
  exact this

theorem monotoneSubadditiveCone [Nonempty P] :
    TensorRestrictions.Cone (fun S : LabeledGradedFamily P B => (S.size + 1 : ℝ)) {f | IsMonotoneSubadditive f} where
  closed := isClosed_of_closure_subset fun f hf =>
    ⟨fun S => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : IsMonotoneSubadditive g) => hg.nonneg S) hf,
      fun S T h => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : IsMonotoneSubadditive g) => hg.mono S T h) hf,
      fun S T T' => (isClosed_le (α := ℝ) (by fun_prop) (by fun_prop)).closure_subset_iff.2
        (fun g (hg : IsMonotoneSubadditive g) => hg.add S T T') hf⟩
  add f (hf : IsMonotoneSubadditive f) g (hg : IsMonotoneSubadditive g) := ⟨fun S => add_nonneg (hf.nonneg S) (hg.nonneg S),
    fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun S T T' => (add_le_add (hf.add S T T') (hg.add S T T')).trans_eq (add_add_add_comm ..)⟩
  smul f (hf : IsMonotoneSubadditive f) a ha := ⟨fun S => mul_nonneg ha (hf.nonneg S),
    fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun S T T' => (mul_le_mul_of_nonneg_left (hf.add S T T') ha).trans_eq (mul_add ..)⟩
  tr f (hf : IsMonotoneSubadditive f) S := ⟨fun _ => hf.nonneg _, fun _ _ h => hf.mono _ _ (h.mul_left2 S),
    fun U T T' => by
      have e : gradedOuterProduct S.T (T + T') = gradedOuterProduct S.T T + gradedOuterProduct S.T T' := by
        funext z w x; simp only [gradedOuterProduct, tensorProduct, Pi.add_apply, mul_add]
      have := hf.add (S * U) (gradedOuterProduct S.T T) (gradedOuterProduct S.T T')
      rw [← e] at this
      exact this⟩
  comm f (hf : IsMonotoneSubadditive f) S T U := hf.congr (LabeledGradedFamily.mul_left_comm_le S T U) (LabeledGradedFamily.mul_left_comm_le T S U)
  one f (hf : IsMonotoneSubadditive f) S := hf.congr (LabeledGradedFamily.mul_one_le S) (LabeledGradedFamily.le_mul_one S)
  rowSchedule f (hf : IsMonotoneSubadditive f) U := ⟨hf.nonneg U, hf.le_size_add_one_mul U⟩

theorem exists_gradedValuation_of_mul [Nonempty P] {G : ℝ} (hG : 0 < G) {g : LabeledGradedFamily P B → ℝ} (h : IsMonotoneSubadditive g)
    (h1 : g 1 = 1) (hm : ∀ S U, g (S * U) = g S * g U) :
    ∃ ψ : GradedValuation P B G, ∀ S : LabeledGradedFamily P B, S.T ≠ 0 → ψ.val S.T S.y = G * Real.log (g S) := by
  classical
  have one_le_of_size : ∀ S : LabeledGradedFamily P B, S.T ≠ 0 → 1 ≤ g S := fun S hS => h1 ▸ h.mono _ _ (LabeledGradedFamily.one_le_height hS)
  obtain ⟨v, hVDef⟩ : ∃ v : LabeledGradedFamily P B → ℝ, ∀ S, v S = if S.T = 0 then 0 else G * Real.log (g S) :=
    ⟨_, fun _ => rfl⟩
  have vS : ∀ S : LabeledGradedFamily P B, S.T ≠ 0 → v S = G * Real.log (g S) := fun S hS =>
    (hVDef S).trans (if_neg hS)
  have hVMono : ∀ S T : LabeledGradedFamily P B, S.Le T → S.T ≠ 0 → v S ≤ v T := fun S T hST hS => by
    rw [vS S hS, vS T (LocallyRestricts.ne_zero_of_ne_zero hST hS)]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (one_pos.trans_le (one_le_of_size S hS)) (h.mono _ _ hST)) hG.le
  have hVEqOfMutualLe : ∀ S T : LabeledGradedFamily P B, S.Le T → T.Le S → T.T ≠ 0 → v S = v T := fun S T h2 h3 hT =>
    le_antisymm (hVMono S T h2 (LocallyRestricts.ne_zero_of_ne_zero h3 hT)) (hVMono T S h3 hT)
  have hVMul : ∀ S U R : LabeledGradedFamily P B, R.Le (S * U) → (S * U).Le R → S.T ≠ 0 → U.T ≠ 0 →
      v R = v S + v U := fun S U R h2 h3 hS hU => by
    rw [vS R (LocallyRestricts.ne_zero_of_ne_zero h3 (gradedOuterProduct_ne_zero hS hU)), vS S hS, vS U hU, h.congr h2 h3, hm,
      Real.log_mul (zero_lt_one.trans_le (one_le_of_size S hS)).ne' (zero_lt_one.trans_le (one_le_of_size U hU)).ne',
      mul_add]
  have ex : ∀ S : LabeledGradedFamily P B, S.T ≠ 0 → Real.exp (v S / G) = g S := fun S hS => by
    rw [vS S hS, mul_div_cancel_left₀ _ hG.ne', Real.exp_log (one_pos.trans_le (one_le_of_size S hS))]
  refine ⟨{ val := fun T y => v ⟨_, _, _, _, T, y⟩
            zero := fun _ => (hVDef _).trans (if_pos rfl)
            res := fun _ hST hS => hVMono _ _ (LocallyRestricts.of_rat_restricts hST) hS
            step := fun _ hST hS => hVMono _ _ (LocallyRestricts.of_forwardStep hST) hS
            mul := fun y hS hT => hVMul _ _ _ (tensor_restricts_outerProduct _ _ y) (outerProduct_restricts_tensor _ _ y) hS hT
            push := fun f T y hT => by apply hVEqOfMutualLe; exacts [push_restricts f T y, locally_restricts_push f T y, hT]
            preservesRelation2 := ?one, add := ?add }, vS⟩
  case one =>
    intro V X _ _ _ T y hy
    beta_reduce
    by_cases h0 : StructuralData.trivialGrading B T = 0
    · exact (hVDef _).trans (if_pos h0)
    obtain ⟨p, hp⟩ : ∃ p, ∀ v, y v = p := (isEmpty_or_nonempty V).elim
      (fun _ => ⟨Classical.arbitrary P, isEmptyElim⟩) fun ⟨v₀⟩ => ⟨y v₀, (hy · v₀)⟩
    have hle := (h.mono ⟨_, _, _, _, StructuralData.trivialGrading B T, y⟩ 1 (LocallyRestricts.of_grade_equiv_and_local_kernel (fun _ => .refl _)
      (fun _ _ w => w) (fun _ _ _ => 1) (K := fun a _ => T a)
      (DependsOnlyOnLabel.compare_of_coordinate_dependence (p := p) fun a a' _ _ ha _ => congrArg T (funext fun v => ha v (hp v)))
      fun _ _ x => show T x = (∏ _ : B, (1 : ℚ)) * ∑ _ : (∀ v : Empty, Unit), T x * 1 by
        simp [Fintype.sum_unique])).trans_eq h1
    rw [vS _ h0, le_antisymm hle (one_le_of_size _ h0), Real.log_one, mul_zero]
  case add =>
    intro Z W V X _ _ _ _ _ S T y hS hT hST
    beta_reduce
    rw [ex _ hST, ex _ hS, ex _ hT]
    exact h.add ⟨_, _, _, _, S, y⟩ S T

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
