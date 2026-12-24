/- Reading edition
Defines elementary constraints and their renaming action, establishes excess bounds for
weighted sums, and constructs an invariant functional satisfying every constraint.
-/

module

public import P.Auxiliary.E.ExcessBoundsInGrothendieckGroup
public import P.Auxiliary.E.EquivariantAdditiveSeparation
public import P.Auxiliary.L.LocalRenamingPermutationGroups
public import P.Analytic.S.SingleModuleReexportH

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

variable {A : ArithmeticModel}

abbrev scaleParameter (a : EquivariantBasisChanges A) : EquivariantBasisChanges A →₀ ℤ := Finsupp.single a 1

inductive ElementaryConstraint (A : ArithmeticModel) : (EquivariantBasisChanges A →₀ ℤ) → ℝ → Prop
  | neg (t : EquivariantBasisChanges A) : ElementaryConstraint A (-scaleParameter t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.basicSubs) :
      ElementaryConstraint A (scaleParameter (weightLevelSet U (generated_of_mem hU))) (-Real.binEntropy (FiniteRankModel.size2 U))
  | add (a b : EquivariantBasisChanges A) : ElementaryConstraint A (scaleParameter (a + b) - (scaleParameter a + scaleParameter b)) 0
  | sub (a b : EquivariantBasisChanges A) : ElementaryConstraint A (scaleParameter a + scaleParameter b - scaleParameter (a + b)) 0
  | commutant_bound_of_pow_sub {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.Generated S) :
      ElementaryConstraint A (scaleParameter (weightLevelSet (mapIntMatrix g S) (generated_map _ h)) - scaleParameter (weightLevelSet S h))
        (A.tau2 g S - FiniteRankModel.size2 S * Real.log (matrixHeight g) - logRowSupport g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.Generated S) :
      ElementaryConstraint A
        (scaleParameter (weightLevelSet (flat S) (generated_comap _ h)) + scaleParameter (weightLevelSet (sharp_inequalities_and_all_degrees S) (generated_map _ h))
          - scaleParameter (weightLevelSet S h))
        (A.tau2 (projLeft ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem act_mem_basicSubs (g : finiteRenamingGroup CoordSlot) {U : A.M.Sub Unit} (hU : U ∈ A.basicSubs) :
    (A.act.hom g).app Unit U ∈ A.basicSubs := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, A.act_filtration_step g x a hx⟩

def move (g : finiteRenamingGroup CoordSlot) : (EquivariantBasisChanges A →₀ ℤ) →+ (EquivariantBasisChanges A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem move_single (g : finiteRenamingGroup CoordSlot) (a : EquivariantBasisChanges A) : move g (scaleParameter a) = scaleParameter (g • a) :=
  Finsupp.mapDomain_single

theorem ElementaryConstraint.move (g : finiteRenamingGroup CoordSlot) {c : EquivariantBasisChanges A →₀ ℤ} {γ : ℝ} (h : ElementaryConstraint A c γ) :
    ElementaryConstraint A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, move_single] using ElementaryConstraint.neg (g • t)
  | step hU =>
    simpa only [move_single, smul_class, EquivariantModel.hActDim] using ElementaryConstraint.step (act_mem_basicSubs g hU)
  | add a b => simpa only [map_sub, map_add, move_single, EquivariantBasisChanges.smul_add2] using ElementaryConstraint.add (g • a) _
  | sub a b => simpa only [map_sub, map_add, move_single, EquivariantBasisChanges.smul_add2] using ElementaryConstraint.sub (g • a) _
  | commutant_bound_of_pow_sub hg h =>
    simpa only [map_sub, move_single, smul_class, SubmoduleModel.Hom.mapComm, tau_act, EquivariantModel.hActDim]
      using ElementaryConstraint.commutant_bound_of_pow_sub hg (generated_action g h)
  | cut h =>
    simpa only [map_sub, map_add, move_single, smul_class, SubmoduleModel.Hom.mapComm, SubmoduleModel.Hom.comapComm, tau_act]
      using ElementaryConstraint.cut (generated_action g h)

def ExcessPairs (A : ArithmeticModel) : Type 1 := {r : (EquivariantBasisChanges A →₀ ℤ) × ℝ // ElementaryConstraint A r.1 r.2}

instance : SMul (finiteRenamingGroup CoordSlot) (ExcessPairs A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem move_one (c : EquivariantBasisChanges A →₀ ℤ) : move 1 c = c := by
  simp [move]

theorem move_mul (g h : finiteRenamingGroup CoordSlot) (c : EquivariantBasisChanges A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, mul_smul]
  rfl

instance : MulAction (finiteRenamingGroup CoordSlot) (ExcessPairs A) where
  one_smul _ := Subtype.ext (Prod.ext (move_one _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def toGrothendieckSum : (EquivariantBasisChanges A →₀ ℤ) →+ BasisChangeGrothendieckGroup A := (Finsupp.linearCombination ℤ inducedMap).toAddMonoidHom

theorem toGrothendieckSum_single (a : EquivariantBasisChanges A) : toGrothendieckSum (scaleParameter a) = inducedMap a :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

theorem ElementaryConstraint.to_ground_constraint {c : EquivariantBasisChanges A →₀ ℤ} {γ : ℝ} (h : ElementaryConstraint A c γ) : HasExcessBound (toGrothendieckSum c) γ := by
  cases h with
  | neg t => simpa only [map_neg, toGrothendieckSum_single] using HasExcessBound.neg2 t
  | step hU => simpa only [toGrothendieckSum_single] using HasExcessBound.remove_basic_tensor (HasEntropyCost.of_mem_basicSubs hU)
  | add a b => simpa only [map_sub, map_add, toGrothendieckSum_single, sub_self] using HasExcessBound.topPath (A := A)
  | sub a b => simpa only [map_sub, map_add, toGrothendieckSum_single, sub_self] using HasExcessBound.topPath (A := A)
  | commutant_bound_of_pow_sub hg h => simpa only [map_sub, toGrothendieckSum_single] using HasExcessBound.map25 (PolynomialAction.commutant_bound_of_pow_sub hg h)
  | cut h => simpa only [map_sub, map_add, toGrothendieckSum_single] using HasExcessBound.map25 (PolynomialAction.cut2 h)

def constraintCoeffs (r : ExcessPairs A) : EquivariantBasisChanges A →₀ ℤ := r.1.1

theorem weightedGeneratorSum_add (n n' : ExcessPairs A →₀ ℕ) :
    InvariantForms.natLinearCombination constraintCoeffs (n + n') = InvariantForms.natLinearCombination constraintCoeffs n + InvariantForms.natLinearCombination constraintCoeffs n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem weightedGeneratorSum_single (r : ExcessPairs A) (k : ℕ) :
    InvariantForms.natLinearCombination constraintCoeffs (Finsupp.single r k) = k • constraintCoeffs r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem weighted_sum_ground_constraint (n : ExcessPairs A →₀ ℕ) :
    HasExcessBound (toGrothendieckSum (InvariantForms.natLinearCombination constraintCoeffs n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [InvariantForms.natLinearCombination] using HasExcessBound.topPath (A := A)
  | add n n' hn hn' =>
    rw [weightedGeneratorSum_add, map_add, Finsupp.sum_add_index' (by simp) fun _ _ _ => by push_cast; ring]
    exact hn.add hn'
  | single r k =>
    rw [weightedGeneratorSum_single, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.to_ground_constraint.shift_nsmul k

def IsGeneratedByConstraints (c : EquivariantBasisChanges A →₀ ℤ) : Prop := ∃ n, InvariantForms.natLinearCombination constraintCoeffs n = c

theorem ElementaryConstraint.is_generated {c : EquivariantBasisChanges A →₀ ℤ} {γ : ℝ} (h : ElementaryConstraint A c γ) : IsGeneratedByConstraints c :=
  ⟨Finsupp.single (⟨(c, γ), h⟩ : ExcessPairs A) 1, (weightedGeneratorSum_single _ 1).trans (one_smul _ _)⟩

theorem IsGeneratedByConstraints.add {c c' : EquivariantBasisChanges A →₀ ℤ} (h : IsGeneratedByConstraints c) (h' : IsGeneratedByConstraints c') : IsGeneratedByConstraints (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', weightedGeneratorSum_add n n'⟩

theorem single_is_generated (a : EquivariantBasisChanges A) : IsGeneratedByConstraints (scaleParameter a) := by
  refine EquivariantBasisChanges.indicator2 (fun ι _ S h => ?_) a
  refine generated_induction (P := fun ι _ S => ∀ h : A.Generated S, IsGeneratedByConstraints (scaleParameter (weightLevelSet S h)))
    (fun U hU _ => (ElementaryConstraint.step hU).is_generated) ?_ ?_ ?_ ?_ h h
  · intro ι κ _ _ S S' hS hS' ih ih' _
    have e := (ElementaryConstraint.add (weightLevelSet S hS) (weightLevelSet S' hS')).is_generated.add ((ih hS).add (ih' hS'))
    rw [sub_add_cancel] at e
    exact e
  · intro ι κ _ _ e S hS ih h'
    rw [class_reindex e hS h']
    exact ih hS
  · intro ι κ _ _ g S hS hg ih _
    have e := (ElementaryConstraint.commutant_bound_of_pow_sub hg hS).is_generated.add (ih hS)
    rw [sub_add_cancel] at e
    exact e
  · intro ι κ _ _ S hS ih
    have e := (ElementaryConstraint.cut hS).is_generated.add (ih hS)
    rw [sub_add_cancel] at e
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simpa only [add_neg_cancel_right] using
        e.add (ElementaryConstraint.neg (weightLevelSet (sharp_inequalities_and_all_degrees S) (generated_map _ hS))).is_generated
    · simpa only [add_neg_cancel_comm] using
        e.add (ElementaryConstraint.neg (weightLevelSet (flat S) (generated_comap _ hS))).is_generated

theorem exists_jacobian_solution (A : ArithmeticModel) : ∃ f : EquivariantBasisChanges A → ℝ, (∀ (g : finiteRenamingGroup CoordSlot) a, f (g • a) = f a) ∧
    ∃ φ : (EquivariantBasisChanges A →₀ ℤ) →+ ℝ, (∀ a, φ (scaleParameter a) = f a) ∧ ∀ c γ, ElementaryConstraint A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hinv⟩ := InvariantForms.exists_invariant_majorant (G := finiteRenamingGroup CoordSlot) finiteRenamingGroup.finite_closure_finset
    (constraintCoeffs (A := A)) (fun r => r.1.2)
    (fun g _ _ => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => HasExcessBound.nonpos_of_zero (by simpa [hn] using weighted_sum_ground_constraint n))
    single_is_generated fun b => (ElementaryConstraint.neg b).is_generated
  refine ⟨f, hinv, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, ?_⟩
  intro c γ h
  simpa [Finsupp.linearCombination_apply, zsmul_eq_mul, constraintCoeffs] using hf (⟨(c, γ), h⟩ : ExcessPairs A)

end AuxiliaryTheory.GeneratedSubmoduleCone
