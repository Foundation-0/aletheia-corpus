/- Reading edition
Reindexes auxiliary assignments along orbit representatives to express combined template
tensors as sums of products of local trimmed factors, and bounds each factor's cube input
size.
-/

module
public import P.Auxiliary.T.TemplateFactorCostBoundsPart2
public import P.Auxiliary.P.PermutationExpansionContractionFrameworkPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.GroupTensor
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G StepIndex IsPlaneNorm N : Type} [Fintype H] [Fintype G] [Fintype StepIndex] [Fintype IsPlaneNorm] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : ControlTemplate H G IsPlaneNorm ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : StepIndex × N ≃ BinaryVector l) (v₀ : H) (i₀ : G)
  (e : LayeredLayout κ H StepIndex IsPlaneNorm ((Bool × Fin β) × N) (BinaryVector l)) (e' : H × Bool × Fin β ≃ Fin r)

def blockInput (x : H → Bool × Fin β → LatticeExpression l) (b : StepIndex) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def vertexFactor2 (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → LatticeExpression l) : LaurentPoly :=
  indicator2 (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.embeddedSlotCompression e (a (.inr ((false, i₀), 0))) else 1) * T.branchSpace e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def activeBoolBitCount (κ : ℕ) (s : TriState) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → LatticeExpression l) : LaurentPoly :=
  indicator2 (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (indicator2 (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.combinedTensor fl κ s (blockInput ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def witnessEquiv : ((StepIndex → (H × G) × Fin ld × N → F) × (H × G → LatticeExpression l)) ≃ (H × G → Fin (ld + 1) → LatticeExpression l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma sum_root_factors_eq (h : IsTransitive fl) (x : H → Bool × Fin β → LatticeExpression l) :
    ∑ θ : H × G → Fin (ld + 1) → LatticeExpression l, ∏ v, vertexFactor2 T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (incidentEdge2 fl v q.1) q.2) =
      T.combinedTensor fl κ none (blockInput ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (witnessEquiv ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [vertexFactor2, witnessEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  refine (sum_orbit_constant_eq h i₀ fun v y => (if v = v₀ then T.embeddedSlotCompression e y else 1) *
    T.branchSpace e v y (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (incidentEdge2 fl v p.1, p.2)).trans ?_
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  rfl

variable {fl} in
lemma sum_stage_factors_eq (h : IsTransitive fl) (s : TriState) (x : H → Bool × Fin β → LatticeExpression l) :
    ∑ θ : H × G → Fin r → LatticeExpression l, ∏ v, activeBoolBitCount T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (incidentEdge2 fl v q.1) q.2) =
      T.combinedTensor fl κ s (blockInput ε x) := by
  have : Nonempty H := ⟨v₀⟩
  refine (sum_orbit_constant_eq h i₀ fun v (Θ : Fin r → LatticeExpression l) => indicator2 (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.combinedTensor fl κ s (blockInput ε fun u t => Θ (e' (u, t))) else 1).trans ?_
  have key : ∀ Θ : Fin r → LatticeExpression l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun i => x (e'.symm i).1 (e'.symm i).2 := by
    refine fun Θ => ⟨fun hΘ => funext fun i => ?_, by rintro rfl v t; simp⟩
    obtain ⟨⟨v, t⟩, rfl⟩ := e'.surjective i
    simp [hΘ]
  simp only [Finset.prod_mul_distrib, prod_boolIndicator, Fintype.prod_ite_eq', key, sum_indicator_eq_mul_right, Equiv.symm_apply_apply]

variable [Val] {T} (hd : hasSizeBound 1 T.checkPoly) (hWitness : ∀ v, hasSizeBound 1 (T.stepPoly v))
  (hF : SizeParams H G StepIndex IsPlaneNorm ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma aux_space_ite {ι : Type} {s : ℕ} {Φ : (ι → F) → LaurentPoly} (h : hasSizeBound s Φ) (p : Prop) [Decidable p] :
    hasSizeBound s fun x => if p then Φ x else 1 := by
  by_cases hp : p
  · exact congr_fun2 h fun x => by simp [hp]
  · exact congr_fun2 representable_one fun x => by simp [hp]

include hd hWitness hF
lemma root_factor_cube_size (v : H) :
    hasCubeInputSize ((2 * card G + 1) * 2 ^ l + 400404 * scaleParameter (card StepIndex) R σ) (vertexFactor2 T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × BinaryVector l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  unfold hasCubeInputSize
  refine hasSizeBound.mono (hasSizeBound.mul (indicator_forall fun p => circuit_indicator_eq (f := fun x q => x (.inr (p, 0), q))
      (g := fun x q => x (.inr ((false, i₀), 0), q)) (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _)
    (hasSizeBound.mul (aux_space_ite (root_factor_cost hd hF e (Θ := fun x q => x (.inr ((false, i₀), 0), q)) fun _ => DependsOnOneCoord.coord3 _) (v = v₀))
      (size_bound_branch_space hWitness hF e v (Θ := fun x q => x (.inr ((false, i₀), 0), q))
        (x := fun x b p => x (.inl p.1, ε (b, p.2))) (w := fun x b p => x (.inr (p.1, p.2.1.succ), ε (b, p.2.2)))
        (fun _ => DependsOnOneCoord.coord3 _) (fun _ _ => DependsOnOneCoord.coord3 _) fun _ _ => DependsOnOneCoord.coord3 _))) (le_of_eq ?_) fun x => rfl
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

lemma stage_factor_cube_size (t₀ : Fin β) (s : TriState) (v : H) :
    hasCubeInputSize ((2 * card G * r + 2 * β) * 2 ^ l + 402 * scaleParameter (card StepIndex) R σ) (activeBoolBitCount T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × BinaryVector l) := ⟨(.inl (true, t₀), 0)⟩
  unfold hasCubeInputSize
  refine hasSizeBound.mono (hasSizeBound.mul (indicator_forall fun p => indicator_forall fun t => circuit_indicator_eq (f := fun x q => x (.inr (p, t), q))
      (g := fun x q => x (.inr ((false, i₀), t), q)) (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _)
    (hasSizeBound.mul (indicator_forall fun t => circuit_indicator_eq (f := fun x q => x (.inr ((false, i₀), e' (v, t)), q))
      (g := fun x q => x (.inl t, q)) (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _)
      (aux_space_ite (combined_tensor_cost hd hWitness hF fl s (X := fun x b k => x (.inr ((false, i₀), e' (k.1, k.2.1)), ε (b, k.2.2)))
        fun _ _ => DependsOnOneCoord.coord3 _) (v = v₀)))) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  · simp only [activeBoolBitCount]
    congr 1
    exact bool_indicator_congr (forall_congr' fun p => funext_iff.symm)

include ε v₀ i₀ e in
lemma exists_cube_assignment {fl} (h : IsTransitive fl) (hβ : 0 < β) : ∃ A : DecodeBudget.TranslationFactorFamily (LatticeExpression l) H G β ld,
    (∀ (x : H → Bool × Fin β → LatticeExpression l) s, ∑ θ : H × G → Fin (DecodeBudget.translationEdgeArity (card H) β ld s) → LatticeExpression l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (incidentEdge2 fl v q.1) q.2) = T.combinedTensor fl κ s (blockInput ε x)) ∧
    ∀ s v, hasCubeInputSize ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * scaleParameter (card StepIndex) R σ) (A s v) := by
  have hc : card (H × Bool × Fin β) = 2 * β * card H := by simp [Fintype.card_prod]; ring
  let e' := Fintype.equivFinOfCardEq hc
  refine ⟨fun s => match s with
    | none => vertexFactor2 T ε v₀ i₀ e
    | some c => activeBoolBitCount T fl ε v₀ i₀ e' κ (some c), fun x s => ?_, fun s v => ?_⟩
  · cases s with
    | none => exact sum_root_factors_eq T ε v₀ i₀ e h x
    | some c => exact sum_stage_factors_eq T ε v₀ i₀ e' h (some c) x
  · cases s with
    | none =>
      refine of_size_le (root_factor_cube_size ε v₀ i₀ e hd hWitness hF v) (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _)
      nlinarith
    | some c =>
      refine of_size_le (stage_factor_cube_size fl ε v₀ i₀ e' hd hWitness hF ⟨0, hβ⟩ (some c) v) (add_le_add (Nat.mul_le_mul_right _ ?_) (by omega))
      nlinarith

end
end AuxiliaryTheory.SignedSumProduct.GroupTensor
