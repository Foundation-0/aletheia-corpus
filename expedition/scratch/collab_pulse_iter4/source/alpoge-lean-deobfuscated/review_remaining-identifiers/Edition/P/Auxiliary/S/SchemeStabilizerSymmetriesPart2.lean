/- Reading edition
Defines the stabilizer subgroup of a tensor and its coordinate projections, showing
position permutations and word permutations preserve scheme slices and act transitively on
supported coordinates.
-/

module

public import P.Auxiliary.S.SchemeTensorSliceSupportPart3
public import P.Auxiliary.R.ReplicatedTensorSpreadGainPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.MatrixConstruction2

def tensorStabilizer {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) :
    Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def stabilizerProjection {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) :
    tensorStabilizer T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (tensorStabilizer T).subtype

theorem slice_invariant_of_perm_and_maps {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ∀ v, X v → X v)
    (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) :
    coordinateSubmodule c T n τ (fun v k => e k v (z v (σ k))) = coordinateSubmodule c T n τ z := by
  have hn (v) : left_independent_input_proof (c v) (fun k => e k v (z v (σ k))) = left_independent_input_proof (c v) (z v) :=
    (funext fun _ => count_eq_of_iff fun k => by rw [hc]).trans (counts_comp_perm _ (z v) σ)
  by_cases h : ∀ v, left_independent_input_proof (c v) (z v) = τ v
  · rw [slice_eq_pow_of_counts_eq c T fun v => (hn v).trans (h v), slice_eq_pow_of_counts_eq c T h, scale2, scale2]
    simp only [hT]
    exact Equiv.prod_comp σ fun k => T fun v => z v k
  · rw [slice_eq_zero_of_counts_ne c T h, slice_eq_zero_of_counts_ne c T fun h' => h fun v => (hn v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : PathScheme BinaryIndex ρ κ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

def permuteWordPositions (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (SchemeAlphabet ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem permute_word_positions_assignment (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : CMFieldProperties2 I j)
    (v : SchemeVertex E) :
    permuteWordPositions g (schemeAssignment s I E j r i ω v) = schemeAssignment s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem scheme_tensor_permute_positions (g : Equiv.Perm (Fin (2 ^ j))) (z : SchemeVertex E → SchemeAlphabet ρ κ I j) :
    schemeTensor s I E j (fun v => permuteWordPositions g (z v)) = schemeTensor s I E j z := by
  unfold schemeTensor
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (MulAction.toPerm (β := CMFieldProperties2 I j) g)]
  refine sum_congr rfl fun ω _ => ?_
  classical
  simp only [funext_iff, MulAction.toPerm_apply, ← permute_word_positions_assignment, Equiv.apply_eq_iff_eq]

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    Equiv.Perm (Fin n → SchemeAlphabet ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => permuteWordPositions (g k))

theorem move_mem_tensor_stabilizer (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ tensorStabilizer (typeModel s I E j n τ) := fun x =>
  slice_invariant_of_perm_and_maps σ (fun k _ => permuteWordPositions (g k)) (fun k => scheme_tensor_permute_positions (g k)) (fun _ _ _ => rfl) x

theorem exists_move_of_type_model_ne_zero (b : Bool) {x x' : SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j}
    (hx : typeModel s I E j n τ x ≠ 0) (hx' : typeModel s I E j n τ x' ≠ 0) :
    ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := exists_admissible_of_apply_ne_zero hx
  obtain ⟨r', i', ω', ho', rfl⟩ := exists_admissible_of_apply_ne_zero hx'
  obtain ⟨σ, hσ⟩ := exists_perm_of_counts_eq ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, funext fun k => ?_⟩
  have e := hσ k
  show permuteWordPositions (g k) (schemeAssignment s I E j (r (σ k)) (i (σ k)) (ω (σ k)) (.inl b)) = _
  rw [permute_word_positions_assignment, hg k]
  cases b <;> simp only [stepIndex, schemeAssignmentTuple, schemeAssignment, Sum.inl.injEq, Sum.inr.injEq] at e ⊢ <;> rw [e]

omit [Fintype ρ] [Fintype κ] in
theorem column_assignment_eq_imp {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties2 I j}
    (h : schemeAssignmentTuple s E r i ω (.inl false) = schemeAssignmentTuple s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [schemeAssignmentTuple, schemeAssignment, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => CMFieldProperties2.class_word_bot_injective (h' k).2⟩

omit [Fintype ρ] [Fintype κ] in
theorem row_assignment_eq_imp {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → CMFieldProperties2 I j}
    (h : schemeAssignmentTuple s E r i ω (.inl true) = schemeAssignmentTuple s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [schemeAssignmentTuple, schemeAssignment, Prod.mk.injEq, Sum.inr.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => CMFieldProperties2.class_word_bot_injective (h' k).2⟩

theorem dyadic_scale_pos (j : ℕ) : 0 < dyadicScale j := Real.sqrt_pos.2 (by positivity)

theorem scheme_labels_eq_scaled_labels (E : Finset ℝ) (j : ℕ) (L : ℝ) :
    schemeLabels E j L = trapezoidPositions (fun e : E => e * dyadicScale j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem chainedSymmetricConfig (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (hMNonneg10 : 0 ≤ M)
    (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M) (h : typeModel s I E j n τ ≠ 0) :
    ChainedSymmetricConfig (typeModel s I E j n τ) (fun e : E => e * dyadicScale j) (M * dyadicScale j)
      (tensorStabilizer (typeModel s I E j n τ)) (stabilizerProjection _) := by
  have hw := (dyadic_scale_pos j).le
  refine ⟨h, mul_nonneg hMNonneg10 hw, fun e => ⟨mul_nonneg (hM e e.2).1 hw,
    mul_le_mul_of_nonneg_right (hM e e.2).2 hw⟩, ?_, ?_, fun g => g.2, fun b x x' hx hx' => ?_⟩
  · intro x x' hx hx' ho e
    obtain ⟨r, i, ω, -, rfl⟩ := exists_admissible_of_apply_ne_zero hx
    obtain ⟨r', i', ω', -, rfl⟩ := exists_admissible_of_apply_ne_zero hx'
    obtain ⟨rfl, rfl⟩ := column_assignment_eq_imp ho
    rfl
  · intro x x' hx hx' e e' hee he
    obtain ⟨r, i, ω, -, rfl⟩ := exists_admissible_of_apply_ne_zero hx
    obtain ⟨r', i', ω', -, rfl⟩ := exists_admissible_of_apply_ne_zero hx'
    have hle : (e : ℝ) ≤ e' := le_of_mul_le_mul_right hee (dyadic_scale_pos j)
    funext k
    have h1 := congrFun he k
    simp only [schemeAssignmentTuple, schemeAssignment, Prod.mk.injEq, Sum.inl.injEq] at h1 ⊢
    obtain ⟨hi, hl⟩ := h1
    rw [hi] at hl ⊢
    exact ⟨rfl, CMFieldProperties2.class_word_eq_of_le (hmono _ hle) hl⟩
  · obtain ⟨σ, g, e⟩ := exists_move_of_type_model_ne_zero b hx hx'
    exact ⟨⟨_, move_mem_tensor_stabilizer σ g⟩, e⟩

end AuxiliaryTheory.PlanarValuation.MatrixConstruction2
