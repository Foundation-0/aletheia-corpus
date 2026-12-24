/- Reading edition
Characterizes the support of scheme tensors and their power slices through injective
assignments and admissible index words, deriving integrality and that column and row
counts match the prescribed type.
-/

module

public import P.Auxiliary.S.SchemeTypeModelsPart3
public import P.Auxiliary.T.TypeCountingAndConditionalEntropyPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.MatrixConstruction2
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset BinaryIndex} {E : Finset ℝ} {j n : ℕ}
  {s : PathScheme BinaryIndex ρ κ} {τ : SchemeVertex E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem scheme_labels_injective {r r' : ρ} {i i' : κ} {ω ω' : CMFieldProperties2 I j}
    (h : schemeAssignment s I E j r i ω = schemeAssignment s I E j r' i' ω') :
    r = r' ∧ i = i' ∧ ω = ω' := by
  have h0 := congrFun h (.inl false)
  have h1 := congrFun h (.inl true)
  simp only [schemeAssignment, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h0 h1
  exact ⟨h1.1, h0.1, CMFieldProperties2.class_word_bot_injective h0.2⟩

theorem scheme_tensor_assignment (r : ρ) (i : κ) (ω : CMFieldProperties2 I j) :
    schemeTensor s I E j (schemeAssignment s I E j r i ω) = s.v r i := by
  classical
  have key : ∀ r' i' ω', schemeAssignment s I E j r i ω = schemeAssignment s I E j r' i' ω' ↔
      r = r' ∧ i = i' ∧ ω = ω' :=
    fun _ _ _ => ⟨scheme_labels_injective, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  simp [schemeTensor, key, ite_and]

theorem exists_assignment_of_ne_zero {z : SchemeVertex E → SchemeAlphabet ρ κ I j} (h : schemeTensor s I E j z ≠ 0) :
    ∃ r i ω, z = schemeAssignment s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ω, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨r, i, ω, by_contra fun hz => h (if_neg hz), fun e => h (by simp [e])⟩

theorem scheme_tensor_integral : Integral (schemeTensor s I E j) := by
  intro z
  by_cases h : schemeTensor s I E j z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, rfl, -⟩ := exists_assignment_of_ne_zero h
  exact ⟨_, scheme_tensor_assignment r i ω⟩

def stepIndex (r : ρ) (i : κ) : SchemeVertex E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

def schemeAssignmentTuple (s : PathScheme BinaryIndex ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → CMFieldProperties2 I j)
    (v : SchemeVertex E) (k : Fin n) : SchemeAlphabet ρ κ I j :=
  schemeAssignment s I E j (r k) (i k) (ω k) v

structure AdmissibleIndexWords (s : PathScheme BinaryIndex ρ κ) (τ : SchemeVertex E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) :
    Prop where
  type : ∀ v, left_independent_input_proof (fun a => a) (fun k => stepIndex (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem assignment_word_counts (ω : Fin n → CMFieldProperties2 I j) (v : SchemeVertex E) :
    left_independent_input_proof (fun a => a.1) (schemeAssignmentTuple s E r i ω v) = left_independent_input_proof (fun a => a) fun k => stepIndex (r k) (i k) v := by
  funext l
  exact count_eq_of_iff fun k => by rcases v with (_ | _) | _ <;> exact Iff.rfl

theorem AdmissibleIndexWords.slice_apply_eq_prod (h : AdmissibleIndexWords s τ r i) (ω : Fin n → CMFieldProperties2 I j) :
    typeModel s I E j n τ (schemeAssignmentTuple s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) :=
  (slice_eq_pow_of_counts_eq _ _ fun v => (assignment_word_counts ω v).trans (h.type v)).trans
    (prod_congr rfl fun k _ => scheme_tensor_assignment _ _ _)

theorem AdmissibleIndexWords.slice_apply_ne_zero (h : AdmissibleIndexWords s τ r i) (ω : Fin n → CMFieldProperties2 I j) :
    typeModel s I E j n τ (schemeAssignmentTuple s E r i ω) ≠ 0 := by
  rw [h.slice_apply_eq_prod]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem exists_admissible_of_apply_ne_zero {z : SchemeVertex E → Fin n → SchemeAlphabet ρ κ I j} (h : typeModel s I E j n τ z ≠ 0) :
    ∃ r i ω, AdmissibleIndexWords s τ r i ∧ z = schemeAssignmentTuple s E r i ω := by
  choose r i ω hz hWitness using fun k =>
    exists_assignment_of_ne_zero (prod_ne_zero_iff.1 (pow_ne_zero_of_slice_ne_zero h) k (mem_univ k))
  obtain rfl : z = schemeAssignmentTuple s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (assignment_word_counts ω v).symm.trans (counts_eq_of_slice_ne_zero h v), hWitness⟩, rfl⟩

theorem exists_admissible_of_slice_ne_zero (h : typeModel s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → CMFieldProperties2 I j), AdmissibleIndexWords s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := exists_admissible_of_apply_ne_zero hz
  exact ⟨r, i, ω, ho⟩

theorem scheme_slice_integral : Integral (typeModel s I E j n τ) := by
  intro z
  by_cases h : typeModel s I E j n τ z = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨r, i, ω, ho, rfl⟩ := exists_admissible_of_apply_ne_zero h
  exact ⟨_, (ho.slice_apply_eq_prod ω).trans (Int.cast_prod _ _).symm⟩

omit [Fintype ρ] [Fintype κ] in
theorem AdmissibleIndexWords.mapVector (h : AdmissibleIndexWords s τ r i) : left_independent_input_proof (fun a => a) i = colCount τ := by
  funext l
  exact (count_eq_of_iff fun k => Sum.inl_injective.eq_iff.symm).trans (congrFun (h.type (.inl false)) _)

omit [Fintype ρ] [Fintype κ] in
theorem AdmissibleIndexWords.row (h : AdmissibleIndexWords s τ r i) : left_independent_input_proof (fun a => a) r = trueRowMultiplicity τ := by
  funext l
  exact (count_eq_of_iff fun k => Sum.inr_injective.eq_iff.symm).trans (congrFun (h.type (.inl true)) _)

end AuxiliaryTheory.PlanarValuation.MatrixConstruction2
