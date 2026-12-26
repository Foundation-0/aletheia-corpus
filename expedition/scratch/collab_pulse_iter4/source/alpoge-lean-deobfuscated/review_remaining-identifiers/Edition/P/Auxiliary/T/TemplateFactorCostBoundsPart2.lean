/- Reading edition
Introduces size parameters and a scale function, then bounds the auxiliary-space cost of
flag checks, slot extraction, slot compression, root and vertex factors, and the combined
tensor.
-/

module

public import P.Auxiliary.C.ControlTemplateTensorAssembly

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

variable [Val] {H G StepIndex IsPlaneNorm L Y P ι : Type} [Fintype H] [Fintype G] [Fintype StepIndex] [Fintype IsPlaneNorm] [Fintype L] [Fintype Y]
  [Fintype P] [Nonempty ι] {κ σ R : ℕ}

structure SizeParams (H G StepIndex IsPlaneNorm L Y : Type) [Fintype H] [Fintype G] [Fintype StepIndex] [Fintype IsPlaneNorm] [Fintype L] [Fintype Y]
    (κ σ R : ℕ) : Prop where
  pos : 0 < card StepIndex
  slots : 2 * κ ≤ card StepIndex
  log : 2 * card StepIndex ≤ 2 ^ σ
  bits : card (TriBits ⊕ IsPlaneNorm) + card (H × L) + card L + card ((H × G) × Y) + card H + 1 ≤ R

def scaleParameter (m R σ : ℕ) : ℕ := m * (R + σ + 1) * (σ + 1) ^ 2

omit [Val] in
lemma le_scale_parameter (m R σ : ℕ) : m * R + m * (σ + 1) ≤ scaleParameter m R σ := by
  rw [scaleParameter, ← mul_add, add_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {T : ControlTemplate H G IsPlaneNorm L Y} (hd : hasSizeBound 1 T.checkPoly) (hWitness : ∀ v, hasSizeBound 1 (T.stepPoly v)) (hF : SizeParams H G StepIndex IsPlaneNorm L Y κ σ R)
include hF

lemma admissible_flags_cost {c : (ι → F) → StepIndex → TriBits ⊕ IsPlaneNorm → F} (hc : ∀ j k, DependsOnOneCoord (c · j k)) (s : TriState) :
    hasSizeBound (400 * scaleParameter (card StepIndex) R σ) fun x => indicator2 (AdmissibleFlags κ s (c x)) := by
  refine of_size_le (admissible_flags_indicator_small (w := σ) hc (by have := hF.log; have := hF.pos; omega) s) ?_
  have := le_scale_parameter (card StepIndex) R σ
  have := Nat.mul_le_mul_right (σ + 1) (show card StepIndex + 1 ≤ 2 * card StepIndex by have := hF.pos; omega)
  nlinarith [Nat.zero_le (card StepIndex * R)]

lemma slot_extraction_cost {K : Type} [Fintype K] (hK : card K ≤ R) {act : (ι → F) → StepIndex → F} {val : (ι → F) → StepIndex → K → F}
    {out : (ι → F) → Fin (2 * κ) → K → F} (ha : ∀ j, DependsOnOneCoord (act · j)) (h1 : ∀ j k, DependsOnOneCoord (val · j k))
    (h2 : ∀ j k, DependsOnOneCoord (out · j k)) : hasSizeBound (200000 * scaleParameter (card StepIndex) R σ) fun x =>
      indicator2 (∀ i : Fin (2 * κ), out x i = valueAtRank (act x · = 1) (val x) i) := by
  have := hF.slots
  refine of_size_le (compaction_rule ι StepIndex K σ (2 * κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10 ^ 5 * (2 * card StepIndex) * (R + σ + 1) * (σ + 1) ^ 2 := by gcongr; omega
    _ = _ := by rw [scaleParameter]; ring

include hd in
lemma slot_compression_cost {c : (ι → F) → StepIndex → TriBits ⊕ IsPlaneNorm → F} {sl : (ι → F) → Fin (2 * κ) → H × L → F} (hc : ∀ j k, DependsOnOneCoord (c · j k))
    (hs : ∀ j k, DependsOnOneCoord (sl · j k)) : hasSizeBound (200003 * scaleParameter (card StepIndex) R σ) fun x => T.slotCompression (c x) (sl x) := by
  have hb := hF.bits
  have w : ∀ t, DependsOnOneCoord fun x : ι ⊕ StepIndex × H × L → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  refine of_size_le (sum_aux_vars (B := StepIndex × H × L) ((indicator_and
    (indicator_forall fun q : StepIndex × H × L => atom_relation ((hc q.1 fail).reindex2 Sum.inl) (w q) (w q) fun a b _ => a ≠ 1 → b = 0)
    (slot_extraction_cost hF (K := H × L) (by omega) (fun j => (hc j fail).reindex2 Sum.inl) (fun j k => w (j, k))
      fun j k => (hs j k).reindex2 Sum.inl)).mul (prod_uniform fun b : StepIndex => hd.comp
        (g := fun x => Sum.elim (c (fun i => x (.inl i)) b) fun p => x (.inr (b, p))) ?_))) ?_
  · rintro (k | k); exacts [(hc b k).reindex2 Sum.inl, w _]
  · have := le_scale_parameter (card StepIndex) R σ
    have := Nat.mul_le_mul_left (card StepIndex) (show card (H × L) ≤ R by omega)
    have := Nat.mul_le_mul_left (card StepIndex) (show 1 ≤ R by omega)
    rw [Fintype.card_prod StepIndex]
    omega

include hd in
lemma root_factor_cost (e : LayeredLayout κ H StepIndex IsPlaneNorm L P) {Θ : (ι → F) → P → F} (hΘ : ∀ p, DependsOnOneCoord (Θ · p)) :
    hasSizeBound (card P + 200403 * scaleParameter (card StepIndex) R σ) fun x => T.embeddedSlotCompression e (Θ x) :=
  of_size_le ((indicator_forall fun p : P => atom_relation (hΘ p) (hΘ p) (hΘ p) fun a _ _ => (¬ ∃ a, e a = p) → a = 0).mul
    ((admissible_flags_cost hF (fun _ _ => hΘ _) none).mul (slot_compression_cost hd hF (fun _ _ => hΘ _) fun _ _ => hΘ _))) (by omega)

include hWitness in
lemma size_bound_branch_space (e : LayeredLayout κ H StepIndex IsPlaneNorm L P) (v : H) {Θ : (ι → F) → P → F} {x : (ι → F) → StepIndex → L → F}
    {w : (ι → F) → StepIndex → (Bool × G) × Y → F} (hΘ : ∀ p, DependsOnOneCoord (Θ · p)) (hx : ∀ b l, DependsOnOneCoord (x · b l))
    (hw : ∀ b l, DependsOnOneCoord (w · b l)) : hasSizeBound (200001 * scaleParameter (card StepIndex) R σ) fun a => T.branchSpace e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine of_size_le ((slot_extraction_cost hF (K := L) (by omega) (fun j => hΘ _) hx fun j k => hΘ _).mul
    (prod_uniform fun b : StepIndex => (hWitness v).comp
      (g := fun a => Sum.elim (fun k => Θ a (e (.inl (b, k)))) (Sum.elim (x a b) (w a b))) ?_)) ?_
  · rintro (k | k | k); exacts [hΘ _, hx _ _, hw _ _]
  · have := le_scale_parameter (card StepIndex) R σ
    have := Nat.mul_le_mul_left (card StepIndex) (show 1 ≤ R by omega)
    omega

omit hF in
include hd hWitness in
lemma matrix_block_sum_cost (fl : G → Equiv.Perm H) {c : (ι → F) → TriBits ⊕ IsPlaneNorm → F} {x : (ι → F) → H × L → F} (hc : ∀ k, DependsOnOneCoord (c · k))
    (hx : ∀ k, DependsOnOneCoord (x · k)) : hasSizeBound (card ((H × G) × Y) + (1 + card H * 1)) fun a => ∑ u, T.matrixBlock fl (c a) (x a) u := by
  refine sum_aux_vars (B := (H × G) × Y) ((hd.comp
    (g := fun a => Sum.elim (c fun i => a (.inl i)) (x fun i => a (.inl i))) ?_).mul (prod_uniform fun v : H => (hWitness v).comp
      (g := fun a => Sum.elim (c fun i => a (.inl i)) (Sum.elim (fun l => x (fun i => a (.inl i)) (v, l))
        fun p => a (.inr (incidentEdge2 fl v p.1, p.2)))) ?_))
  · rintro (k | k); exacts [(hc k).reindex2 Sum.inl, (hx k).reindex2 Sum.inl]
  · rintro (k | k | k); exacts [(hc k).reindex2 Sum.inl, (hx _).reindex2 Sum.inl, DependsOnOneCoord.coord3 _]

include hd hWitness in
lemma combined_tensor_cost (fl : G → Equiv.Perm H) (s : TriState) {X : (ι → F) → StepIndex → H × L → F} (hX : ∀ b k, DependsOnOneCoord (X · b k)) :
    hasSizeBound (402 * scaleParameter (card StepIndex) R σ) fun a => T.combinedTensor fl κ s (X a) := by
  have hb := hF.bits
  have w : ∀ t, DependsOnOneCoord fun x : ι ⊕ StepIndex × (TriBits ⊕ IsPlaneNorm) → F => x (.inr t) := fun t => DependsOnOneCoord.coord3 _
  refine (sum_aux_vars (B := StepIndex × (TriBits ⊕ IsPlaneNorm)) ((admissible_flags_cost hF (fun j k => w (j, k)) s).mul
    (prod_uniform fun b : StepIndex => matrix_block_sum_cost hd hWitness fl (fun k => w (b, k)) fun k => (hX b k).reindex2 Sum.inl))).mono ?_ fun a => ?_
  · have := le_scale_parameter (card StepIndex) R σ
    have := Nat.mul_le_mul_left (card StepIndex) (show card (TriBits ⊕ IsPlaneNorm) ≤ R by omega)
    have := Nat.mul_le_mul_left (card StepIndex) (show card ((H × G) × Y) + (1 + card H * 1) ≤ R by omega)
    rw [Fintype.card_prod StepIndex]
    omega
  · rw [ControlTemplate.combinedTensor, ← sum_uncurry]; rfl

end
end AuxiliaryTheory.SignedSumProduct.GroupTensor
