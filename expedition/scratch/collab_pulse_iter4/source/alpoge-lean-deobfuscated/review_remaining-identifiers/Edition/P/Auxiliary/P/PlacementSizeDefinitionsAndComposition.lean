/- Reading edition
Defines placement size predicates for local and translation-invariant maps and shows
monotonicity and lifting by shifts. Composing placements adds their sizes plus a
restriction term and combines their admissibility conditions.
-/

module
public import P.Auxiliary.P.PartialInjectionActionComposition

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.IndexSet
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {J J' P Q C Kv ι : Type} {s s' T : ℕ}

lemma hasTranslationInvariantSize_of_unique_extension {B : Type} [Fintype B] {p : (BinaryVector T → ι ⊕ B → F) → Prop} {q : (BinaryVector T → ι → F) → Prop}
    (h : hasTranslationInvariantSize s fun x => indicator2 (p x)) (f : (BinaryVector T → ι → F) → BinaryVector T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : hasTranslationInvariantSize (card B + s) fun x => indicator2 (q x) :=
  translated_mono_congr (translated_sum_aux h) le_rfl fun x => (Carry2.sum_indicator_eq_mul (f x) fun b => e x b).symm

lemma hasTranslationInvariantSize_and {p q : (BinaryVector T → ι → F) → Prop} (h : hasTranslationInvariantSize s fun x => indicator2 (p x)) (h' : hasTranslationInvariantSize s' fun x => indicator2 (q x)) :
    hasTranslationInvariantSize (s + s') fun x => indicator2 (p x ∧ q x) :=
  translated_mono_congr (translated_mul h h') le_rfl fun x => bool_indicator_and _ _

lemma hasTranslationInvariantSize_forall {I : Type} [Fintype I] {p : I → (BinaryVector T → ι → F) → Prop} (h : ∀ i, hasTranslationInvariantSize s fun x => indicator2 (p i x)) :
    hasTranslationInvariantSize (card I * s) fun x => indicator2 (∀ i, p i x) := by
  have key (S : Finset I) : hasTranslationInvariantSize (S.card * s) fun x => indicator2 (∀ i ∈ S, p i x) := by
    induction S using Finset.induction_on with
    | empty => exact translated_mono_congr (translated_representation_laws.loc (T := T) (representable_one (s := 0) (ι := ι))) (by simp) fun x => by simp [indicator2]
    | insert a S ha ih =>
      exact translated_mono_congr (hasTranslationInvariantSize_and (h a) ih) (by rw [Finset.card_insert_of_notMem ha]; exact le_of_eq (by ring))
        fun x => by simp [forall_eq_or_imp]
  exact translated_mono_congr (key univ) (by simp) fun x => by simp

variable [Fintype J] [Fintype J']

def HasPlacementSize (Kv : Type) (s : ℕ) (Good : (J → C → F) → Prop) (φ : (J → C → F) → J → Option P) : Prop :=
  hasSizeBound s fun x : (J ⊕ P) × (C ⊕ Kv) → F => indicator2 (Good (fun a t => x (.inl a, .inl t)) ∧
    ∀ p r, x (.inr p, r) = routedValue2 (φ fun a t => x (.inl a, .inl t)) (fun a => x (.inl a, r)) p)

def HasInvariantPlacementSize (Kv : Type) (s : ℕ) (Good : (BinaryVector T × J → C → F) → Prop)
    (Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × P)) : Prop :=
  hasTranslationInvariantSize s fun x : BinaryVector T → (J ⊕ P) × (C ⊕ Kv) → F => indicator2 (Good (fun o t => x o.1 (.inl o.2, .inl t)) ∧
    ∀ g p r, x g (.inr p, r) = routedValue2 (Ψ fun o t => x o.1 (.inl o.2, .inl t)) (fun o => x o.1 (.inl o.2, r)) (g, p))

lemma HasInvariantPlacementSize.mono {Good : (BinaryVector T × J → C → F) → Prop} {Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × P)}
    (h : HasInvariantPlacementSize Kv s Good Ψ) (hs : s ≤ s') : HasInvariantPlacementSize Kv s' Good Ψ :=
  translated_mono_congr h hs fun _ => rfl

lemma HasPlacementSize.shiftPlacement {Good : (J → C → F) → Prop} {φ : (J → C → F) → J → Option P} (h : HasPlacementSize Kv s Good φ) (d : P → BinaryVector T) :
    HasInvariantPlacementSize Kv s (fun c => ∀ g, Good fun a => c (g, a)) fun c => shiftPlacement d fun g => φ fun a => c (g, a) := by
  refine translated_mono_congr (translated_product_of_local (T := T) (reindex_vars h fun y => ((Sum.elim 0 d y.1 : BinaryVector T), y))) le_rfl fun x => ?_
  rw [← indicator_forall_eq_prod]; congr 1
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero, eq_iff_iff]
  constructor
  · rintro ⟨hG, hm⟩ g
    refine ⟨hG g, fun p r => ?_⟩
    rw [hm (g + d p) p r, action_shift_placement]
  · intro H
    refine ⟨fun g => (H g).1, fun g p r => ?_⟩
    have e := (H (g - d p)).2 p r; rw [sub_add_cancel] at e
    have e2 := action_shift_placement (d := d) (φ := fun g => φ fun a t => x g (.inl a, .inl t))
      (fun o => x o.1 (.inl o.2, r)) (g - d p) p
    rw [sub_add_cancel] at e2; rw [e, e2]

def leftOutputKeys {O G : Type} [Fintype O] (Ψ : O → Option (G × (J' ⊕ P))) (c : O → C → F) (o : G × J') (t : C) : F :=
  routedValue2 (restrictLeft Ψ) (c · t) o

lemma HasInvariantPlacementSize.composeLeft [Fintype C] [Fintype Kv] {Good : (BinaryVector T × J → C → F) → Prop} {OtherGrowthFunction : (BinaryVector T × J' → C → F) → Prop}
    {Ψ : (BinaryVector T × J → C → F) → BinaryVector T × J → Option (BinaryVector T × (J' ⊕ P))}
    {leftMap2 : (BinaryVector T × J' → C → F) → BinaryVector T × J' → Option (BinaryVector T × Q)} (h : HasInvariantPlacementSize Kv s Good Ψ) (h' : HasInvariantPlacementSize Kv s' OtherGrowthFunction leftMap2) :
    HasInvariantPlacementSize Kv (card J' * (card C + card Kv) + (s + s')) (fun c => Good c ∧ OtherGrowthFunction (leftOutputKeys (Ψ c) c))
      fun c => composeLeft (Ψ c) (leftMap2 (leftOutputKeys (Ψ c) c)) := by
  let r1 : (J ⊕ (J' ⊕ P)) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun a => .inl (.inl a, i.2)) fun k => k.elim (fun j => .inr (j, i.2)) fun p => .inl (.inr (.inr p), i.2)
  let r2 : (J' ⊕ Q) × (C ⊕ Kv) → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) ⊕ J' × (C ⊕ Kv) := fun i =>
    i.1.elim (fun j => .inr (j, i.2)) fun q => .inl (.inr (.inl q), i.2)
  have H := hasTranslationInvariantSize_and (translated_comp_coordwise (f := fun z i => z (r1 i)) h fun i => ⟨r1 i, id, fun _ => rfl⟩)
    (translated_comp_coordwise (f := fun z i => z (r2 i)) h' fun i => ⟨r2 i, id, fun _ => rfl⟩)
  let c : (BinaryVector T → (J ⊕ (Q ⊕ P)) × (C ⊕ Kv) → F) → BinaryVector T × J → C → F := fun x o t => x o.1 (.inl o.2, .inl t)
  have H2 := hasTranslationInvariantSize_of_unique_extension (q := fun x => (Good (c x) ∧ OtherGrowthFunction (leftOutputKeys (Ψ (c x)) (c x))) ∧ ∀ g p r,
      x g (.inr p, r) = routedValue2 (IndexSet.composeLeft (Ψ (c x)) (leftMap2 (leftOutputKeys (Ψ (c x)) (c x)))) (fun o => x o.1 (.inl o.2, r)) (g, p)) H
    (fun x g coordIdx2 => routedValue2 (restrictLeft (Ψ (c x))) (fun o => x o.1 (.inl o.2, coordIdx2.2)) (g, coordIdx2.1)) ?_
  · rw [show card J' * (card C + card Kv) = card (J' × (C ⊕ Kv)) by simp]
    exact H2
  intro x b
  constructor
  · rintro ⟨⟨hG, h1⟩, hG', h2⟩
    have hb : b = fun g coordIdx2 => routedValue2 (restrictLeft (Ψ (c x))) (fun o => x o.1 (.inl o.2, coordIdx2.2)) (g, coordIdx2.1) := by
      funext g coordIdx2
      rw [action_restrict_left]; exact h1 g (.inl coordIdx2.1) coordIdx2.2
    subst hb
    refine ⟨rfl, ⟨hG, hG'⟩, fun g p r => ?_⟩
    cases p with
    | inl q => rw [action_compose_left_inl]; exact h2 g q r
    | inr p => rw [action_compose_left_inr]; exact h1 g (.inr p) r
  · rintro ⟨rfl, ⟨hG, hG'⟩, hq⟩
    refine ⟨⟨hG, fun g p r => ?_⟩, hG', fun g q r => ?_⟩
    · cases p with
      | inl j => exact action_restrict_left (Ψ := Ψ (c x)) _ (g, j)
      | inr p => have e := hq g (.inr p) r; rw [action_compose_left_inr] at e; exact e
    · have e := hq g (.inl q) r; rw [action_compose_left_inl] at e; exact e

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
