/- Reading edition
Defines selector masks and supported assignments, proves exact summation identities for
injective encodings, and bounds cut weights under summation and one-sided substitutions.
-/

module

public import P.Auxiliary.S.SelectorGadgetSpecifications
public import P.Auxiliary.B.BoundedLaurentRepresentations

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma bool_indicator_eq_one_iff {p : Prop} : (indicator2 p : F) = 1 ↔ p := by by_cases q : p <;> simp [q]
lemma bool_indicator_eq_zero_iff {p : Prop} : (indicator2 p : F) = 0 ↔ ¬ p := by by_cases q : p <;> simp [q]

def selectorMask (t : TriState) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => indicator2 (t = some c)) fun r => indicator2 (∃ j, e j = r)

lemma selector_mask_code_iff {t t' : TriState} {e : J → R} : IsSelectorCode (selectorMask t e) t' ↔ t = t' := by
  refine ⟨fun h => ?_, fun h c => h ▸ rfl⟩
  have k : ∀ c, t = some c ↔ t' = some c := fun c => by
    rw [← bool_indicator_eq_one_iff (p := t = some c), ← bool_indicator_eq_one_iff (p := t' = some c), ← h c]; rfl
  rcases t with _ | c
  · rcases t' with _ | c
    exacts [rfl, (k c).2 rfl]
  · exact ((k c).1 rfl).symm
lemma selector_state_eq_of_mask_eq {J' : Type} {t t' : TriState} {e : J → R} {e' : J' → R} (h : selectorMask t e = selectorMask t' e') : t = t' :=
  (selector_mask_code_iff (e := e)).1 (by rw [h]; exact selector_mask_code_iff.2 rfl)
lemma selector_weight_none (e : J → R) : selectorWeight (selectorMask none e) = 0 := by simp [selectorWeight, wt, selectorMask]
lemma selector_weight_some (b : Bool) (e : J → R) : selectorWeight (selectorMask (some b) e) = 1 := by
  simp [selectorWeight, wt, selectorMask, bool_indicator_eq_one_iff, filter_eq]
lemma weight_selector_mask [Fintype R] [Fintype J] (t : TriState) {e : J → R} (he : e.Injective) :
    wt (selectorMask t e) = selectorWeight (selectorMask t e) + card J := by
  have : #{r | ∃ j, e j = r} = card J := by
    rw [← card_univ, ← card_image_of_injective univ he]; congr 1; ext; simp
  rw [selectorWeight, wt, wt, ← this, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  simp only [selectorMask, Sum.elim_inr, bool_indicator_eq_one_iff]

def SupportedOnSelector (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma selector_support_indicator_bound [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, DependsOnOneCoord (a · k))
    (hθ : ∀ k, DependsOnOneCoord (θ · k)) : BoundedRepresentation D i ((2 + card R) * w) fun z => indicator2 (SupportedOnSelector (a z) (θ z)) :=
  .of_indicator ((indicator_forall fun q => atom_relation (ha q.1) (hθ q) (hθ q) fun a b _ => a = 0 ∨ q.1.isLeft → b = 0).mono (by simp)
    fun _ => rfl)

def restrictSelectorSlots (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_supported_selector_assignments [Fintype R] [Fintype J] (t : TriState) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → LaurentPoly) :
    ∑ θ, indicator2 (SupportedOnSelector (selectorMask t e) θ) * H (restrictSelectorSlots e θ) = ∑ z, H z := by
  rw [← sum_indicator_injective_extend 0 (fun q : J × Fin w => ((.inr (e q.1), q.2) : (Bool ⊕ R) × Fin w))
    fun q q' h => Prod.ext (he (by simpa using congrArg Prod.fst h)) (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun θ _ => congrArg (· * _) (bool_indicator_congr (forall_congr' ?_))
  rintro ⟨c | r, k⟩ <;> simp [selectorMask, bool_indicator_eq_zero_iff]

def sumOverMaskFiber [Fintype M] (combinedMask : M → K → F) (a : K → F) (B : M → LaurentPoly) : LaurentPoly := ∑ m, indicator2 (a = combinedMask m) * B m

section
variable [Fintype M] {combinedMask : M → K → F} {a : K → F} {B : M → LaurentPoly}
lemma sumOverMaskFiber_at_injective_mask (h : combinedMask.Injective) (m : M) : sumOverMaskFiber combinedMask (combinedMask m) B = B m := by
  simp only [sumOverMaskFiber, h.eq_iff, sum_indicator_eq_mul]
lemma mem_range_of_sumOverMaskFiber_ne_zero (h : sumOverMaskFiber combinedMask a B ≠ 0) : ∃ m, a = combinedMask m :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ k => of_indicator_ne_zero (left_ne_zero_of_mul k.2)
lemma sumOverMaskFiber_bounded_representation [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → LaurentPoly} (ha : ∀ k, DependsOnOneCoord (a · k))
    (h : ∀ m, BoundedRepresentation D i s (B · m)) :
    BoundedRepresentation D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => sumOverMaskFiber combinedMask (a z) (B z) :=
  .sum_fintype2 fun m => (BoundedRepresentation.of_indicator ((indicator_forall fun k => atom_relation (ha k) (ha k) (ha k) fun u _ _ => u = combinedMask m k).mono (by simp)
    fun _ => bool_indicator_congr funext_iff.symm)).mul (h m)
lemma sum_eq_sum_over_masks [Fintype K] (h : combinedMask.Injective) {f : (K → F) → LaurentPoly} (hf : ∀ a, f a ≠ 0 → ∃ m, a = combinedMask m) :
    ∑ a, f a = ∑ m, f (combinedMask m) :=
  (Fintype.sum_of_injective combinedMask h _ _ (fun a ha => by_contra fun k => ha ((hf a k).imp fun _ => Eq.symm))
    fun _ => rfl).symm
end

lemma sum_selector_indicators_eq_elim {n : ℕ} (t : TriState) (f : Fin n → LaurentPoly) (g : Bool → LaurentPoly) :
    ∑ c, indicator2 (none = t) * f c + ∑ b, indicator2 (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma cut_weight_sum_assignments [Fintype A] {T : (A → F) → (Λ → F) → LaurentPoly} (h : ∀ u, CutRankBound sd b (T u)) :
    CutRankBound sd (b + card A) fun x => ∑ u, T u x := CutRankBound.sum_of_card_le_two_pow (by simp) h
lemma cut_weight_one_side (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → LaurentPoly) :
    CutRankBound sd 0 fun x => T fun a => x (r a) := .of_one_side p fun _ _ h => congrArg T (funext fun a => h _ (hr a))
lemma cut_weight_two_inputs_one_side {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → LaurentPoly) : CutRankBound sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) :=
  .of_one_side p fun _ _ h => congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a))
lemma cut_weight_three_inputs_one_side {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (hSideThird2 : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → LaurentPoly) :
    CutRankBound sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) :=
  .of_one_side p fun _ _ h => congr (congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a)))
    (funext fun a => h _ (hSideThird2 a))
lemma cut_weight_substitute_one_side [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → LaurentPoly}
    (h : ∀ u, CutRankBound sd 0 (T u)) : CutRankBound sd (card A) fun x => T (fun a => x (r a)) x :=
  ((cut_weight_sum_assignments fun u => (cut_weight_one_side r p hr fun v => indicator2 (u = v)).mul (h u)).mono (by simp)).congr fun x =>
    (sum_indicator_eq_mul_right _ (T · x)).symm
end

end
end AuxiliaryTheory.SignedSumProduct.FourVertexGadgets
