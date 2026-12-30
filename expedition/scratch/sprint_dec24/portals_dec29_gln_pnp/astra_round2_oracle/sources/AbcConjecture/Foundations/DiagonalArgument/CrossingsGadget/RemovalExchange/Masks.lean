module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange.Defs
public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.RemovalExchange.IterationNets

@[expose] public section

namespace AbcFoundations.Diagonal.RemovalExchange
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {R J K M A ι Λ : Type} {D i w s : ℕ}

lemma ind_one_iff {p : Prop} : (ind p : F) = 1 ↔ p := by by_cases q : p <;> simp [q]
lemma ind_zero_iff {p : Prop} : (ind p : F) = 0 ↔ ¬ p := by by_cases q : p <;> simp [q]

def mask (t : UseState) (e : J → R) : Bool ⊕ R → F := Sum.elim (fun c => ind (t = some c)) fun r => ind (∃ j, e j = r)

lemma stOf_mask {t t' : UseState} {e : J → R} : StOf (mask t e) t' ↔ t = t' := by
  refine ⟨fun h => ?_, fun h c => h ▸ rfl⟩
  have k : ∀ c, t = some c ↔ t' = some c := fun c => by
    rw [← ind_one_iff (p := t = some c), ← ind_one_iff (p := t' = some c), ← h c]; rfl
  rcases t with _ | c
  · rcases t' with _ | c
    exacts [rfl, (k c).2 rfl]
  · exact ((k c).1 rfl).symm
lemma mask_state {J' : Type} {t t' : UseState} {e : J → R} {e' : J' → R} (h : mask t e = mask t' e') : t = t' :=
  (stOf_mask (e := e)).1 (by rw [h]; exact stOf_mask.2 rfl)
lemma hv_mask_none (e : J → R) : hv (mask none e) = 0 := by simp [hv, wt, mask]
lemma hv_mask_some (b : Bool) (e : J → R) : hv (mask (some b) e) = 1 := by
  simp [hv, wt, mask, ind_one_iff, filter_eq]
lemma wt_mask [Fintype R] [Fintype J] (t : UseState) {e : J → R} (he : e.Injective) :
    wt (mask t e) = hv (mask t e) + card J := by
  have : #{r | ∃ j, e j = r} = card J := by
    rw [← card_univ, ← card_image_of_injective univ he]; congr 1; ext; simp
  rw [hv, wt, wt, ← this, card_filter, card_filter, card_filter, Fintype.sum_sum_type]
  simp only [mask, Sum.elim_inr, ind_one_iff]

def AuxiliaryVanishing (a : Bool ⊕ R → F) (θ : (Bool ⊕ R) × Fin w → F) : Prop := ∀ q, a q.1 = 0 ∨ q.1.isLeft → θ q = 0

lemma isNormBoundedNet_ind_auxiliaryVanishing [Fintype R] {a : (ι → F) → Bool ⊕ R → F} {θ : (ι → F) → (Bool ⊕ R) × Fin w → F} (ha : ∀ k, Lit (a · k))
    (hθ : ∀ k, Lit (θ · k)) : IsNormBoundedNet D i ((2 + card R) * w) fun z => ind (AuxiliaryVanishing (a z) (θ z)) :=
  .test ((isPlainNet_forall fun q => isPlainNet_one_ind (ha q.1) (hθ q) (hθ q) fun a b _ => a = 0 ∨ q.1.isLeft → b = 0).mono (by simp)
    fun _ => rfl)

def restrictedAuxiliaryPart (e : J → R) (θ : (Bool ⊕ R) × Fin w → F) (q : J × Fin w) : F := θ (.inr (e q.1), q.2)

lemma sum_ind_auxiliaryVanishing_mul_eq [Fintype R] [Fintype J] (t : UseState) {e : J → R} (he : e.Injective) (H : (J × Fin w → F) → WeightRing) :
    ∑ θ, ind (AuxiliaryVanishing (mask t e) θ) * H (restrictedAuxiliaryPart e θ) = ∑ z, H z := by
  rw [← sum_place 0 (fun q : J × Fin w => ((.inr (e q.1), q.2) : (Bool ⊕ R) × Fin w))
    fun q q' h => Prod.ext (he (by simpa using congrArg Prod.fst h)) (Prod.ext_iff.1 h).2]
  refine sum_congr rfl fun θ _ => congrArg (· * _) (ind_congr (forall_congr' ?_))
  rintro ⟨c | r, k⟩ <;> simp [mask, ind_zero_iff]

def pick [Fintype M] (msk : M → K → F) (a : K → F) (B : M → WeightRing) : WeightRing := ∑ m, ind (a = msk m) * B m

section
variable [Fintype M] {msk : M → K → F} {a : K → F} {B : M → WeightRing}
lemma pick_at (h : msk.Injective) (m : M) : pick msk (msk m) B = B m := by
  simp only [pick, h.eq_iff, sum_ind]
lemma pick_ne (h : pick msk a B ≠ 0) : ∃ m, a = msk m :=
  (exists_ne_zero_of_sum_ne_zero h).imp fun _ k => ind_ne (left_ne_zero_of_mul k.2)
lemma gadgetNet_pick [Fintype K] {a : (ι → F) → K → F} {B : (ι → F) → M → WeightRing} (ha : ∀ k, Lit (a · k))
    (h : ∀ m, IsNormBoundedNet D i s (B · m)) :
    IsNormBoundedNet D i (card M * (card M + 11 + 10 * (card K + s)) + 11) fun z => pick msk (a z) (B z) :=
  .plus fun m => (IsNormBoundedNet.test ((isPlainNet_forall fun k => isPlainNet_one_ind (ha k) (ha k) (ha k) fun u _ _ => u = msk m k).mono (by simp)
    fun _ => ind_congr funext_iff.symm)).mul (h m)
lemma sum_masks [Fintype K] (h : msk.Injective) {f : (K → F) → WeightRing} (hf : ∀ a, f a ≠ 0 → ∃ m, a = msk m) :
    ∑ a, f a = ∑ m, f (msk m) :=
  (Fintype.sum_of_injective msk h _ _ (fun a ha => by_contra fun k => ha ((hf a k).imp fun _ => Eq.symm))
    fun _ => rfl).symm
end

lemma sum_state {n : ℕ} (t : UseState) (f : Fin n → WeightRing) (g : Bool → WeightRing) :
    ∑ c, ind (none = t) * f c + ∑ b, ind (some b = t) * g b = t.elim (∑ c, f c) g := by
  rcases t with _ | _ | _ <;> simp

section
variable {sd : Λ → Bool} {b : ℝ}
lemma cut_words [Fintype A] {T : (A → F) → (Λ → F) → WeightRing} (h : ∀ u, Cut sd b (T u)) :
    Cut sd (b + card A) fun x => ∑ u, T u x := Cut.terms (by simp) h
lemma cut_read (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (T : (A → F) → WeightRing) :
    Cut sd 0 fun x => T fun a => x (r a) := .loc p fun _ _ h => congrArg T (funext fun a => h _ (hr a))
lemma cut_read₂ {A' : Type} (r : A → Λ) (r' : A' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) (hr' : ∀ a, sd (r' a) = p)
    (T : (A → F) → (A' → F) → WeightRing) : Cut sd 0 fun x => T (fun a => x (r a)) fun a => x (r' a) :=
  .loc p fun _ _ h => congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a))
lemma cut_read₃ {A' A'' : Type} (r : A → Λ) (r' : A' → Λ) (r'' : A'' → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p)
    (hr' : ∀ a, sd (r' a) = p) (hr'' : ∀ a, sd (r'' a) = p) (T : (A → F) → (A' → F) → (A'' → F) → WeightRing) :
    Cut sd 0 fun x => T (fun a => x (r a)) (fun a => x (r' a)) fun a => x (r'' a) :=
  .loc p fun _ _ h => congr (congrArg₂ T (funext fun a => h _ (hr a)) (funext fun a => h _ (hr' a)))
    (funext fun a => h _ (hr'' a))
lemma cut_send [Fintype A] (r : A → Λ) (p : Bool) (hr : ∀ a, sd (r a) = p) {T : (A → F) → (Λ → F) → WeightRing}
    (h : ∀ u, Cut sd 0 (T u)) : Cut sd (card A) fun x => T (fun a => x (r a)) x :=
  ((cut_words fun u => (cut_read r p hr fun v => ind (u = v)).mul (h u)).mono (by simp)).congr fun x =>
    (sum_ind' _ (T · x)).symm
end

end
end AbcFoundations.Diagonal.RemovalExchange
