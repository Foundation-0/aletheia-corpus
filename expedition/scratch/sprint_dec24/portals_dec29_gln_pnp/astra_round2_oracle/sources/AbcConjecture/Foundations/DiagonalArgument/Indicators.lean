module

public import AbcConjecture.Foundations.DiagonalArgument.Weights
public import AbcConjecture.Preliminaries.Tensor.SortingNetworks.CoverTowers
public import AbcConjecture.Preliminaries.Tensor.ParityComputable.RingSystems

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
noncomputable section
variable {K X V W ι α : Type} [CommRing K]

def ind (p : Prop) : K := if p then 1 else 0
lemma ind_eq (p : Prop) [Decidable p] : (ind p : K) = if p then 1 else 0 := by
  unfold ind; congr
@[simp] lemma ind_true : (ind True : K) = 1 := by simp [ind]
@[simp] lemma ind_false : (ind False : K) = 0 := by simp [ind]
lemma ind_mul (p q : Prop) : (ind p * ind q : K) = ind (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
lemma ind_neg {p : Prop} (h : ¬ p) : (ind p : K) = 0 := by simp [h]
lemma ind_pos {p : Prop} (h : p) : (ind p : K) = 1 := by simp [h]
lemma ind_congr {p q : Prop} (h : p ↔ q) : (ind p : K) = ind q := by rw [propext h]
lemma ind_ne {p : Prop} (h : (ind p : K) ≠ 0) : p := by by_contra hp; simp [hp] at h
variable [Fintype X] [Fintype V] [Fintype W]
lemma prod_ind (p : X → Prop) : (∏ i, ind (p i) : K) = ind (∀ i, p i) := by
  simp only [ind_eq, prod_boole]; congr 1; simp
@[simp] lemma sum_ind (a : X) (f : X → K) : ∑ i, ind (a = i) * f i = f a := by simp [ind_eq]
@[simp] lemma sum_ind' (a : X) (f : X → K) : ∑ i, ind (i = a) * f i = f a := by simp [ind_eq]
lemma sum_ind_uniq [Fintype α] {Q : α → Prop} {p : Prop} (h1 : ∀ a, Q a → p)
    (h2 : p → ∃! a, Q a) : ∑ a, (ind (Q a) : K) = ind p := by
  by_cases hp : p
  · obtain ⟨a, ha, hu⟩ := h2 hp
    rw [Fintype.sum_eq_single a fun b hb => by simp [mt (hu b) hb]]; simp [*]
  · simp [hp, fun a => mt (h1 a) hp]
lemma sum_pi_prod {X : V → Type} [∀ v, Fintype (X v)] (F : ∀ v, X v → K) :
    ∑ y : ∀ v, X v, ∏ v, F v (y v) = ∏ v, ∑ y, F v y := (Fintype.prod_sum F).symm
lemma sum_sigma_pi {U : ι → Type} [Fintype ι] [∀ i, Fintype (U i)] (F : ∀ i, (U i → W) → K) :
    ∑ u : (Σ i, U i) → W, ∏ i, F i (fun j => u ⟨i, j⟩) = ∏ i, ∑ u, F i u := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piCurry fun _ _ => W) _ _ fun _ => rfl
lemma sum_sum_pi {U U' : Type} [Fintype U] [Fintype U'] (F : (U ⊕ U' → W) → K) :
    ∑ u, F u = ∑ u, ∑ v, F (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ W).symm _ _ fun _ => rfl).symm
lemma sum_place {Y A : Type} [Fintype Y] [Fintype A] (d : A) (pl : X → Y) (hp : pl.Injective)
    (F : (X → A) → K) :
    ∑ a : Y → A, ind (∀ y, (¬ ∃ x, pl x = y) → a y = d) * F (fun x => a (pl x)) = ∑ a, F a := by
  refine (Fintype.sum_of_injective (fun a => Function.extend pl a fun _ => d) (fun a b h => ?_)
    _ _ (fun a ha => ?_) fun a => ?_).symm
  · ext x; simpa [hp.extend_apply] using congrFun h (pl x)
  · by_contra hne
    refine ha ⟨fun x => a (pl x), funext fun y => ?_⟩
    by_cases hy : ∃ x, pl x = y
    · obtain ⟨x, rfl⟩ := hy; exact hp.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hy).trans (ind_ne (left_ne_zero_of_mul hne) y hy).symm
  · rw [ind_congr (iff_true_intro fun y hy => Function.extend_apply' _ _ _ hy)]
    simp [hp.extend_apply]
lemma sum_cells {S Λ : Type} [Fintype S] [Fintype Λ] (F : (X → S × Λ → W) → K) :
    ∑ a, F a = ∑ a : X × S → Λ → W, F fun x l => a (x, l.1) l.2 :=
  Fintype.sum_equiv ⟨fun a y l => a y.1 (y.2, l), fun a x l => a (x, l.1) l.2, fun _ => rfl,
    fun _ => rfl⟩ _ _ fun _ => rfl
lemma sum_curry {A B : Type} [Fintype A] [Fintype B] (f : (A → B → V) → K) :
    ∑ u : A × B → V, f (fun a b => u (a, b)) = ∑ u, f u := (Equiv.curry A B V).sum_comp f

def IsSignOrZero (w : K) : Prop := ∃ s : SignType, w = s
lemma IsSignOrZero.ind (p : Prop) : IsSignOrZero (ind p : K) := by
  by_cases h : p
  exacts [⟨1, by simp [h]⟩, ⟨0, by simp [h]⟩]
lemma IsSignOrZero.one : IsSignOrZero (1 : K) := ⟨1, by simp⟩
lemma IsSignOrZero.zero : IsSignOrZero (0 : K) := ⟨0, by simp⟩
lemma IsSignOrZero.neg_one : IsSignOrZero (-1 : K) := ⟨-1, by simp⟩
lemma IsSignOrZero.coe (s : SignType) : IsSignOrZero (s : K) := ⟨s, rfl⟩
lemma IsSignOrZero.mul {a b : K} (h : IsSignOrZero a) (h' : IsSignOrZero b) : IsSignOrZero (a * b) :=
  let ⟨s, e⟩ := h; let ⟨t, e'⟩ := h'; ⟨s * t, by simp [e, e']⟩
lemma IsSignOrZero.prod {f : X → K} (h : ∀ i, IsSignOrZero (f i)) : IsSignOrZero (∏ i, f i) :=
  Finset.prod_induction _ _ (fun _ _ => IsSignOrZero.mul) IsSignOrZero.one fun i _ => h i
lemma IsSignOrZero.ite {p : Prop} {_ : Decidable p} {a b : K} (h : IsSignOrZero a) (h' : IsSignOrZero b) : IsSignOrZero (if p then a else b) := by
  split_ifs <;> assumption
macro "sg_tac" : tactic => `(tactic| (intros; repeat' first
  | exact IsSignOrZero.ind _ | exact IsSignOrZero.one | exact IsSignOrZero.zero | exact IsSignOrZero.neg_one | exact IsSignOrZero.coe _ | assumption
  | apply IsSignOrZero.ite | apply IsSignOrZero.mul))
end
end AbcFoundations.Diagonal
