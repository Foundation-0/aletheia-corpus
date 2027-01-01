import Continuum.LotterySeen
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Validation
variable {u' t' P' R' L' : Z}
local notation "O₀" => lot L
local notation "R₁" => prior L
variable {d : Bool} {J₀ : Z} {v : Env (Fin n)}
local notation "F₁" => prod (insert s (∅ : Z)) G

theorem conjoin {S : Fin n → Env ι → Prop} (h : ∀ i, Pred M π (S i)) :
    Pred M π (fun v => ∀ i, S i v) := by
  have f (s : Finset (Fin n)) : Pred M π (fun v => ∀ i ∈ s, S i v) := by
    induction s using Finset.induction_on with
    | empty =>
      let φ : Form ι := .ex (.eq none none)
      apply (Pred.pure (M := M) (T := π) (.neg (.conj φ (.neg φ)))).change
      intro v _
      change (¬ (Holds M φ v ∧ ¬ Holds M φ v)) ↔ _
      simp
    | @insert i s _ ih =>
      exact ((h i).conj ih).change (fun _ _ => by simp)
  exact (f Finset.univ).change (fun _ _ => by simp)

theorem simultaneous (g : Generic N P R G) {S : Fin n → Z → Prop}
    (h : ∀ i, ∃ x ∈ G, S i x)
    (r : ∀ i x y, relates R x y → S i y → S i x) :
    ∃ x ∈ G, ∀ i, S i x := by
  have f (s : Finset (Fin n)) : ∃ x ∈ G, ∀ i ∈ s, S i x := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x,k⟩ := g.nonempty
      exact ⟨_,k,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x,k,v⟩ := ih
      obtain ⟨y,l,w⟩ := h i
      obtain ⟨z,a,b,c⟩ := g.directed _ k _ l
      refine ⟨_,a,?_⟩
      intro j t
      rcases Finset.mem_insert.mp t with rfl|u
      · exact r _ _ _ c w
      exact r _ _ _ b (v _ u)
  obtain ⟨x,k,w⟩ := f Finset.univ
  exact ⟨_,k,fun i => w i (Finset.mem_univ _)⟩

structure Marker (M N R G t : Z) (D : Z → Z → Prop) : Prop where
  code : ∀ {ι : Type} (x y : ι), Pred M IsOrdinal (fun v => D (v x) (v y))
  lower : ∀ x y a, relates R x y → D y a → D x a
  value : ∀ a ∈ N, a = t ↔ ∃ x ∈ G, D x a

def Names (M N : Z) (φ : Form (Option (Fin n))) (F : Fin n → Z → Z → Prop) (x y : Z) :=
  ∃ v, InModel N v ∧ Holds M φ (bindVar y v) ∧ ∀ j, F j x (v j)

theorem names_pred {F : Fin n → Z → Z → Prop} (φ : Form (Option (Fin n)))
    (h : ∀ j, Marker M N R G (v j) (F j)) (a : Class M IsOrdinal N) (c : N ⊆ M)
    (x y : ι) : Pred M IsOrdinal (fun w => Names M N φ F (w x) (w y)) := by
  let f : Option (Fin n) → ι ⊕ Fin n := fun i => i.elim (.inl y) .inr
  have b : Pred M IsOrdinal (fun w : Env (ι ⊕ Fin n) =>
      ∀ j, F j (w (.inl x)) (w (.inr j))) :=
    conjoin (S := fun j (w : Env (ι ⊕ Fin n)) => F j (w (.inl x)) (w (.inr j)))
      (fun j => (h j).code _ _)
  apply ((((Pred.pure φ).relabel f).conj b).params a c).change
  intro w _
  apply exists_congr
  intro u
  have e : Sum.elim w u ∘ f = bindVar (w y) u := by funext i; cases i <;> rfl
  rw [e]
  rfl

end
end CanonicalContinuum.Parameters
