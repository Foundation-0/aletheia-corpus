import Literature.Finite
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}

variable {α β : Type}

def tests (φ : Form (Option α)) (X : Z) (F : α → Z) (x y : Z) : Prop :=
  Holds X φ (bindVar y (fun i => checkApp (F i) x))

theorem express_tests (φ : Form (Option α)) (a x y : β) (f : α → β) :
    Expressible fun _ v => tests φ (v a) (v ∘ f) (v x) (v y) := by
  let r : Option α → Ref β := fun j => Option.elim j (.inl y) (fun i => .inr (f i,x))
  have e (v : β → Z) : read v ∘ r = bindVar (v y) (fun i => checkApp (v (f i)) (v x)) := by
    funext j; cases j <;> rfl
  simpa only [e,tests,Function.comp_apply] using rel_formula φ a r

theorem relation [Fintype α] (m : ModelsZF D) (old : Y ∈ D) (h : Hull H Y)
    (c : C ∈ H) (u : X ∈ H) (b : powers D (prod C X) ∈ H)
    (φ : Form (Option α)) {f : α → Z} (g : InModel H f) :
    ∃ R ∈ H, ∀ x ∈ C, ∀ y ∈ X, pair x y ∈ R ↔ tests φ X f x y := by
  let v : Fin 3 ⊕ α → Z := Sum.elim ![C,X,powers D (prod C X)] f
  have hv : InModel H v := by
    rintro (i|i)
    · fin_cases i; exact c; exact u; exact b
    exact g i
  have p : Expressible (fun _ (t : Option (Fin 3 ⊕ α) → Z) =>
      ∃ x ∈ t (some (.inl 0)), ∃ y ∈ t (some (.inl 1)),
        t none = pair x y ∧ tests φ (t (some (.inl 1))) (fun i => t (some (.inr i))) x y) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · exact Expressible.ordered _ _ _
    exact express_tests (β := Option (Option (Option (Fin 3 ⊕ α)))) φ (some (some (some (.inl 1)))) (some none) none (fun i => some (some (some (.inr i))))
  let R := (prod C X).sep fun z =>
    ∃ x ∈ C, ∃ y ∈ X, z = pair x y ∧ tests φ X f x y
  have prior (a) (l : a ∈ H) := m.trans _ old (h.sub l)
  have rd : R ∈ powers D (prod C X) := mem_powers.mpr
    ⟨finite_sep m (m.product (prior _ c) (prior _ u)) p v (fun i => prior _ (hv i)),sep_subset⟩
  have t (x) (a : x ∈ C) (y) (e : y ∈ X) : pair x y ∈ R ↔ tests φ X f x y := by
    simp only [R,mem_sep,pair_mem_prod,a,e,true_and,pair_inj]
    constructor
    · rintro ⟨_,_,_,_,⟨rfl,rfl⟩,z⟩
      exact z
    exact fun z => ⟨_,a,_,e,⟨rfl,rfl⟩,z⟩
  have q : Expressible (fun _ (t : Option (Fin 3 ⊕ α) → Z) =>
      t none ∈ t (some (.inl 2)) ∧ ∀ x ∈ t (some (.inl 0)), ∀ y ∈ t (some (.inl 1)),
        pair x y ∈ t none ↔ tests φ (t (some (.inl 1))) (fun i => t (some (.inr i))) x y) := by
    apply Expressible.conj
    · firstOrder
    apply Expressible.boundedAll
    apply Expressible.boundedAll
    apply Expressible.iff
    · firstOrder
    exact express_tests (β := Option (Option (Option (Fin 3 ⊕ α)))) φ (some (some (some (.inl 1)))) (some none) none (fun i => some (some (some (.inr i))))
  obtain ⟨G,k,_,j⟩ := finite_reflect h q v hv ⟨_,h.trans _ (h.sub b) rd,rd,t⟩
  exact ⟨G,k,j⟩

end Fusion

end
end UniversalDet.Literature
