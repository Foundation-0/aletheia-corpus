import UniversalDet.LimitBase

/-!
# Pulling ZF back along an elementary embedding

The schemes are treated formula by formula. For Separation and Replacement
the ambient inductive formula is renamed at the indicated binders, and
predicate atoms are translated to false as required by Holds.
-/
namespace UniversalDet.Limit.Down
noncomputable section
open ZFSet

variable {α β : Type} {M N : Z} {S : Z → Prop} {j : Z → Z}

theorem holds (p : Form α) (f : α → β) :
    Expressible (fun W (v : β → Z) => Holds W p (v ∘ f)) := by
  induction p generalizing β with
  | eq => exact Expressible.eq _ _
  | mem => exact Expressible.member _ _
  | pred a =>
    exact ⟨.neg (.eq (f a) (f a)),fun _ _ _ _ _ => iff_false_intro fun h => h rfl⟩
  | neg _ ih => exact (ih f).neg
  | conj _ _ ih ih' => exact (ih f).conj (ih' f)
  | ex p ih =>
    change Expressible (fun W (v : β → Z) => ∃ x ∈ W, Holds W p (bindVar x (v ∘ f)))
    apply Expressible.bound
    have h := ih (Option.map f)
    have e (v : Option β → Z) : v ∘ Option.map f = bindVar (v none) ((v ∘ some) ∘ f) := by
      funext i
      cases i <;> rfl
    simpa only [e] using h

def Pairing (W : Z) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, ∃ u ∈ W, ∀ z ∈ W, z ∈ u ↔ z = x ∨ z = y

def Union (W : Z) : Prop :=
  ∀ x ∈ W, ∃ u ∈ W, ∀ z ∈ W, z ∈ u ↔ ∃ y ∈ x, z ∈ y

def Power (W : Z) : Prop :=
  ∀ x ∈ W, ∃ u ∈ W, ∀ z ∈ W, z ∈ u ↔ ∀ y ∈ z, y ∈ x

theorem elementary_sentence {P : Z → Prop}
    (h : Expressible (fun W (_ : Fin 0 → Z) => P W))
    (e : Elementary S M N j) (m : M.IsTransitive) (n : N.IsTransitive) : P M ↔ P N :=
  h.transfer e m n Fin.elim0 (fun i => Fin.elim0 i)

theorem pairing (e : Elementary S M N j) (m : M.IsTransitive) (n : ModelsZF N) :
    ∀ x ∈ M, ∀ y ∈ M, ({x,y} : Z) ∈ M := by
  have hp : Expressible (fun W (_ : Fin 0 → Z) => Pairing W) := by
    unfold Pairing
    firstOrder
  have h : Pairing M := (elementary_sentence hp e m n.trans).mpr
    (fun x hx y hy => ⟨_,n.pair x hx y hy,fun _ _ => mem_pair⟩)
  intro x hx y hy
  obtain ⟨u,hu,p⟩ := h x hx y hy
  have he : u = ({x,y} : Z) := by
    ext z
    rw [mem_pair]
    refine ⟨fun hz => (p _ (m _ hu hz)).mp hz, ?_⟩
    rintro (rfl|rfl)
    · exact (p _ hx).mpr (Or.inl rfl)
    · exact (p _ hy).mpr (Or.inr rfl)
  exact he ▸ hu

theorem unions (e : Elementary S M N j) (m : M.IsTransitive) (n : ModelsZF N) :
    ∀ x ∈ M, ⋃₀ x ∈ M := by
  have hp : Expressible (fun W (_ : Fin 0 → Z) => Union W) := by
    unfold Union
    firstOrder
  have h : Union M := (elementary_sentence hp e m n.trans).mpr
    (fun x hx => ⟨_,n.union x hx,fun _ _ => mem_sUnion⟩)
  intro x hx
  obtain ⟨u,hu,p⟩ := h x hx
  have he : u = ⋃₀ x := by
    ext z
    rw [mem_sUnion]
    exact ⟨fun hz => (p _ (m _ hu hz)).mp hz,
      fun ⟨y,hy,hz⟩ => (p _ (m _ (m _ hx hy) hz)).mpr ⟨y,hy,hz⟩⟩
  exact he ▸ hu

theorem power (e : Elementary S M N j) (m : M.IsTransitive) (n : ModelsZF N) :
    ∀ x ∈ M, x.powerset ∩ M ∈ M := by
  have hp : Expressible (fun W (_ : Fin 0 → Z) => Power W) := by
    unfold Power
    firstOrder
  have h : Power M := (elementary_sentence hp e m n.trans).mpr (by
    intro x hx
    refine ⟨_,n.power x hx,?_⟩
    intro z hz
    rw [mem_inter,mem_powerset,and_iff_left hz]
    exact ⟨fun h _ hy => h hy,fun h _ hy => h _ hy⟩)
  intro x hx
  obtain ⟨u,hu,p⟩ := h x hx
  have he : u = x.powerset ∩ M := by
    ext z
    rw [mem_inter,mem_powerset]
    exact ⟨fun hz => ⟨fun _ hy => (p _ (m _ hu hz)).mp hz _ hy,m _ hu hz⟩,
      fun hz => (p _ hz.2).mpr (fun _ hy => hz.1 hy)⟩
  exact he ▸ hu

def Sep (p : Form (Option α)) (W : Z) (v : α → Z) : Prop :=
  ∀ x ∈ W, ∃ b ∈ W, ∀ y ∈ W, y ∈ b ↔ y ∈ x ∧ Holds W p (bindVar y v)

def Total (p : Form (Option (Option α))) (W : Z) (v : α → Z) (x : Z) : Prop :=
  ∀ u ∈ x, ∃ y ∈ W, ∀ z ∈ W, Holds W p (bindVar z (bindVar u v)) ↔ z = y

def Repl (p : Form (Option (Option α))) (W : Z) (v : α → Z) : Prop :=
  ∀ x ∈ W, Total p W v x →
    ∃ b ∈ W, ∀ y ∈ W, y ∈ b ↔ ∃ u ∈ x, Holds W p (bindVar y (bindVar u v))

theorem code_one (p : Form (Option α)) (f : α → β) (x : β) :
    Expressible (fun W (v : β → Z) => Holds W p (bindVar (v x) (v ∘ f))) := by
  let g : Option α → β := fun i => Option.elim i x f
  have e (v : β → Z) : v ∘ g = bindVar (v x) (v ∘ f) := by
    funext i
    cases i <;> rfl
  simpa only [e] using holds p g

theorem code_two (p : Form (Option (Option α))) (f : α → β) (x y : β) :
    Expressible (fun W (v : β → Z) => Holds W p (bindVar (v y) (bindVar (v x) (v ∘ f)))) := by
  let g : Option α → β := fun i => Option.elim i x f
  have e (v : β → Z) : v ∘ g = bindVar (v x) (v ∘ f) := by
    funext i
    cases i <;> rfl
  simpa only [e] using code_one p g y

theorem code_sep (p : Form (Option α)) : Expressible (Sep p) := by
  unfold Sep
  apply Expressible.univ
  apply Expressible.bound
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.conj
  · firstOrder
  exact code_one p (some ∘ some ∘ some) none

theorem code_repl (p : Form (Option (Option α))) : Expressible (Repl p) := by
  unfold Repl Total
  apply Expressible.univ
  apply Expressible.impl
  · apply Expressible.boundedAll
    apply Expressible.bound
    apply Expressible.univ
    apply Expressible.iff
    · exact code_two p (some ∘ some ∘ some ∘ some) (some (some none)) none
    · firstOrder
  apply Expressible.bound
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.bounded
  exact code_two p (some ∘ some ∘ some ∘ some) none (some none)

theorem sep (e : Elementary S M N j) (m : M.IsTransitive) (n : ModelsZF N) :
    Separates M := by
  intro k p v hv x hx
  have h : Sep p M v := ((code_sep p).transfer e m n.trans v hv).mpr (by
    intro a ha
    exact ⟨_,n.sep k p (j ∘ v) (fun i => e.maps (hv i)) a ha,fun _ _ => mem_sep⟩)
  obtain ⟨b,hb,eq⟩ := h _ hx
  have he : b = x.sep (fun y => Holds M p (bindVar y v)) := by
    ext y
    rw [mem_sep]
    exact ⟨fun hy => (eq _ (m _ hb hy)).mp hy,fun hy => (eq _ (m _ hx hy.1)).mpr hy⟩
  exact he ▸ hb

theorem total_iff {x : Z} {v : α → Z} {p : Form (Option (Option α))} :
    Total p M v x ↔ ∀ u ∈ x, ∃! y, y ∈ M ∧ Holds M p (bindVar y (bindVar u v)) := by
  constructor
  · intro h u hu
    obtain ⟨y,hy,eq⟩ := h _ hu
    exact ⟨y,⟨hy,(eq _ hy).mpr rfl⟩,fun z hz => (eq _ hz.1).mp hz.2⟩
  · intro h u hu
    obtain ⟨y,⟨hy,hp⟩,uniq⟩ := h _ hu
    exact ⟨y,hy,fun z hz => ⟨fun h' => uniq _ ⟨hz,h'⟩,fun h' => h'.symm ▸ hp⟩⟩

theorem repl (e : Elementary S M N j) (m : M.IsTransitive) (n : ModelsZF N) :
    Replaces M := by
  intro k p v hv x hx unique
  have h : Repl p M v := ((code_repl p).transfer e m n.trans v hv).mpr (by
    intro a ha h
    obtain ⟨b,hb,eq⟩ := n.repl k p (j ∘ v) (fun i => e.maps (hv i)) a ha (total_iff.mp h)
    exact ⟨b,hb,fun y hy => (eq y).trans (and_iff_right hy)⟩)
  obtain ⟨b,hb,eq⟩ := h _ hx (total_iff.mpr unique)
  exact ⟨b,hb,fun y => ⟨fun hy => ⟨m _ hb hy,(eq y (m _ hb hy)).mp hy⟩,
    fun hy => (eq y hy.1).mpr hy.2⟩⟩

theorem model (e : Elementary S M N j) (m : M.IsTransitive) (n : ModelsZF N)
    (omega : omegaZ ∈ M) : ModelsZF M := by
  have empty : (∅ : Z) ∈ M := by
    have h := m _ omega (natZ_in_omega 0)
    simpa only [natZ,Nat.cast_zero,Ordinal.toZFSet_zero] using h
  exact ⟨m,empty,pairing e m n,unions e m n,power e m n,omegaZ_eq ▸ omega,
    sep e m n,repl e m n⟩

end
end UniversalDet.Limit.Down
