module
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Gauges

@[expose] public section

namespace SortingNetworks
open Finset SpectralPoints
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
scoped instance (priority := 100000) piF {ι : Type} {α : ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)] : Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b => propDecidable (a = b)) _ _

variable {E W : Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α : Type} {A A' S S' : ℕ}

def Dep (A : ℕ) (φ : (Λ → W) → α) : Prop :=
  ∃ s : Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y

lemma Dep.mono {φ : (Λ → W) → α} (h : Dep A φ) (hA : A ≤ A') : Dep A' φ :=
  h.imp fun _ h => ⟨h.1.trans hA, h.2⟩
lemma Dep.of [Fintype ι] (g : ι → Λ) (ψ : (ι → W) → α) (h : Fintype.card ι ≤ A) :
    Dep A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun x y H => congrArg ψ <| funext fun i =>
    H _ (mem_image_of_mem _ (mem_univ _))⟩
lemma Dep.one (i : Λ) (ψ : W → α) : Dep 1 fun x => ψ (x i) :=
  Dep.of (fun _ : Unit => i) (fun w => ψ (w ())) (by simp)
lemma Dep.two {β γ} {φ : (Λ → W) → α} {ψ : (Λ → W) → β} (h : Dep A φ) (h' : Dep A' ψ)
    (g : α → β → γ) : Dep (A + A') fun x => g (φ x) (ψ x) := by
  obtain ⟨s, h1, h2⟩ := h; obtain ⟨t, k1, k2⟩ := h'
  exact ⟨s ∪ t, (card_union_le ..).trans (by omega), fun x y H => by
    simp only [h2 x y fun i hi => H i (mem_union_left _ hi),
      k2 x y fun i hi => H i (mem_union_right _ hi)]⟩
lemma Dep.const (a : α) : Dep A fun _ : Λ → W => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
lemma Dep.var (i : Λ) : Dep 1 fun x : Λ → W => x i := Dep.one i id

variable {f g : (Λ → W) → E}

variable {z : ℕ} [hz : Fact (2 ≤ z)] {c c' : ℕ}
lemma base_pow_le_pow_of_le (h : c ≤ c') : z ^ c ≤ z ^ c' := Nat.pow_le_pow_right (by have := hz.out; omega) h
lemma add_le_pow_add_succ {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a + b ≤ z ^ (c + c' + 1) := by
  have := base_pow_le_pow_of_le (z := z) (c.le_add_right c'); have := base_pow_le_pow_of_le (z := z) (c'.le_add_left c)
  have := hz.out
  rw [pow_succ]; nlinarith
lemma zmul {a b} (h : a ≤ z ^ c) (h' : b ≤ z ^ c') : a * b ≤ z ^ (c + c') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
lemma exponent_le_pow (a : ℕ) : a ≤ z ^ a := (Nat.lt_pow_self hz.out).le

def IsSmallType (z c : ℕ) (ι : Type) [Fintype ι] : Prop := Fintype.card ι ≤ z ^ c
lemma IsSmallType.cst (ι : Type) [Fintype ι] : IsSmallType z (Fintype.card ι) ι := exponent_le_pow _
lemma IsSmallType.fin : IsSmallType z 1 (Fin z) := by simp [IsSmallType]
lemma IsSmallType.prod [Fintype ι] [Fintype α] (h : IsSmallType z c ι) (h' : IsSmallType z c' α) : IsSmallType z (c + c') (ι × α) := by
  simpa [IsSmallType] using zmul h h'
lemma IsSmallType.sum [Fintype ι] [Fintype α] (h : IsSmallType z c ι) (h' : IsSmallType z c' α) :
    IsSmallType z (c + c' + 1) (ι ⊕ α) := by simpa [IsSmallType] using add_le_pow_add_succ h h'
lemma IsSmallType.mono [Fintype ι] (h : IsSmallType z c ι) (h' : c ≤ c') : IsSmallType z c' ι := le_trans h (base_pow_le_pow_of_le h')

end
end SortingNetworks
