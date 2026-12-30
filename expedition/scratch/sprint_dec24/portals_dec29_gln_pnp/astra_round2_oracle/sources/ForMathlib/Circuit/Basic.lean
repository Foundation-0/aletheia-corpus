import ForMathlib.Circuit.Code
import ForMathlib.Growth.Scale

open Finset Classical
open Fintype (card)

namespace Circuit

abbrev Bits (n : ℕ) := Fin n → Bool

variable {α β γ J : Type} [HasCode α] [HasCode β] [HasCode γ] {ℓ n : ℕ}

inductive Computes (G : Finset (α → Bits n)) : (α → Bool) → Prop
  | const (b : Bool) : Computes G fun _ => b
  | input (p : BitIndex α) : Computes G fun x => code x p
  | gate {w : α → Bits n} (mem : w ∈ G) (reads : ∀ i, Computes G fun x => w x i)
      (F : Bits n → Bool) : Computes G fun x => F (w x)

theorem Computes.mono {G H : Finset (α → Bits n)} {u : α → Bool} (hu : Computes G u)
    (sub : G ⊆ H) : Computes H u := by
  induction hu with
  | const b => exact .const b
  | input p => exact .input p
  | gate mem _ F ih => exact .gate (sub mem) ih F

theorem Computes.comp {G : Finset (α → Bits n)} {H : Finset (β → Bits n)} {u : β → Bool} {g : α → β}
    (hu : Computes H u) (hg : ∀ p, Computes G fun x => code (g x) p) :
    Computes (G ∪ H.image (· ∘ g)) fun x => u (g x) := by
  induction hu with
  | const b => exact .const b
  | input p => exact (hg p).mono subset_union_left
  | gate mem _ F ih => exact .gate (mem_union_right _ (mem_image_of_mem (· ∘ g) mem)) ih F

variable [Fintype J] {σ : GrowthScale} {s : ℕ}

variable (ℓ σ s) in
@[fun_prop] def HasCircuitOfLevel (g : α → β) : Prop :=
  ∃ G : Finset (α → Bits (ℓ + 8)), #G ≤ σ s ∧ ∀ p, Computes G fun x => code (g x) p

theorem exists_padding (h : size α ≤ card J) :
    ∃ e : α → J → Bool, e.Injective ∧ ∀ ℓ σ s, HasCircuitOfLevel ℓ σ s e := by
  obtain ⟨place⟩ : Nonempty (BitIndex α ↪ J) := Function.Embedding.nonempty_of_card_le (by simpa)
  let pad (x : α) := Function.extend place (code x) fun _ => false
  have copies {n} (j) : Computes (n := n) ∅ fun x => pad x j := by
    simp only [pad, Function.extend_def]
    split_ifs with filled
    · exact .input filled.choose
    · exact .const false
  exact ⟨pad, (Function.extend_injective place.injective _).comp code_injective,
    fun ℓ σ s => ⟨∅, by simp, fun p => copies p.1⟩⟩

namespace HasCircuitOfLevel

theorem mono {g : α → β} (h : HasCircuitOfLevel ℓ σ s g) ⦃t⦄ (le : s ≤ t) :
    HasCircuitOfLevel ℓ σ t g := by
  obtain ⟨G, few, computes⟩ := h
  exact ⟨G, few.trans (σ.mono le), computes⟩

theorem congr {f g : α → β} (h : HasCircuitOfLevel ℓ σ s g)
    (e : ∀ x, f x = g x) : HasCircuitOfLevel ℓ σ s f := by rwa [funext e]

@[fun_prop] theorem id : HasCircuitOfLevel ℓ σ s fun x : α => x := ⟨∅, by simp, .input⟩

@[fun_prop] theorem const (b : β) : HasCircuitOfLevel ℓ σ s fun _ : α => b :=
  ⟨∅, by simp, fun _ => .const _⟩

@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) : HasCircuitOfLevel ℓ σ (s + 1) fun x => f (g x) := by
  obtain ⟨F, F_le, hF⟩ := hf
  obtain ⟨G, G_le, hG⟩ := hg
  exact ⟨G ∪ F.image (· ∘ g), by grw [card_union_le, card_image_le, σ.add_le G_le F_le],
    fun p => (hF p).comp hG⟩

@[fun_prop] theorem prodMk {f : γ → α} {g : γ → β} (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) : HasCircuitOfLevel ℓ σ (s + 1) fun x => (f x, g x) := by
  obtain ⟨F, F_le, hF⟩ := hf
  obtain ⟨G, G_le, hG⟩ := hg
  refine ⟨F ∪ G, by grw [card_union_le, σ.add_le F_le G_le], ?_⟩
  rintro (p | p)
  · exact (hF p).mono subset_union_left
  · exact (hG p).mono subset_union_right

theorem copy {f : γ → α} {g : γ → β} (h : HasCircuitOfLevel ℓ σ s f) (r : BitIndex β → BitIndex α)
    (hr : ∀ x p, code (f x) (r p) = code (g x) p := by exact fun _ _ => rfl) :
    HasCircuitOfLevel ℓ σ s g := by
  obtain ⟨G, few, computes⟩ := h
  exact ⟨G, few, fun p => by simpa only [hr] using computes (r p)⟩

@[fun_prop] theorem fst {f : γ → α × β} (h : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ s fun x => (f x).1 := h.copy .inl

@[fun_prop] theorem snd {f : γ → α × β} (h : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ s fun x => (f x).2 := h.copy .inr

@[fun_prop] theorem apply (j : J) : HasCircuitOfLevel ℓ σ s fun x : J → α => x j := id.copy (j, ·)

@[fun_prop] theorem pi {f : γ → J → α} (h : ∀ j, HasCircuitOfLevel ℓ σ s fun x => f x j)
    (few : card J ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) fun x j => f x j := by
  choose G G_le hG using h
  refine ⟨univ.biUnion G, ?_, fun (j, p) => (hG j p).mono (subset_biUnion_of_mem G (mem_univ j))⟩
  exact (card_biUnion_le_card_mul _ _ _ fun j _ => G_le j).trans (σ.mul_le few le_rfl)

theorem of_bits {g : α → β} (h : ∀ p, HasCircuitOfLevel ℓ σ s fun x => code (g x) p)
    (short : size β ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) g :=
  (pi h (by simpa)).copy (·, ())

omit [Fintype J] in
theorem foldr {f : γ → J → α → α} (h : ∀ j, HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 j z.2)
    (a : α) (l : List J) (short : l.length ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 1) fun x => l.foldr (f x) a := by
  have steps (l : List J) : ∃ G : Finset (γ → Bits (ℓ + 8)), #G ≤ l.length * σ s ∧
      ∀ p, Computes G fun x => code (l.foldr (f x) a) p := by
    induction l with
    | nil => exact ⟨∅, by simp, fun p => .const (code a p)⟩
    | cons j l ih =>
      obtain ⟨G, G_le, old⟩ := ih
      obtain ⟨F, F_le, step⟩ := h j
      let before (x) := (x, l.foldr (f x) a)
      have reads : ∀ p, Computes G fun x => code (before x) p := Sum.forall.2 ⟨.input, old⟩
      refine ⟨G ∪ F.image (· ∘ before), ?_, fun p => (step p).comp reads⟩
      grw [card_union_le, card_image_le, G_le, F_le, List.length_cons, add_one_mul]
  obtain ⟨G, few, computes⟩ := steps l
  exact ⟨G, few.trans (σ.mul_le short le_rfl), computes⟩

theorem table (g : α → β) (few : size α ≤ ℓ + 8) : HasCircuitOfLevel ℓ σ (s + 1) g := by
  obtain ⟨pad, injective, padding⟩ := exists_padding (α := α) (J := Fin (ℓ + 8)) (by simpa)
  obtain ⟨F, rfl⟩ := injective.surjective_comp_right g
  have lookup : HasCircuitOfLevel ℓ σ s F := by
    refine ⟨{fun w => w}, σ.one_le s, fun p => ?_⟩
    exact .gate (mem_singleton_self _) (fun i => .input (α := Bits _) (i, ())) fun w => code (F w) p
  exact lookup.comp (padding ℓ σ s)

end HasCircuitOfLevel

end Circuit
