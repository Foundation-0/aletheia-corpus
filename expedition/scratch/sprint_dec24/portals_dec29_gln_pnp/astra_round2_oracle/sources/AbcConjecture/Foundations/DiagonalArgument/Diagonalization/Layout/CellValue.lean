module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Layout.CellLabels

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def CellLayout.word (𝓛 : CellLayout) (w : Bits 𝓛.T × (𝓛.StrandWordIndex ⊕ Fin 𝓛.qa) → BitWord (𝓛.l + 1))
    (y : Bits 𝓛.T × Fin 𝓛.Rt → BitWord (𝓛.l + 1)) (n : 𝓛.SlotSourceLabel) : BitWord (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

lemma cond_bit (s : F) {α : Type} (f : F → α) : cond (decide (s = 1)) (f 1) (f 0) = f s := by
  rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) s with rfl | rfl <;> simp

namespace SlotAssignment
variable {𝓛 : CellLayout} (p : SlotAssignment 𝓛) (w : Bits 𝓛.T × (𝓛.StrandWordIndex ⊕ Fin 𝓛.qa) → BitWord (𝓛.l + 1))
  (y : Bits 𝓛.T × Fin 𝓛.Rt → BitWord (𝓛.l + 1))

def placedBit (j : Bits (𝓛.l + 1)) : Bits 𝓛.T × (𝓛.StrandWordIndex ⊕ Fin 𝓛.Rm) → F :=
  moved (fun _ => 1) (𝓛.ψ p.key) fun o => w (o.1, .inl o.2) j
def put (s : F) : 𝓛.StrandState := fun g k => p.placedBit w (Fin.cons s k.2) (g, .inl k.1)
def auxiliaryFunction₃ (g : Bits 𝓛.T) (k : 𝓛.Bus × Bits (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.placedBit w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def win (j : 𝓛.WindowIndex₃) : 𝓛.WindowVariable → F := Sum.elim (p.ls j) fun s => (p.src j s.1).elim 0 (𝓛.word w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.IndexBitsAndBus}

lemma placedBit_apply (hψ : p.Placed) (j : Bits (𝓛.l + 1)) (o : Bits 𝓛.T × 𝓛.StrandWordIndex) :
    p.placedBit w j (𝓛.ψ p.key o) = w (o.1, .inl o.2) j := moved_apply hψ.inj _ o

lemma cellItemContent_eq_word (hψ : p.Placed) (hγ : ∀ g k, γ g (.inr k) = p.auxiliaryFunction₃ w y g k)
    (sl : (𝓛.Wc × 𝓛.Sl) × Bits (𝓛.l + 1) → F) {g : Bits 𝓛.T} {i : 𝓛.CellPairCheckItem} {n : 𝓛.SlotSourceLabel}
    (hi : p.item c g i = some n) (li : ¬ i.isLeft) :
    𝓛.cellItemContent (p.cv c (γ, (𝓛.cutAt c (p.put w 0)).1, (𝓛.cutAt c (p.put w 1)).1) g) sl i = 𝓛.word w y n := by
  funext j
  obtain s | q | r | u := i
  · simp at li
  · obtain ⟨o, ho, rfl⟩ := (item_place_eq_some_iff hψ).1 hi
    have h := cond_bit (j 0) fun s => p.placedBit w (Fin.cons s (Fin.tail j)) (g, .inl (c, q))
    rw [Fin.cons_self_tail] at h
    refine Eq.trans ?_ (h.trans (ho ▸ placedBit_apply hψ j o))
    simp only [CellLayout.cellItemContent, cv, Sum.elim_inr, Sum.elim_inl]
    cases decide (j 0 = 1) <;> rfl
  · obtain ⟨o, ho, -, rfl⟩ := (item_inr_inr_inl_eq_some_iff hψ).1 hi
    refine (hγ g (.inl r, j)).trans ?_
    simp only [auxiliaryFunction₃, Sum.elim_inl, ← ho]
    exact placedBit_apply hψ j o
  · obtain ⟨-, rfl⟩ := item_bus_eq_some_iff.1 hi
    obtain r | a := u
    · exact hγ g (.inr (.inl r.1), j)
    · exact hγ g (.inr (.inr a), j)

lemma prX_cell (hp : p.IsBalancedSlotAssignment) (hψ : p.Placed) (hγ : ∀ g k, γ g (.inr k) = p.auxiliaryFunction₃ w y g k)
    (sl : Bits 𝓛.T → (𝓛.Wc × 𝓛.Sl) × Bits (𝓛.l + 1) → F) {x : Bits 𝓛.T → 𝓛.Cv → F}
    (hx : x = p.cv c (γ, (𝓛.cutAt c (p.put w 0)).1, (𝓛.cutAt c (p.put w 1)).1)) :
    PrX (fun g (k : 𝓛.CellPairCheckItem × ((Bool ⊕ 𝓛.LayoutTagIndex) ⊕ Bits (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.cellItemContent (x g) (sl g) k.1)) =
    ind (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.word w y n) := by
  subst hx
  rw [PrX, @pairCheckIndicator_eq Val.nil]
  refine ind_congr ((pairCheck_iff_named_items (fun i : Bits 𝓛.T × 𝓛.CellPairCheckItem => p.item c i.1 i.2) (fun i => i.2.isLeft) 𝓛.code
    𝓛.code_injective (𝓛.word w y) (fun i => ?_) (fun i n hi => ?_) (fun i n hi => ?_)
    (fun i k n => item_eq_of_same_role hp hψ i k) (fun i n => exists_item_of_other_role hp hψ i)
    fun i n hi li => cellItemContent_eq_word hψ hγ (sl i.1) hi li).trans ⟨fun h g s n hs => h (g, .inl s) n hs rfl, ?_⟩)
  · by_cases h : p.item c i.1 i.2 = none <;> simp [cv, cellControl, h]
  · simp [cv, cellControl, hi]
  · funext k; simp [cv, cellControl, hi]
  · rintro h ⟨g, s | u⟩ n hi li
    · exact h g s n hi
    · simp at li

lemma cell_eq (hp : p.IsBalancedSlotAssignment) (hψ : p.Placed) (hγ : ∀ g k, γ g (.inr k) = p.auxiliaryFunction₃ w y g k)
    (Φ : (Bits 𝓛.T → 𝓛.Wc × 𝓛.WindowVariable → F) → WeightRing) :
    𝓛.cell Φ (p.cv c (γ, (𝓛.cutAt c (p.put w 0)).1, (𝓛.cutAt c (p.put w 1)).1)) =
      Φ fun g k => p.win w y (g, c, k.1) k.2 := by
  let sl₀ : Bits 𝓛.T → (𝓛.Wc × 𝓛.Sl) × Bits (𝓛.l + 1) → F :=
    fun g k => (p.src (g, c, k.1.1) k.1.2).elim 0 (𝓛.word w y) k.2
  have hsl : ∀ sl : Bits 𝓛.T → (𝓛.Wc × 𝓛.Sl) × Bits (𝓛.l + 1) → F,
      ((∀ g s j, p.cellControl c g (.inr (.inl s, .inl true)) = 0 → sl g (s, j) = 0) ∧
        ∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.word w y n) ↔ sl = sl₀ := fun sl => by
    constructor
    · rintro ⟨h0, h1⟩
      funext g ⟨s, j⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n <;> simp only [sl₀, hs]
      · exact h0 g s j (by simp [cellControl, item_inl_eq_src, hs])
      · exact congrFun (h1 g s n hs) j
    · rintro rfl
      refine ⟨fun g s j h => ?_, fun g s n hs => by simp only [sl₀, hs]; rfl⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n
      · simp only [sl₀, hs]; rfl
      · simp [cellControl, item_inl_eq_src, hs] at h
  unfold CellLayout.cell
  refine (sum_congr rfl fun sl _ => ?_).trans (sum_ind' sl₀ fun sl => Φ fun g k =>
    k.2.elim (p.ls (g, c, k.1)) fun s => sl g ((k.1, s.1), s.2))
  rw [prX_cell hp hψ hγ sl rfl, ← mul_assoc, ind_mul, ← ind_congr (hsl sl)]
  rfl
end SlotAssignment

end
end AbcFoundations.Diagonal
