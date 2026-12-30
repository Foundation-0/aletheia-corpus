module

public import AbcConjecture.Foundations.DiagonalArgument.Windows.PieceSystems
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Placement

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

structure CellLayout where
  (T' l T H π b Rm Rt qa k₀ : ℕ)
  ε : Bits T' × Bits (l + 1) ≃+ Bits T
  (Wc Ls Sl : Type)
  [i1 : Fintype Wc] [i2 : Fintype Ls] [i3 : Fintype Sl]
  ψ : (Bits T × Fin (H + 1) × Fin π → Fin b → F) → Bits T × Fin (H + 1) × Fin π →
    Bits T × (Fin (H + 1) × Fin π ⊕ Fin Rm)
  cn : Fin (H + 1) × Fin π ⊕ Fin Rt × Bool ⊕ Fin qa ↪ Bits T
attribute [instance] CellLayout.i1 CellLayout.i2 CellLayout.i3

namespace CellLayout
variable (𝓛 : CellLayout)
abbrev StrandWordIndex := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev SlotSourceLabel := Bits 𝓛.T × (𝓛.StrandWordIndex ⊕ Fin 𝓛.Rt × Bool ⊕ Fin 𝓛.qa)
abbrev WindowIndex₃ := Bits 𝓛.T × Fin (𝓛.H + 1) × 𝓛.Wc
abbrev LayoutTagIndex := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev Bus := Fin 𝓛.Rm ⊕ Fin 𝓛.Rt ⊕ Fin 𝓛.qa
abbrev CellPairCheckItem := 𝓛.Wc × 𝓛.Sl ⊕ Fin 𝓛.π ⊕ Fin 𝓛.Rm ⊕ Fin 𝓛.Rt × Bool ⊕ Fin 𝓛.qa
abbrev CellControlIndex := 𝓛.Wc × 𝓛.Ls ⊕ 𝓛.CellPairCheckItem × (Bool ⊕ 𝓛.LayoutTagIndex)
abbrev Cv := 𝓛.CellControlIndex ⊕ 𝓛.Bus × Bits (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × Bits 𝓛.l
abbrev CellFaceIndex := Fin 𝓛.H × Fin 𝓛.π × Bits 𝓛.l
abbrev StrandState := Bits 𝓛.T → 𝓛.StrandWordIndex × Bits 𝓛.l → F
abbrev CellVariable := Bits 𝓛.T → Fin 𝓛.π × Bits 𝓛.l → F
abbrev IndexBitsAndBus := Bits 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.Bus × Bits (𝓛.l + 1) → F
abbrev CopyInputBit := Bits (𝓛.l + 1) × (𝓛.StrandWordIndex ⊕ Fin 𝓛.qa)
abbrev WindowVariable := 𝓛.Ls ⊕ 𝓛.Sl × Bits (𝓛.l + 1)

def cutAt (c : Fin (𝓛.H + 1)) : 𝓛.StrandState ≃ 𝓛.CellVariable × (Bits 𝓛.T → 𝓛.CellFaceIndex → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def code (n : 𝓛.SlotSourceLabel) : 𝓛.LayoutTagIndex → F := Sum.elim n.1 (𝓛.cn n.2)
def gatheredWords (x : Bits 𝓛.T → 𝓛.CopyInputBit → F) (o : Bits 𝓛.T × (𝓛.StrandWordIndex ⊕ Fin 𝓛.qa)) : BitWord (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def half (s : F) (x : Bits 𝓛.T → 𝓛.CopyInputBit → F) : 𝓛.StrandState := fun g p => 𝓛.gatheredWords x (g, .inl p.1) (Fin.cons s p.2)
def IsValidPlacement : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | nv (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, nv (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → nv (k o) = p.1
def PsiNet (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (Bits 𝓛.T → 𝓛.StrandWordIndex × Fin 𝓛.b ⊕ (𝓛.StrandWordIndex ⊕ 𝓛.StrandWordIndex ⊕ Fin 𝓛.Rm) × Kv → F) → WeightRing,
    @HasCoverNet Val.nil _ _ (c * card 𝓛.StrandWordIndex * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : Bits 𝓛.T × 𝓛.StrandWordIndex | nv (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : Bits 𝓛.T × 𝓛.StrandWordIndex, nv (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = ind (∀ g p v, x g (.inr (.inr p, v)) = moved (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def cellItemContent (x : 𝓛.Cv → F) (sl : (𝓛.Wc × 𝓛.Sl) × Bits (𝓛.l + 1) → F) (i : 𝓛.CellPairCheckItem) (j : Bits (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def cell (Φ : (Bits 𝓛.T → 𝓛.Wc × 𝓛.WindowVariable → F) → WeightRing) (x : Bits 𝓛.T → 𝓛.Cv → F) : WeightRing :=
  ∑ sl : Bits 𝓛.T → (𝓛.Wc × 𝓛.Sl) × Bits (𝓛.l + 1) → F,
    ind (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (PrX (fun g (p : 𝓛.CellPairCheckItem × ((Bool ⊕ 𝓛.LayoutTagIndex) ⊕ Bits (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.cellItemContent (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end CellLayout

def allW {T : ℕ} {J Wn : Type} [Fintype J] (E : (Wn → F) → WeightRing) (x : Bits T → J × Wn → F) : WeightRing :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure SlotAssignment (𝓛 : CellLayout) where
  ls : 𝓛.WindowIndex₃ → 𝓛.Ls → F
  src : 𝓛.WindowIndex₃ → 𝓛.Sl → Option 𝓛.SlotSourceLabel

namespace SlotAssignment
variable {𝓛 : CellLayout} (p : SlotAssignment 𝓛)
def cellOf (n : 𝓛.SlotSourceLabel) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.WindowIndex₃ × 𝓛.Sl, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def key (o : Bits 𝓛.T × 𝓛.StrandWordIndex) : Fin 𝓛.b → F := vn 𝓛.b ((p.cellOf (o.1, .inl o.2)).elim 0 Fin.val)
def IsBalancedSlotAssignment : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.cellOf (g, .inl q) ≠ none) ∧ (∀ g a, p.cellOf (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.cellOf (g, .inr (.inl (r, false))) = none ↔ p.cellOf (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : Bits 𝓛.T × 𝓛.StrandWordIndex | p.cellOf (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.WindowVariable → F) → WeightRing) (w : Bits 𝓛.T × (𝓛.StrandWordIndex ⊕ Fin 𝓛.qa) → BitWord (𝓛.l + 1)) : WeightRing :=
  ∑ y : Bits 𝓛.T × Fin 𝓛.Rt → BitWord (𝓛.l + 1),
    ind (∀ t, p.cellOf (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.ls j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def item (c : Fin (𝓛.H + 1)) (g : Bits 𝓛.T) : 𝓛.CellPairCheckItem → Option 𝓛.SlotSourceLabel :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.key o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.key o = (g, .inr r) ∧ p.cellOf (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.cellOf (g, .inr u) = some c then some (g, .inr u) else none))
def cellControl (c : Fin (𝓛.H + 1)) (g : Bits 𝓛.T) : 𝓛.CellControlIndex → F :=
  Sum.elim (fun k => p.ls (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => ind (p.item c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.item c g k.1).elim 0 𝓛.code)
def endMover (s : F) (γ : 𝓛.IndexBitsAndBus) (x sg : 𝓛.StrandState) : WeightRing :=
  ind (∀ g j, (∀ q, sg g (q, j) = moved (fun _ => 1) (𝓛.ψ p.key) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = moved (fun _ => 1) (𝓛.ψ p.key) (fun o => x o.1 (o.2, j)) (g, .inr r))
def busRemainderWeight (γ : 𝓛.IndexBitsAndBus) (w : Bits 𝓛.T × Fin 𝓛.qa → BitWord (𝓛.l + 1)) : WeightRing :=
  ind (∀ g j, (∀ r, p.cellOf (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def cv (c : Fin (𝓛.H + 1)) (z : 𝓛.IndexBitsAndBus × 𝓛.CellVariable × 𝓛.CellVariable) (g : Bits 𝓛.T) : 𝓛.Cv → F :=
  Sum.elim (p.cellControl c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def raw (g : Bits 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.Wc) × (𝓛.Ls ⊕ 𝓛.Sl × Option 𝓛.LayoutTagIndex) ⊕
    (𝓛.StrandWordIndex ⊕ Fin 𝓛.Rt × Bool ⊕ Fin 𝓛.qa) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.ls (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.code n))
    fun k => (p.cellOf (g, k.1)).elim 0 fun c => k.2.elim 1 (vn 𝓛.b c)
end SlotAssignment

structure Prog (𝓛 : CellLayout) (x : ℕ) where
  good : (Bits 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  plan : (Bits 𝓛.T → Fin 𝓛.k₀ → F) → SlotAssignment 𝓛
  ok : ∀ κ, good κ → (plan κ).IsBalancedSlotAssignment
  fn : Fn (x * 2 ^ 𝓛.T) fun (κ : Bits 𝓛.T × Fin 𝓛.k₀ → F) (y : Bits 𝓛.T × Option _) =>
    ind (good fun g k => κ (g, k)) * y.2.elim 1 ((plan fun g k => κ (g, k)).raw y.1)

def Prog.form {𝓛 : CellLayout} {x : ℕ} (P : Prog 𝓛 x) (w : Bits 𝓛.T × Fin 𝓛.qa → BitWord (𝓛.l + 1))
    (Ce : Fin (𝓛.H + 1) → (Bits 𝓛.T → 𝓛.Cv → F) → (Bits 𝓛.T → 𝓛.CellFaceIndex → F) → (Bits 𝓛.T → 𝓛.CellFaceIndex → F) → WeightRing)
    (xl xr : 𝓛.StrandState) : WeightRing :=
  line 𝓛.cutAt (fun (γ : 𝓛.IndexBitsAndBus) x s => ind (P.good fun g k => γ g (.inl k)) *
      ((P.plan fun g k => γ g (.inl k)).busRemainderWeight γ w * (P.plan fun g k => γ g (.inl k)).endMover 0 γ x s))
    (fun γ x s => (P.plan fun g k => γ g (.inl k)).endMover 1 γ x s)
    (fun c z => Ce c ((P.plan fun g k => z.1 g (.inl k)).cv c z)) xl xr

end
end AbcFoundations.Diagonal
