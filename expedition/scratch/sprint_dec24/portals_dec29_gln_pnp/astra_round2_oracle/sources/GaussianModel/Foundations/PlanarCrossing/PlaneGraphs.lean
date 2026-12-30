import GaussianModel.Foundations.PlanarCrossing.Defs

open Classical

noncomputable section

namespace GaussianFoundations.Seed

variable {W L E T A : Type}

abbrev Port (W : Type) := W × Bool

def mate (d : Port W) : Port W := (d.1, !d.2)

@[simp] lemma mate_mate (d : Port W) : mate (mate d) = d := by simp [mate]
@[simp] lemma mate_fst (d : Port W) : (mate d).1 = d.1 := rfl
@[simp] lemma mate_snd (d : Port W) : (mate d).2 = !d.2 := rfl
@[simp] lemma mate_mk (e : W) (s : Bool) : mate (e, s) = (e, !s) := rfl
lemma mate_injective : Function.Injective (mate (W := W)) := Function.Involutive.injective mate_mate
lemma mate_ne (d : Port W) : mate d ≠ d := fun h => by simpa using congrArg Prod.snd h

abbrev Net (W : Type) := Multiset (List (Port W))

def allPorts (G : Net W) : Multiset (Port W) := G.bind fun v => (v : Multiset (Port W))

@[simp] lemma allPorts_zero : allPorts (0 : Net W) = 0 := rfl
@[simp] lemma allPorts_cons (v) (G : Net W) : allPorts (v ::ₘ G) = (v : Multiset (Port W)) + allPorts G :=
  Multiset.cons_bind ..
@[simp] lemma allPorts_add (G H : Net W) : allPorts (G + H) = allPorts G + allPorts H := Multiset.add_bind ..
lemma mem_allPorts {d} {G : Net W} : d ∈ allPorts G ↔ ∃ v ∈ G, d ∈ v := by simp [allPorts]

def Paired (G : Net W) : Prop := (allPorts G).map mate = allPorts G

def loose (G : Net W) : Multiset (Port W) := (allPorts G).filter fun d => mate d ∉ allPorts G

structure Linked (G : Net W) : Prop where
  ne : ∀ v ∈ G, v ≠ []
  spread : ∀ c : W → Prop, (∀ v ∈ G, ∀ d ∈ v, ∀ d' ∈ v, c d.1 → c d'.1) →
    ∀ d ∈ allPorts G, ∀ d' ∈ allPorts G, c d.1 → c d'.1

structure IsCycle (G : Net W) (f : W → ZMod 2) : Prop where
  even : ∀ v ∈ G, (v.map fun d => f d.1).sum = 0
  supp : ∀ d, d ∉ allPorts G → f d.1 = 0

def Turns (φ : Port W → ZMod 2) : ZMod 2 → List (Port W) → ZMod 2 → Prop
  | a, [], b => a = b
  | a, d :: v, b => φ d = a ∧ Turns φ (φ (mate d)) v b

def IsBoundary (G : Net W) (f : W → ZMod 2) : Prop :=
  ∃ φ : Port W → ZMod 2, (∀ d ∈ allPorts G, f d.1 = φ d + φ (mate d)) ∧ ∀ v ∈ G, ∃ a, Turns φ a v a

def Handles (γ : ℕ) (G : Net W) : Prop :=
  ∃ Λ : (W → ZMod 2) →ₗ[ZMod 2] Fin γ → ZMod 2, ∀ f, IsCycle G f → Λ f = 0 → IsBoundary G f

def outerVertex (ls : List L) : List (Port (L ⊕ E)) := ls.reverse.map fun l => (.inl l, false)

structure IsDisc (ls : List L) (G : Net (L ⊕ E)) : Prop where
  paired : Paired (outerVertex ls ::ₘ G)
  nodup : (allPorts G).Nodup
  legs : ∀ l, (.inl l, false) ∉ allPorts G
  linked : Linked G
  plane : ∀ f, IsCycle (outerVertex ls ::ₘ G) f → IsBoundary (outerVertex ls ::ₘ G) f

structure Box (L : Type) where
  Edge : Type
  Tile : Type
  [fintype : Fintype Tile]
  ports : Tile → List (Port (L ⊕ Edge))
  legs : ∀ t l, (.inl l, false) ∉ ports t

attribute [instance] Box.fintype

def Box.diagrams (S : Box L) (ls : List L) : Set (Multiset S.Tile) := {R | Paired (outerVertex ls ::ₘ R.map S.ports)}

def Box.Good (S : Box L) (ls : List L) (M : ℕ) : Prop :=
  ∀ R ∈ S.diagrams ls, R.card ≤ M ∧ IsDisc ls (R.map S.ports)

def Box.Tight (S : Box L) (number : L → ℕ) (b : ℕ) : Prop :=
  ∀ ls, ∀ R ∈ S.diagrams ls, (ls.map number).count 0 = 1 → (ls.map number).Perm (List.range b)

def Box.total [CommSemiring A] (S : Box L) (ls : List L) (wt : S.Tile → A) : A :=
  ∑ᶠ R ∈ S.diagrams ls, (R.map wt).prod

def addIndex (d : Port (ℕ ⊕ E)) (y : ℕ) : Port ((ℕ × ℕ) ⊕ (E × ℕ)) := (d.1.map (·, y) (·, y), d.2)

def Box.expand (S : Box ℕ) (m : ℕ) : Box (ℕ × ℕ) where
  Edge := S.Edge × ℕ
  Tile := Σ s : S.Tile, List.Vector (Fin m) (S.ports s).length
  ports t := List.zipWith addIndex (S.ports t.1) (t.2.1.map Fin.val)
  legs t l h := by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 h
    rw [List.getElem_zipWith] at e
    have := List.getElem_mem (List.lt_length_left_of_zipWith hi)
    generalize (S.ports t.1)[i]'(List.lt_length_left_of_zipWith hi) = d at this e
    obtain ⟨k | k, s⟩ := d <;> simp [addIndex] at e
    exact S.legs _ _ (e.2 ▸ this)

def legWords (b : ℕ) (x : ℕ → Bool) : List (ℕ × ℕ) := (List.range b).map fun k => (k, (x k).toNat)

def Box.contraction [CommSemiring A] (S : Box ℕ) (m : ℕ) (F : S.Tile → List ℕ → A) (b : ℕ) (x : ℕ → Bool) : A :=
  (S.expand m).total (legWords b x) fun t => F t.1 (t.2.1.map Fin.val)

abbrev Counter := ℕ → ℤ

def weight (c : Counter) : ℝ := if 0 ≤ c then (-1) ^ c 1 * 2 ^ (-c 0) else 0

abbrev Series := AddMonoidAlgebra ℕ Counter

def mono (c : Counter) : Series := AddMonoidAlgebra.single c 1

structure CountedTileSet extends Box (ℕ × ℕ) where
  count : Tile → Counter
  start : Counter

structure CountedTileSet.Fits (P : CountedTileSet) (b r n : ℕ) : Prop where
  good : ∀ x, P.Good (legWords b x) (2 ^ r)
  tight : P.Tight Prod.fst b
  deg : ∀ t, (P.ports t).length ≤ 3
  card : Fintype.card P.Tile ≤ 2 ^ n
  count_le : ∀ t j, |P.count t j| ≤ 2 ^ r
  start_le : ∀ j, |P.start j| ≤ 2 ^ r
  count_zero : ∀ t j, r ≤ j → P.count t j = 0
  start_zero : ∀ j, r ≤ j → P.start j = 0

def CountedTileSet.diagramCounter (P : CountedTileSet) (R : Multiset P.Tile) : Counter := P.start + (R.map P.count).sum

def neighbour {h : ℕ} (i : Fin (2 ^ h)) (r : ℕ) : Fin (2 ^ h) := ⟨(i + 2 ^ r) % 2 ^ h, Nat.mod_lt _ (by positivity)⟩

def input (h : ℕ) (x : ℕ → ℕ) (i : ℕ) : ℕ := (i + 2 ^ h * x i) % 2 ^ h ^ 3

def numLegs (h w : ℕ) : ℕ := h ^ 3 + 2 * h * w

abbrev Setting (h w : ℕ) := Fin (2 ^ h) → Fin h → Fin w → Bool

def nodeBits {h w : ℕ} (x : ℕ → ℕ) (y : Setting h w) (i : Fin (2 ^ h)) (k : ℕ) : Bool :=
  if k < h ^ 3 then (input h x i).testBit k else
    let r := (k - h ^ 3) / (2 * w)
    let p := (k - h ^ 3) % (2 * w)
    if hr : r < h then
      if hp : p < w then y i ⟨r, hr⟩ ⟨p, hp⟩
      else if hq : 2 * w - 1 - p < w then y (neighbour i r) ⟨r, hr⟩ ⟨2 * w - 1 - p, hq⟩ else false
    else false

def CountedTileSet.fillings (P : CountedTileSet) (h w : ℕ) (x : ℕ → ℕ) : Set (Setting h w × (Fin (2 ^ h) → Multiset P.Tile)) :=
  {p | ∀ i, p.2 i ∈ P.diagrams (legWords (numLegs h w) (nodeBits x p.1 i))}

def CountedTileSet.value (P : CountedTileSet) (h w : ℕ) (x : ℕ → ℕ) : ℝ := ∑ᶠ p ∈ P.fillings h w x, weight (∑ i, P.diagramCounter (p.2 i))

def CountedTileSet.Size (P : CountedTileSet) (h w V : ℕ) : Prop :=
  ∀ x, ∀ p ∈ P.fillings h w x, 0 ≤ ∑ i, P.diagramCounter (p.2 i) → ∑ i, (p.2 i).card ≤ 2 ^ h * V

def Agree (ε a b : ℝ) : Prop := ∃ z : ℤ, |a - b - z| ≤ ε

end GaussianFoundations.Seed
