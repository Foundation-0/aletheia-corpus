import GaussianModel.Foundations.PlanarCrossing.PlaneGraphs

open Finset

namespace GaussianFoundations.Seed.Division

def fld (w y i : ℕ) : ℕ := y / 2 ^ (w * i) % 2 ^ w

section Stage

variable (g N : ℕ) (Y : Finset ℕ) (own : ℕ → ℕ → ℕ) (nb : ℕ → ℕ → ℕ → ℕ) (t : ℕ)

def mass (A : ℕ) : ℕ :=
  ∑ y ∈ Y, if own y t % N = A then 1 + g * ∑ j ∈ range 3, (if nb y j t % N = A then 0 else 1) else 0

def pull (A B : ℕ) : ℕ :=
  ∑ y ∈ Y, if own y t % N = A then ∑ j ∈ range 3, (if nb y j t = B ∧ nb y j (t + 1) % N = B % N then 1 else 0) else 0

def Choice (x B : ℕ) : Prop :=
  B = own x t ∨ mass g N Y own nb t (own x t % N) ≤ 12 * g * pull N Y own nb t (own x t % N) B

def Step (x : ℕ) : Prop :=
  own x t / N = mass g N Y own nb t (own x t % N) ∧
    ∃ B, Choice g N Y own nb t x B ∧ own x (t + 1) % N = B % N ∧ ∀ B', Choice g N Y own nb t x B' → B' ≤ B

end Stage

structure Par where
  k : ℕ
  a : ℕ

namespace Par

variable {L E : Type} (p : Par) (ports : ℕ → List (Port (L ⊕ E)))

def s : ℕ := 17 * (p.k + 2)

def Q : ℕ := 2 ^ (69 * (p.k + 2))

def d : ℕ := p.a + 69 * (p.k + 2) + 1

def hb : ℕ := p.d * (p.s + 1)

def vert (y : ℕ) : ℕ := fld p.hb y 4

def nb (y j t : ℕ) : ℕ := fld p.d (fld p.hb y j) t

def own (y t : ℕ) : ℕ := p.nb y 3 t

def labelledPorts (y : ℕ) : List (Port (L ⊕ E × ℕ × ℕ)) :=
  (ports (p.vert y)).mapIdx fun j d =>
    (d.1.map id (·, if d.2 then (fld p.hb y 3, fld p.hb y j) else (fld p.hb y j, fld p.hb y 3)), d.2)

structure Passes (X : Finset ℕ) : Prop where
  nonempty : X.Nonempty
  lt : ∀ y ∈ X, y < 2 ^ (p.hb * 5)
  idle : ∀ y ∈ X, ∀ j < 3, (∀ e b, (ports (p.vert y))[j]? ≠ some (.inr e, b)) → fld p.hb y j = fld p.hb y 3
  first : ∀ y ∈ X, p.own y 0 % 2 ^ p.a = p.vert y
  step : ∀ y ∈ X, ∀ t < p.s, Step (2 ^ p.k) (2 ^ p.a) X p.own p.nb t y
  inside : ∀ y ∈ X, ∀ t ≤ p.s, ∃ y' ∈ X, p.vert y' = p.own y t % 2 ^ p.a
  last : ∀ y ∈ X, p.own y p.s < 2 ^ p.a
  one : ∀ y ∈ X, ∀ y' ∈ X, p.own y' p.s = p.own y p.s

end Par

structure OnSurface {L E : Type} (ports : ℕ → List (Port (L ⊕ E))) (G : Finset ℕ) (ls : List L) (γ : ℕ) : Prop where
  deg : ∀ v ∈ G, (ports v).length ≤ 3
  legs : ∀ v ∈ G, ∀ l, (.inl l, false) ∉ ports v
  nodup : (allPorts (G.val.map ports)).Nodup
  paired : Paired (outerVertex ls ::ₘ G.val.map ports)
  handles : Handles γ (G.val.map ports)

def PiecesClaim : Prop :=
  ∀ (L E : Type) (p : Par) (ports : ℕ → List (Port (L ⊕ E))) (G : Finset ℕ) (ls : List L) (γ : ℕ),
    OnSurface ports G ls γ → (∀ v ∈ G, v < 2 ^ p.a) → ∃ H₀ : Finset (Finset ℕ),
      (∀ H : Multiset (Finset ℕ), ((∀ X ∈ H, p.Passes ports X) ∧ (H.bind Finset.val).map p.vert = G.val ∧
        Paired (outerVertex ls ::ₘ (H.bind Finset.val).map (p.labelledPorts ports))) ↔ H = H₀.val) ∧
      (∀ X ∈ H₀, X.card ≤ p.Q ∧ ((∀ v ∈ G, ports v ≠ []) → Linked (X.val.map (p.labelledPorts ports)))) ∧
      2 ^ p.k * ∑ X ∈ H₀, (loose (X.val.map (p.labelledPorts ports))).card ≤ 2 * G.card + γ * p.Q + 2 ^ p.k * ls.length

end GaussianFoundations.Seed.Division
