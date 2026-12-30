import GaussianModel.Foundations.PlanarCrossing.PlaneGraphs

open Classical Filter

noncomputable section

namespace GaussianFoundations.Seed

inductive Circuit {Ω : Type} (n : ℕ) (inputs : Set (Ω → Bool)) : List (Ω → Bool) → Prop
  | nil : Circuit n inputs []
  | input {f : Ω → Bool} {l : List (Ω → Bool)} : f ∈ inputs → Circuit n inputs l → Circuit n inputs (f :: l)
  | gate {f : Ω → Bool} {l : List (Ω → Bool)} (args : List (Ω → Bool)) : args ⊆ l → args.length ≤ n →
      (∀ ω ω', (∀ g ∈ args, g ω = g ω') → f ω = f ω') → Circuit n inputs l → Circuit n inputs (f :: l)

def Fast (h n K : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ L, h ≤ L → 2 ≤ L → (∀ v : Fin 3 → Fin (2 ^ L), f (v 0) (v 1) (v 2) < 2 ^ L ^ K) ∧
    ∀ j, ∃ l, Circuit n {g | ∃ i k, g = fun v : Fin 3 → Fin (2 ^ L) => (v i : ℕ).testBit k} l ∧ l.length ≤ L ^ K ∧
      (fun v : Fin 3 → Fin (2 ^ L) => (f (v 0) (v 1) (v 2)).testBit j) ∈ l

structure Guess where
  len : ℕ
  sign : ℕ → ℕ
  share : ℕ → ℕ

def Guess.wt (M : Guess) (a : ℕ) : ℝ := (-1) ^ M.sign a * 2⁻¹ ^ M.share a

structure Guess.Fits (M : Guess) (h n K : ℕ) : Prop where
  len_le : M.len ≤ h ^ K
  share_le : ∀ a, M.share a ≤ h ^ K
  sign : Fast h n K fun a _ _ => M.sign a
  share : Fast h n K fun a _ _ => M.share a

structure Machine extends Guess where
  ok : ℕ → ℕ → ℕ → Bool

def Machine.value (M : Machine) (h w : ℕ) (x : ℕ → ℕ) : ℝ :=
  ∑ a : Fin (2 ^ h) → Fin (2 ^ M.len),
    if ∀ i : Fin (2 ^ h), M.ok (input h x i) (a i) (∑ r ∈ Finset.range h, (a (neighbour i r) : ℕ) % 2 ^ w * 2 ^ (w * r))
    then ∏ i, M.wt (a i) else 0

structure Machine.Fits (M : Machine) (h n K : ℕ) : Prop where
  guess : M.toGuess.Fits h n K
  ok : Fast h n K fun u a z => (M.ok u a z).toNat

structure Post extends Guess where
  ok : ℕ → ℕ → Bool
  send : ℕ → ℕ → ℕ → ℕ
  recv : ℕ → ℕ → ℕ → ℕ

def Post.value (M : Post) (h V : ℕ) (x : ℕ → ℕ) : ℝ :=
  ∑ a : Fin (2 ^ h) → Fin (2 ^ M.len),
    if (∀ i : Fin (2 ^ h), M.ok (input h x i) (a i)) ∧
      ∑ i : Fin (2 ^ h), ∑ j ∈ Finset.range V, ({M.send (input h x i) (a i) j} : Multiset ℕ) =
      ∑ i : Fin (2 ^ h), ∑ j ∈ Finset.range V, {M.recv (input h x i) (a i) j}
    then ∏ i, M.wt (a i) else 0

structure Post.Fits (M : Post) (h n K : ℕ) : Prop where
  guess : M.toGuess.Fits h n K
  ok : Fast h n K fun u a _ => (M.ok u a).toNat
  send : Fast h n K M.send
  recv : Fast h n K M.recv
  send_lt : ∀ u a j, M.send u a j < 2 ^ h ^ 6
  recv_lt : ∀ u a j, M.recv u a j < 2 ^ h ^ 6

structure Report where
  deg : ℕ → ℕ
  word : ℕ → ℕ → ℕ
  side : ℕ → ℕ → Bool
  plus : ℕ → ℕ → ℕ
  minus : ℕ → ℕ → ℕ

def Report.ports (R : Report) (a : ℕ) : List (Port ℕ) := (List.range (R.deg a)).map fun j => (R.word a j, R.side a j)

def Report.count (R : Report) (h a : ℕ) : Counter := fun j => if j < h then R.plus a j - R.minus a j else 0

structure Report.Fits (R : Report) (h n K V : ℕ) (dom : ℕ → Prop) : Prop where
  deg : Fast h n K fun a _ _ => R.deg a
  word : Fast h n K fun a j _ => R.word a j
  side : Fast h n K fun a j _ => (R.side a j).toNat
  plus : Fast h n K fun a j _ => R.plus a j
  minus : Fast h n K fun a j _ => R.minus a j
  deg_le : ∀ a, dom a → R.deg a ≤ V
  word_lt : ∀ a, dom a → ∀ j < R.deg a, R.word a j < 2 ^ h ^ 4
  count_lt : ∀ a, dom a → ∀ j < h, R.plus a j < 2 ^ h ^ 2 ∧ R.minus a j < 2 ^ h ^ 2

structure System where
  valid : ℕ → Bool
  key : ℕ → ℕ
  item : Report
  node : Report

structure System.Fits (S : System) (h n K V : ℕ) : Prop where
  valid : Fast h n K fun a _ _ => (S.valid a).toNat
  key : Fast h n K fun a _ _ => S.key a
  item : S.item.Fits h n K V fun a => S.valid a
  node : S.node.Fits h n K V fun u => u < 2 ^ h ^ 3
  valid_lt : ∀ a, S.valid a → a < 2 ^ h ^ K ∧ S.key a < 2 ^ h ^ 4

def System.systemCounterSum (S : System) (h : ℕ) (x : ℕ → ℕ) (R : Finset ℕ) : Counter :=
  ∑ i ∈ Finset.range (2 ^ h), S.node.count h (input h x i) + ∑ a ∈ R, S.item.count h a

def System.runs (S : System) (h : ℕ) (x : ℕ → ℕ) : Set (Finset ℕ) :=
  {R | (∀ a ∈ R, S.valid a) ∧ 0 ≤ S.systemCounterSum h x R ∧
    Paired (((Multiset.range (2 ^ h)).map fun i => S.node.ports (input h x i)) + R.val.map S.item.ports)}

def System.value (S : System) (h : ℕ) (x : ℕ → ℕ) : ℝ := ∑ᶠ R ∈ S.runs h x, weight (S.systemCounterSum h x R)

def System.Small (S : System) (h V : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ R ∈ S.runs h x, Set.InjOn S.key R ∧ ∑ a ∈ R, (S.item.deg a + 1) ≤ 2 ^ h * V

def MachineClaim : Prop :=
  ∀ K : ℕ, ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n w w' : ℕ) (M : Machine) (half : Bool), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h →
    w < w' → w' ≤ h ^ K → M.Fits h n K →
    ∃ P : CountedTileSet, P.Fits (numLegs h w') (K' * t) (K' * n) ∧ ∀ x, P.value h w' x = M.value h w x + half.toNat / 2

def SortClaim : Prop :=
  ∀ K : ℕ, ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n B : ℕ) (M : Post), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h → B ≤ K →
    M.Fits h n K → ∃ M' : Machine, M'.Fits h n K' ∧ ∀ x, M'.value h (h ^ (B + 10)) x = M.value h (h ^ B) x

def PackClaim : Prop :=
  ∀ K : ℕ, ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n B : ℕ) (S : System), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h → B ≤ K →
    S.Fits h n K (h ^ B) → ∃ M : Post, M.Fits h n K' ∧
      ∀ x, S.Small h (h ^ B) x → Agree (1 / 10) (M.value h (h ^ (B + 1)) x) (S.value h x)

def globalPorts {E : Type} (h w i : ℕ) (v : List (Port ((ℕ × ℕ) ⊕ E))) :
    List (Port ((ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ ℕ × E))) :=
  v.map fun d => match d.1 with
    | .inr e => (.inr (.inr (i, e)), d.2)
    | .inl (k, y) =>
      if k < h ^ 3 then (.inl (i, k, y), true) else
        let r := (k - h ^ 3) / (2 * w)
        let p := (k - h ^ 3) % (2 * w)
        if p < w then (.inr (.inl (i, k, y)), true)
        else (.inr (.inl ((i + 2 ^ r) % 2 ^ h, h ^ 3 + 2 * w * r + (2 * w - 1 - p), y)), false)

def CountedTileSet.Placed (P : CountedTileSet) (h w : ℕ) : Type :=
  Fin (2 ^ h) × {t : P.Tile // ∀ k y s, (.inl (k, y), s) ∈ P.ports t → k < numLegs h w ∧ y < 2}

instance (P : CountedTileSet) (h w : ℕ) : Fintype (P.Placed h w) := inferInstanceAs (Fintype (_ × _))

def CountedTileSet.Placed.ports {P : CountedTileSet} {h w : ℕ} (t : P.Placed h w) := globalPorts h w t.1 (P.ports t.2.1)

def inputLegs (h : ℕ) (x : ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (2 ^ h)).flatMap fun i => (List.range (h ^ 3)).map fun k => (i, k, ((input h x i).testBit k).toNat)

def CountedTileSet.surfaces (P : CountedTileSet) (h w : ℕ) (x : ℕ → ℕ) : Set (Multiset (P.Placed h w)) :=
  {R | Paired (outerVertex (inputLegs h x) ::ₘ R.map CountedTileSet.Placed.ports)}

def CountedTileSet.frameTotalCount (P : CountedTileSet) {h w : ℕ} (R : Multiset (P.Placed h w)) : Counter :=
  2 ^ h • P.start + (R.map fun t => P.count t.2.1).sum

def SurfaceClaim : Prop :=
  ∀ (P : CountedTileSet) (h w M : ℕ) (x : ℕ → ℕ), 1 ≤ h → (∀ y, P.Good (legWords (numLegs h w) y) M) →
    P.Tight Prod.fst (numLegs h w) → P.value h w x = ∑ᶠ R ∈ P.surfaces h w x, weight (P.frameTotalCount R) ∧
    ∀ R ∈ P.surfaces h w x, (allPorts (R.map CountedTileSet.Placed.ports)).Nodup ∧
      Handles (2 ^ h * h) (R.map CountedTileSet.Placed.ports) ∧ (∀ R' ≤ R, Paired (R'.map CountedTileSet.Placed.ports) → R' = 0) ∧
      ∀ V, P.Size h w V → 0 ≤ P.frameTotalCount R → R.card ≤ 2 ^ h * V

def UniversalClaim : Prop :=
  ∃ C : ℕ, ∀ B : ℕ, ∃ K : ℕ, ∀ᶠ t : ℕ in atTop, ∀ h w : ℕ, h = 16 ^ t → w ≤ h ^ B →
    ∃ S : System, S.Fits h (2 ^ t) K (h ^ (B + C)) ∧ ∀ P : CountedTileSet, P.Fits (numLegs h w) h h → P.Size h w (h ^ B) →
      ∃ x, S.Small h (h ^ (B + C)) x ∧ S.value h x = P.value h w x

def NarrowClaim : Prop :=
  ∀ C : ℕ, ∃ B K : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n w : ℕ) (P : CountedTileSet), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h → w ≤ h ^ (B + C) →
    P.Fits (numLegs h w) h n → P.Size h w (h ^ (B + C)) →
    ∃ S : System, S.Fits h n K (h ^ B) ∧ ∀ x, S.Small h (h ^ B) x ∧ S.value h x = P.value h w x

end GaussianFoundations.Seed
