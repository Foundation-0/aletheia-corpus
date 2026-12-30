module

public import Mathlib

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators
set_option warn.classDefReducibility false

namespace AbcFoundations

class Alphabet (N : Type) where
  size : N → ℕ
  two_le : ∀ n, 2 ≤ size n

def Bit : Type := ℕ
instance : DecidableEq Bit := inferInstanceAs (DecidableEq ℕ)
instance : Alphabet Bit := ⟨fun _ => 2, fun _ => le_rfl⟩

def Name : Type := ℕ × ℕ
instance : DecidableEq Name := inferInstanceAs (DecidableEq (ℕ × ℕ))
instance : Alphabet Name := ⟨fun n => n.1 + 2, fun _ => Nat.le_add_left _ _⟩

variable (N : Type) [Alphabet N] [DecidableEq N]

abbrev Omega : Type := (n : N) → Fin (Alphabet.size n)

abbrev Var : Type := Setoid (Omega N)

variable {N}

instance (n : N) : NeZero (Alphabet.size n) := ⟨by have := Alphabet.two_le n; omega⟩

def fine (I : Finset N) : Var N := Setoid.ker fun (ω : Omega N) (n : I) => ω n

def off (I : Finset N) : Var N := Setoid.ker fun (ω : Omega N) (n : {n // n ∉ I}) => ω n

def Var.IsVariableOn (Y : Var N) (I : Finset N) : Prop := fine I ≤ Y

def Renaming (g : Equiv.Perm (Omega N)) (I : Finset N) : Prop :=
  (∀ ω, (off I) (g ω) ω) ∧ ∀ ω ω', (fine I) ω ω' → (fine I) (g ω) (g ω')

def IsRenaming (g : Equiv.Perm (Omega N)) : Prop := ∃ I, Renaming g I

def Var.move (g : Equiv.Perm (Omega N)) (Y : Var N) : Var N := Setoid.comap g.symm Y

def extend (I : Finset N) (a : (n : I) → Fin (Alphabet.size (n : N))) : Omega N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else 0

open Classical in
noncomputable def ent (I : Finset N) (Y : Var N) : ℝ :=
  𝔼 a : (n : I) → Fin (Alphabet.size (n : N)),
    -Real.log (dens (univ.filter fun b : (n : I) → Fin (Alphabet.size (n : N)) =>
      Y (extend I a) (extend I b)) : ℝ)

abbrev LeveledPartitionParty (N : Type) [Alphabet N] : Type := ℝ → Setoid ((n : N) → Fin (Alphabet.size n))

namespace LeveledPartitionParty

def read (x : LeveledPartitionParty N) (I : Finset N) (t : ℝ) : Var N := x t ⊔ fine I

structure IsOn (x : LeveledPartitionParty N) (I : Finset N) : Prop where
  mono : Monotone x
  finite : (Set.range x).Finite
  left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t
  low : ∃ t, x t = ⊥
  high : ∃ t, x t = ⊤
  pos : ∀ t, 0 < t → Var.IsVariableOn (x t) I
  neg : ∀ t, t ≤ 0 → x t = x.read I t ⊓ off I

def Plus (x : LeveledPartitionParty N) : Prop := ∃ I, x.IsOn I
def Chain (x : LeveledPartitionParty N) : Prop := x.Plus ∧ ∀ t ≤ 0, x t = ⊥

noncomputable def F (Y : Var N) : LeveledPartitionParty N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
noncomputable def FT (Y : Var N) (I : Finset N) : LeveledPartitionParty N :=
  fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ off I else ⊤
noncomputable def zero : LeveledPartitionParty N := F ⊤
noncomputable def scale (ξ : ℝ) (x : LeveledPartitionParty N) : LeveledPartitionParty N := fun t => x (t / ξ)
noncomputable def add (x x' : LeveledPartitionParty N) : LeveledPartitionParty N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
def move (g : Equiv.Perm (Omega N)) (x : LeveledPartitionParty N) : LeveledPartitionParty N := fun t => Var.move g (x t)
noncomputable def lift (ϱ : ℝ) (I : Finset N) (x : LeveledPartitionParty N) : LeveledPartitionParty N :=
  fun t => if t ≤ 0 then x.read I (t - ϱ) ⊓ off I else x.read I (t - ϱ)

def OneChain (I : Finset N) (x x' : LeveledPartitionParty N) : Prop :=
  x.IsOn I ∧ x'.IsOn I ∧ ∀ s t, x.read I s ≤ x'.read I t ∨ x'.read I t ≤ x.read I s

noncomputable def level (x : LeveledPartitionParty N) (I : Finset N) (h : ℝ) : ℝ :=
  sSup {t | h ≤ ent I (x.read I t)}

noncomputable def entropyInner (I : Finset N) (x x' : LeveledPartitionParty N) : ℝ :=
  ∫ h in (0 : ℝ)..ent I (fine I), x.level I h * x'.level I h

noncomputable def entropyDist (I : Finset N) (x x' : LeveledPartitionParty N) : ℝ :=
  √(∫ h in (0 : ℝ)..ent I (fine I), (x.level I h - x'.level I h) ^ 2)

end LeveledPartitionParty

structure Sys (N : Type) [Alphabet N] (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → LeveledPartitionParty N
  β : κ → ℝ

namespace Sys
variable {ρ κ ρ' κ' : Type}

def Valid [DecidableEq ρ] (Q : LeveledPartitionParty N → Prop) (s : Sys N ρ κ) : Prop :=
  (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0

def IsSystemOn (s : Sys N ρ κ) (I : Finset N) : Prop := ∀ i, (s.x i).IsOn I

def block (s : Sys N ρ κ) (u : Matrix ρ κ' ℤ) (s' : Sys N ρ' κ') : Sys N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩

def sum (s : Sys N ρ κ) (s' : Sys N ρ' κ') : Sys N (ρ ⊕ ρ') (κ ⊕ κ') := s.block 0 s'

def diag [DecidableEq ρ] (x : ρ → LeveledPartitionParty N) (β : ρ → ℝ) : Sys N ρ ρ := ⟨1, x, β⟩

def mapLeveledPartitionParty (f : LeveledPartitionParty N → LeveledPartitionParty N) (s : Sys N ρ κ) : Sys N ρ κ := ⟨s.v, fun i => f (s.x i), s.β⟩

def withβ (s : Sys N ρ κ) (β : κ → ℝ) : Sys N ρ κ := ⟨s.v, s.x, β⟩

noncomputable def scale (ξ : ℝ) (s : Sys N ρ κ) : Sys N ρ κ :=
  ⟨s.v, fun i => (s.x i).scale ξ, fun i => ξ * s.β i⟩

def mulCol [DecidableEq κ] (s : Sys N ρ κ) (i : κ) (q : ℤ) (c : ℝ) : Sys N ρ κ :=
  ⟨fun j i' => if i' = i then q * s.v j i' else s.v j i', s.x,
    fun i' => if i' = i then s.β i' + c else s.β i'⟩

def pair (x x' : LeveledPartitionParty N) (ϑ : ℝ) : Sys N Unit Bool :=
  ⟨fun _ _ => 1, fun b => if b then x' else x, fun b => if b then ϑ else 0⟩

end Sys

abbrev SysFun (N : Type) [Alphabet N] : Type 1 := ∀ {ρ κ : Type}, Sys N ρ κ → ℝ

structure IsCouplingForMatrix {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (sh : κ → ℝ)
    (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

noncomputable def couplingLogRatioSumCost {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

def IsShare {ρ κ : Type} [Fintype κ] (J : SysFun N) (s : Sys N ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β, J s + ∑ i, sh i * (β i - s.β i) ≤ J (s.withβ β)

structure Laws (Q : LeveledPartitionParty N → Prop) (f : SysFun N) : Prop where
  add : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : Sys N ρ κ) (s' : Sys N ρ' κ'), s.Valid Q → s'.Valid Q →
    f (s.sum s') = f s + f s'
  diag : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → LeveledPartitionParty N) (β : ρ → ℝ), (∀ j, Q (x j)) →
    f (Sys.diag x β) = ∑ j, β j
  mono : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : Sys N ρ κ) (s' : Sys N ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
    (q : Matrix κ κ' ℤ), s.Valid Q → s'.Valid Q → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
    (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
  tri : ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s : Sys N ρ κ) (u : Matrix ρ κ' ℤ) (s' : Sys N ρ' κ'), s.Valid Q → s'.Valid Q →
    (s.block u s').Valid Q → f (s.sum s') ≤ f (s.block u s')
  move : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ)
    (g : Equiv.Perm (Omega N)), s.Valid Q → IsRenaming g → f (s.mapLeveledPartitionParty (LeveledPartitionParty.move g)) = f s
  context : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ) (I I' : Finset N)
    (x' : LeveledPartitionParty N), s.Valid Q → s.IsSystemOn I → Q x' → x'.IsOn I' → Disjoint I I' →
    f (s.mapLeveledPartitionParty fun x => x.add x') = f s
  raise : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ) (c : ℝ),
    s.Valid Q → f (s.withβ fun i => s.β i + c) = f s + Fintype.card ρ * c

structure Towers (Q : LeveledPartitionParty N → Prop) (J : SysFun N) (Δ : ℕ → SysFun N) : Prop where
  laws : ∀ ℓ, ℓ.Prime → Laws Q (Δ ℓ)
  prime : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s : Sys N ρ κ) (i : κ), s.Valid Q → (s.mulCol i ℓ 1).Valid Q → Δ ℓ (s.mulCol i ℓ 1) = Δ ℓ s
  le : ∀ ℓ : ℕ, ℓ.Prime → ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ),
    s.Valid Q → Δ ℓ s ≤ J s
  star : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ), s.Valid Q →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, IsShare J s sh ∧ IsCouplingForMatrix s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ couplingLogRatioSumCost s.v w + ε

noncomputable def normalExcess (d ϑ : ℝ) : ℝ :=
  ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1

structure IsModel (Q : LeveledPartitionParty N → Prop) (J : SysFun N) (Δ : ℕ → SysFun N) : Prop where
  laws : Laws Q J
  towers : Towers Q J Δ
  unit : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s : Sys N ρ κ)
    (i : κ) (q : ℤ), q ≠ 0 → s.Valid Q → (s.mulCol i q 0).Valid Q → J (s.mulCol i q 0) = J s
  scale : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ) (ξ : ℝ), 0 < ξ →
    s.Valid Q → J (s.scale ξ) = ξ * J s
  convex : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ), s.Valid Q →
    ConvexOn ℝ Set.univ fun β => J (s.withβ β)
  pair : ∀ (I : Finset N) (x x' : LeveledPartitionParty N) (ϑ : ℝ), Q x → Q x' → LeveledPartitionParty.OneChain I x x' →
    J (Sys.pair x x' ϑ) = ϑ + normalExcess (LeveledPartitionParty.entropyDist I x x') ϑ

noncomputable def normalCorner (p q r a b : ℝ) : ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p * z.1 ∧ b ≤ q * z.1 + r * z.2}

end AbcFoundations
