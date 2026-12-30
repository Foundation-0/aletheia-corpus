module

public import AbcConjecture.Foundations.Tiling.RaysInFrame
public import AbcConjecture.Foundations.Models.FiltrationModel

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

def partitionRay (x : LeveledPartitionParty Bit) (y : ℝ) : LeveledPartitionParty Bit := if y ≤ 0 then LeveledPartitionParty.zero else x.scale y

def ChainPartitionOn (I : Finset Bit) (x : LeveledPartitionParty Bit) : Prop := x.Chain ∧ x.IsOn I

def stdDev (I : Finset Bit) (x : LeveledPartitionParty Bit) : ℝ := √(LeveledPartitionParty.entropyInner I x x)

structure Level0 (r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)) : Prop where
  shifts : r.Shifts
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (Omega Bit)), (∀ k, (b k).c.Chain) → (∀ i, (a i).c.Chain) → IsRenaming g →
    r.N (Tag.map (LeveledPartitionParty.move g) ∘ b) (Tag.map (LeveledPartitionParty.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset Bit) (x : Bool → LeveledPartitionParty Bit), (∀ j, (x j).Chain) → LeveledPartitionParty.OneChain I (x false) (x true) →
    InFrame r (fun j => partitionRay (x j)) (fun j => partitionRay (x j)) fun j j' => LeveledPartitionParty.entropyInner I (x j) (x j')
  add : ∀ (I I' : Finset Bit) (x x' : LeveledPartitionParty Bit), ChainPartitionOn I x → ChainPartitionOn I' x' → Disjoint I I' →
    InFrame r (fun j => partitionRay (![x, x', x.add x'] j)) (fun j => partitionRay (![x, x', x.add x'] j))
      !![LeveledPartitionParty.entropyInner I x x, 0, LeveledPartitionParty.entropyInner I x x;
        0, LeveledPartitionParty.entropyInner I' x' x', LeveledPartitionParty.entropyInner I' x' x';
        LeveledPartitionParty.entropyInner I x x, LeveledPartitionParty.entropyInner I' x' x', LeveledPartitionParty.entropyInner I x x + LeveledPartitionParty.entropyInner I' x' x']

structure SymFactor (r₀ : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)) (I : Finset Bit) : Type 1 where
  C : Type
  R : Type
  r : HeightedRankFunction C R
  pc : LeveledPartitionParty Bit → C
  pr : LeveledPartitionParty Bit → R
  su : LeveledPartitionParty Bit → ℝ → C
  sτ : LeveledPartitionParty Bit → ℝ → R
  shifts : r.Shifts
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit))
    (m : Matrix κ ι ℚ), (∀ k, ChainPartitionOn I (b k).c) → (∀ i, ChainPartitionOn I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, ChainPartitionOn I x → 0 < stdDev I x →
    IsStepSource r (pc LeveledPartitionParty.zero) (fun y => pr (partitionRay x y)) (stdDev I x) b (su x b)
  target : ∀ x b, ChainPartitionOn I x → 0 < stdDev I x →
    IsStepTarget r (pr LeveledPartitionParty.zero) (fun y => pc (partitionRay x y)) (stdDev I x) b (sτ x b)
  pureCol : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c : ℝ), 0 ≤ c →
    (∀ i, a i = pc LeveledPartitionParty.zero ∨ ∃ x b, ChainPartitionOn I x ∧ 0 < stdDev I x ∧ a i = su x b) →
    (r.N (fun _ : ρ => ⟨pr LeveledPartitionParty.zero, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc LeveledPartitionParty.zero, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr LeveledPartitionParty.zero, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ
  pureRow : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c : ℝ), 0 ≤ c →
    (∀ k, b k = pr LeveledPartitionParty.zero ∨ ∃ x β, ChainPartitionOn I x ∧ 0 < stdDev I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr LeveledPartitionParty.zero, 0⟩) (fun _ : ρ => ⟨pc LeveledPartitionParty.zero, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc LeveledPartitionParty.zero, 0⟩) v + Fintype.card ρ

structure SymbolProductModel (r₀ : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)) (I I' : Finset Bit) : Type 1 where
  A : SymFactor r₀ I
  B : SymFactor r₀ I'
  r : HeightedRankFunction (A.C × B.C) (A.R × B.R)
  shifts : r.Shifts
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit))
    (a : ι → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit)) (m : Matrix κ ι ℚ), (∀ k, ChainPartitionOn I (b k).c.1 ∧ ChainPartitionOn I' (b k).c.2) →
    (∀ i, ChainPartitionOn I (a i).c.1 ∧ ChainPartitionOn I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  belowC₁ : ∀ x b u', ChainPartitionOn I x → 0 < stdDev I x → r.BelowC (A.su x b, u') (A.pc LeveledPartitionParty.zero, u')
  belowC₂ : ∀ x b u, ChainPartitionOn I' x → 0 < stdDev I' x → r.BelowC (u, B.su x b) (u, B.pc LeveledPartitionParty.zero)
  belowR₁ : ∀ x b τ', ChainPartitionOn I x → 0 < stdDev I x → r.BelowR (A.sτ x b, τ') (A.pr LeveledPartitionParty.zero, τ')
  belowR₂ : ∀ x b τ, ChainPartitionOn I' x → 0 < stdDev I' x → r.BelowR (τ, B.sτ x b) (τ, B.pr LeveledPartitionParty.zero)

abbrev partitionStep {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (ρ : LengthRealization r) (x : LeveledPartitionParty Bit) (c b : ℝ) : ρ.Sub Unit :=
  ρ.cut ⟨LeveledPartitionParty.zero, 0⟩ (partitionRay x) c b

structure Model0 {r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)} (ρ : LengthRealization r) where
  W : Window ρ.M (ρ.U ⟨LeveledPartitionParty.zero, 0⟩ ⊔ ρ.K ⟨LeveledPartitionParty.zero, 0⟩) (ρ.K ⟨LeveledPartitionParty.zero, 0⟩)
  F : LeveledPartitionParty Bit → W.N.F
  step : ∀ x, x.Chain → ∀ b, (F x).step b = W.read Unit (partitionStep ρ x 0 b)

def sysVal (r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : Sys Bit ρ κ) (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨LeveledPartitionParty.zero, 0⟩) (fun i => ⟨partitionRay (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end AbcFoundations.Tiling
