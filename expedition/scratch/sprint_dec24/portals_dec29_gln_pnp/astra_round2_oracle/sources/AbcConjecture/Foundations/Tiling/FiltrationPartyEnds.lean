module

public import AbcConjecture.Foundations.Tiling.WeightedTensor
public import AbcConjecture.Foundations.Tiling.UniformTypes
public import AbcConjecture.Foundations.Tiling.Levels

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

open Classical in
def breakPoints (x : LeveledPartitionParty Bit) : Finset ℝ :=
  if h : ∃ E, BreaksIn x E then h.choose.filter fun e => ∀ E, BreaksIn x E → e ∈ E else ∅

open Classical in
def partyEndAtLevels (I : Finset Bit) (j : ℕ) (x : LeveledPartitionParty Bit) (E : Finset ℝ) : End (Words I j) where
  L := Option E
  X := Option.rec (Words I j) fun _ => Labels I j
  finX := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ e : E, z (some e) = ω.lab (x e) then 1 else 0
  d o := o.elim 0 fun e => !₂[e * wd j, 0]
  wt _ _ := 0
  w0 := -latWt x I j

def partyEnd (I : Finset Bit) (j : ℕ) (x : LeveledPartitionParty Bit) : End (Words I j) := partyEndAtLevels I j x (breakPoints x)

abbrev hy : Ultrafilter ℕ := hyperfilter ℕ

def IsPartyRankLimit (F : Flat) (r : HeightedRankFunction (LeveledPartitionParty Bit) (LeveledPartitionParty Bit)) : Prop :=
  ∀ (I : Finset Bit) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit))
    (m : Matrix κ ι ℚ), (∀ k, ChainPartitionOn I (b k).c) → (∀ i, ChainPartitionOn I (a i).c) →
    Tendsto (fun j => (pencil 1 (fun k => (partyEnd I j (b k).c).up (-(b k).h))
      (fun i => (partyEnd I j (a i).c).up (a i).h) m).ex F 1) hy (𝓝 (r.N b a m))

open Classical in
def registerEnd {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) : End (∀ i, Fin (n i)) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  finX := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim 0 fun i => !₂[ξ i * wd j, 0]
  wt _ _ := 0
  w0 := -(wd j / 2 * ∑ i, ξ i * Real.log (n i))

open Classical in
def cokernelSymbolEnd {A : Type} [Fintype A] (c : End A) (n : ℕ) (δ h : ℝ) : End A where
  L := Bool ⊕ Fin n × c.L
  X := Sum.rec (fun b => Bool.rec (Fin (n + 1)) (Fin (n + 1) → A) b) fun p => c.X p.2
  finX := Sum.rec (fun b => Bool.rec inferInstance inferInstance b) fun _ => inferInstance
  T ω z :=
    let i : Fin (n + 1) := z (.inl false)
    let top : Fin (n + 1) → A := z (.inl true)
    if top i = ω then ∏ p : Fin n, c.T (top (i.succAbove p)) fun l => z (.inr (p, l)) else 0
  d := Sum.elim (fun b => if b then !₂[0, h] else 0) fun p => c.d p.2 - !₂[0, δ]
  wt := Sum.rec (fun _ _ => 0) fun p => c.wt p.2
  w0 := n * c.w0

def weightedStepTarget (F : Flat) (I : Finset Bit) (x : LeveledPartitionParty Bit) (b ε : ℝ) (Ξ j : ℕ) : End (Words I j) :=
  let τ := cokernelSymbolEnd ((partyEnd I j x).scale (Ξ * (1 + ε))) ⌊Real.exp (Ξ ^ 2 * stdDev I x ^ 2 / 2 - Ξ * b) / Ξ⌋₊ 1 ε
  τ.up (-τ.gain F)

structure RayVals (F : Flat) (I : Finset Bit) (x : LeveledPartitionParty Bit) : Prop where
  one : ∀ y ≥ (0 : ℝ), Tendsto (fun j => (pair 1 (End.plain _) (partyEnd I j (partitionRay x y))).ex F 1) hy
    (𝓝 (Real.exp (y ^ 2 * stdDev I x ^ 2 / 2)))
  two : ∀ y ≥ (0 : ℝ), ∀ β, Tendsto (fun j => (pencil 1 (fun _ : Unit => End.plain _)
      (fun o : Bool => if o then (partyEnd I j (partitionRay x y)).up β else End.plain _) fun _ _ => 1).ex F 1) hy
    (𝓝 (twoVal (y * stdDev I x) β 0))

def iter {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) : Ultrafilter (D × S) :=
  𝒟.bind fun m => 𝒱.map (Prod.mk m)

theorem eventually_iter {D S : Type} {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {p : D × S → Prop} :
    (∀ᶠ z in (iter 𝒟 𝒱 : Filter (D × S)), p z) ↔ ∀ᶠ m in (𝒟 : Filter D), ∀ᶠ σ in (𝒱 : Filter S), p (m, σ) :=
  Iff.rfl

end AbcFoundations.Tiling
