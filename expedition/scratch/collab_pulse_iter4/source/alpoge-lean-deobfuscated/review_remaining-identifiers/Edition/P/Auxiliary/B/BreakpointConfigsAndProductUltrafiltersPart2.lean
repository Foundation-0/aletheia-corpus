/- Reading edition
Builds breakpoint configurations from the minimal breakpoint set of a path, product,
selection and boosted configurations, a hyperfilter limit relation, and the product of two
ultrafilters with its eventual characterization.
-/

module

public import P.Auxiliary.W.WeightedPlanarTensorDefinitionsPart2
public import P.Auxiliary.B.BalancedWordClassCountingPart2
public import P.Auxiliary.A.AdaptedPathRealizationsPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

open Classical in
def minimalBreakpoints (x : PartitionPath BinaryIndex) : Finset ℝ :=
  if h : ∃ E, IsBreakpointSet x E then h.choose.filter fun e => ∀ E, IsBreakpointSet x E → e ∈ E else ∅

open Classical in
def breakpointConfig (I : Finset BinaryIndex) (j : ℕ) (x : PartitionPath BinaryIndex) (E : Finset ℝ) : Compatibility (CMFieldProperties2 I j) where
  L := Option E
  X := Option.rec (CMFieldProperties2 I j) fun _ => ClassWord I j
  coordinateInstance := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ e : E, z (some e) = ω.component2 (x e) then 1 else 0
  d o := o.elim 0 fun e => !₂[e * dyadicScale j, 0]
  wt _ _ := 0
  w0 := -scaledPathLogCount x I j

def canonicalConfig (I : Finset BinaryIndex) (j : ℕ) (x : PartitionPath BinaryIndex) : Compatibility (CMFieldProperties2 I j) := breakpointConfig I j x (minimalBreakpoints x)

abbrev hyperUltrafilter : Ultrafilter ℕ := hyperfilter ℕ

def IsLimitRelation (F : Flat) (r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)) : Prop :=
  ∀ (I : Finset BinaryIndex) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex))
    (a : ι → Tag (PartitionPath BinaryIndex)) (m : Matrix κ ι ℚ), (∀ k, IsAdmissible I (b k).c) → (∀ i, IsAdmissible I (a i).c) →
    Tendsto (fun j => (matrixPair 1 (fun k => (canonicalConfig I j (b k).c).up (-(b k).h))
      (fun i => (canonicalConfig I j (a i).c).up (a i).h) m).ex F 1) hyperUltrafilter (𝓝 (r.N b a m))

open Classical in
def productConfig {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) : Compatibility (∀ i, Fin (n i)) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  coordinateInstance := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim 0 fun i => !₂[ξ i * dyadicScale j, 0]
  wt _ _ := 0
  w0 := -(dyadicScale j / 2 * ∑ i, ξ i * Real.log (n i))

open Classical in
def selectionConfig {A : Type} [Fintype A] (c : Compatibility A) (n : ℕ) (δ h : ℝ) : Compatibility A where
  L := Bool ⊕ Fin n × c.L
  X := Sum.rec (fun b => Bool.rec (Fin (n + 1)) (Fin (n + 1) → A) b) fun p => c.X p.2
  coordinateInstance := Sum.rec (fun b => Bool.rec inferInstance inferInstance b) fun _ => inferInstance
  T ω z :=
    let i : Fin (n + 1) := z (.inl false)
    let top : Fin (n + 1) → A := z (.inl true)
    if top i = ω then ∏ p : Fin n, c.T (top (i.succAbove p)) fun l => z (.inr (p, l)) else 0
  d := Sum.elim (fun b => if b then !₂[0, h] else 0) fun p => c.d p.2 - !₂[0, δ]
  wt := Sum.rec (fun _ _ => 0) fun p => c.wt p.2
  w0 := n * c.w0

def boostedConfig (F : Flat) (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) (b ε : ℝ) (Ξ j : ℕ) : Compatibility (CMFieldProperties2 I j) :=
  let τ := selectionConfig ((canonicalConfig I j x).scale_transfer_props (Ξ * (1 + ε)))
    ⌊Real.exp (Ξ ^ 2 * quantileNorm I x ^ 2 / 2 - Ξ * b) / Ξ⌋₊ 1 ε
  τ.up (-τ.basisPairingEval F)

structure GaussianMomentLimits (F : Flat) (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : Prop where
  one : ∀ y ≥ (0 : ℝ),
    Tendsto (fun j => (pair2 1 (Compatibility.basis2 _) (canonicalConfig I j (shift3 x y))).ex F 1) hyperUltrafilter
      (𝓝 (Real.exp (y ^ 2 * quantileNorm I x ^ 2 / 2)))
  two : ∀ y ≥ (0 : ℝ), ∀ β,
    Tendsto (fun j => (matrixPair 1 (fun _ : Unit => Compatibility.basis2 _)
      (fun o : Bool => if o then (canonicalConfig I j (shift3 x y)).up β else Compatibility.basis2 _)
      fun _ _ => 1).ex F 1) hyperUltrafilter
    (𝓝 (gaussianExpMax (y * quantileNorm I x) β 0))

def ultrafilterProd {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) : Ultrafilter (D × S) :=
  𝒟.bind fun m => 𝒱.map (Prod.mk m)

theorem eventually_ultrafilterProd_iff {D S : Type} {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S}
    {p : D × S → Prop} :
    (∀ᶠ z in (ultrafilterProd 𝒟 𝒱 : Filter (D × S)), p z) ↔
      ∀ᶠ m in (𝒟 : Filter D), ∀ᶠ σ in (𝒱 : Filter S), p (m, σ) :=
  Iff.rfl

end AuxiliaryTheory.PlanarValuation
