import AbcConjecture.NumberFields.AllDegrees.SingleScale.RepresentativeStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)
open AbcNumberFields.E.Scale (wtN AdmissibleWeights)
open AbcNumberFields.G (Blk BlockVariableName)

section
variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure RungLaws : Prop where
  singleScaleRungBounds : ∀ l, 1 ≤ rr K τ l ∧ rr K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rr K τ l ∧ rr K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  rung_injective : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → rung K dep β i = rung K dep β' i' → β = β' ∧ i = i'
  chainVariable_ne : ∀ β β' i, rung K dep β i ≠ .inr (β', true)
  chainVariable_succ : ∀ x : UpperLevelIndex K dep, rung K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  size_rung : ∀ β i, i ≤ K.Q ^ 13 + 1 → sz K dep (rung K dep β i) = K.zW + i * K.L
  profile_rung : ∀ β i j, i ≤ rr K τ (G.Blk.l β) → aP K dep τ (rung K dep β i, j) = wtN (G.Blk.j β) i j
  a0_top : ∀ β j, a0 K dep τ (base K dep τ (β, false), j) = wtN (G.Blk.j β) (rr K τ (G.Blk.l β)) j
  interlace : ∀ (β : Blk dep) i, Interlace (wtN (n := n) (G.Blk.j β) (i + 1)) (wtN (G.Blk.j β) i)
  kind : (∀ β i, Kind.int (rung K dep β i) = false) ∧ ∀ α, Kind.int (base K dep τ α) = Kind.int α
  base_inj : Function.Injective (base K dep τ)
  thI_base : ∀ ω, (∀ α j, thI K dep τ ω (base K dep τ α, j) = th K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (base K dep τ) → thI K dep τ ω x = 0
  card : Fintype.card (ScaleVariable K dep) ≤ K.Q ^ 15 ∧ Fintype.card (UpperLevelIndex K dep) ≤ K.Q ^ 15 ∧ Fintype.card (BlockVariableName dep) ≤ K.Q ^ 15
  size : ∀ x, K.Size (Kind.int x) (sz K dep x) ∧ K.zX ≤ sz K dep x
  sum : ∑ x, (aY K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (aP K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (th K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure ShearLaws : Prop where
  shT_base : ∀ z v, shT K dep τ z v ∘ Prod.map (base K dep τ) id = frV K dep z (v ∘ Prod.map (base K dep τ) id)
  shW_inl : ∀ y v x c, shW K dep y v (.inl x, c) = v (.inl x, c)
  ladder_shear : ∀ u y v, each (blockChainPartialSum K dep τ u) (shW K dep y v) ∘ Prod.map (base K dep τ) id =
    frV K dep (fun l I => y l I * u ^ rr K τ l) (each (blockChainPartialSum K dep τ u) v ∘ Prod.map (base K dep τ) id)
  ladder_top : ∀ u β, ∃ f : (UpperLevelIndex K dep → ℤ) → ℤ, ∀ v, blockChainPartialSum K dep τ u v (base K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ rr K τ (G.Blk.l β) * v (.inr (β, false))
structure GramLaws : Prop where
  ends : gd K.S (a0 K dep τ) (aP K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * gd K.S (a0 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  th_nrm : ∀ ω, gd K.S (th K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  th_cut : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    gd K.S (th K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.Blk.l β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  wt_nrm : ∀ (N : ℕ) (s t : Blk dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    gd K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def RungCombinatorics : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → RungLaws K dep τ
def ShearFacts : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ShearLaws K dep τ
def GramFacts : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → GramLaws K dep τ
def GramGain : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (N : ℕ) (s t : Blk dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : ScaleVariable K dep × Fin n → ℝ≥0,
    (∀ α j, a (base K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (base K dep τ) → a x = 0) ∧
    gd K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.hgt (sz K dep ∘ base K dep τ) (G.wt dep s t) - 2 * K.er 10 * K.lam * K.J) ≤
      ℓ * Gam K.S (fun x => (a x : ℝ)) fun x => (a0 K dep τ x : ℝ)
def ExistsBoxesWithCanonicalReps : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → Shape K dep τ → Nonempty (Ref K dep τ)
def Shallow {A : Host} {n : ℕ} (K : Ctx A n) (q : Nat.Primes) (M : A.O) : Prop :=
  ∀ (u : A.O) (G : ℕ), u ∣ M → logNorm (u ^ G) = G * logNorm u ∧ G * (logNorm u - K.S.lP) ≤ depthOff q (u ^ G)
def GoodExists : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (cuts : List (ι → ℝ≥0)) (M : A.O), cuts.length ≤ K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), Good R q m ∧ Shallow K q M ∧ ∀ ω ∈ cuts, R.Clean q ω
def LadderMove : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (q : Nat.Primes) (Z : ScaleVariable K dep × K.C → IVar) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : Blk dep) (i : ℕ), i + 1 ≤ rr K τ (G.Blk.l β) →
    IsCarriedByMoveAtScale Z pt (each (addTo (rung K dep β (i + 1)) (rung K dep β i) u)) p δ) →
  IsCarriedByMoveAtScale Z pt (each (blockChainPartialSum K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def LatticeFacts : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → R.Ladder q m ∧
  (∀ g : GG, Off (mvF g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.pt q m) (R.pt q m) ≤ m * (3 * K.er 60)) ∧
  LipLaw K q (R.pt q m)
def AnchorFree : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ) (g : GG),
  Off (mvF g R.Z) (app (each (blockChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) → K.S.Free R.I R.F g (10 * K.π) 1
def MergeBound : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.pl q).b T (R.pt q m) ≤ K.er 11 * K.J * nrm T.ctr + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
def AnchorSlope : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m →
  K.S.Slope R.I (fun y => -A.TwistedHeight q (R.pt q m) y) (fun l : Fin K.j₀ => R.h l) (K.er 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.er 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def AnchorTop : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → TopLaw K q (R.pt q m) R.F
def AnchorGain : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → GainLaw K q (R.pt q m) R.F (sz K dep ∘ base K dep τ)
def AnchorSmall : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → SmallLaw K q (fun l => m * rr K τ l) (R.pt q m) R.F
def AnchorRay : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.Clean q ω →
  MemCutRay K q (R.pt q m) R.F ω (R.referenceLatticeAt q m ω)
def AnchorShear : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : GG), (∀ l, ω l ≠ τ l → z l = 0) →
  Off (mvF g R.Z) (app (shT K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.referenceLatticeAt q m ω) (R.referenceLatticeAt q m ω) ≤ K.er 10 * K.J
def AnchorMoves : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → (∀ l, τ l * K.J ≤ (m * rr K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * rr K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → GG, mv 0 = 1 ∧
  ∀ z, AdmissibleNumerators K q (fun l => m * rr K τ l) 2 z →
    Off (mvF (mv z) R.Z) (app (shT K dep τ z) R.Z) K.π ∧ Off (mvF (mv z) R.F) (app (frV K dep z) R.F) K.π
def AnchorExists : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → Shape K dep τ → ∀ (cuts : List (ι → ℝ≥0)) (M : A.O), cuts.length ≤ K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J →
  ∃ a : Anchor K dep τ, Shallow K a.q M ∧ ∀ ω ∈ cuts, (∀ l, ω l = τ l ∨ ω l = 0) → a.ExistsNearlyFixedRayPoint ω

end AbcNumberFields.DegreeFree.Layer
