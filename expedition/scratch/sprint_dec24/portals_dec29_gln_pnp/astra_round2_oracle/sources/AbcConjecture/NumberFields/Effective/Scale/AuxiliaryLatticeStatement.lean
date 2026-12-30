import AbcConjecture.NumberFields.Effective.Scale.AuxiliaryPrimeLattice
import AbcConjecture.NumberFields.Effective.Scale.RepresentativeStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

section
variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure RungLaws : Prop where
  effectiveRungBounds : ∀ l, 1 ≤ rr K τ l ∧ rr K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ rr K τ l ∧ rr K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  rung_injective : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → rung K dep β i = rung K dep β' i' → β = β' ∧ i = i'
  chainVariable_ne : ∀ β β' i, rung K dep β i ≠ .inr (β', true)
  chainVariable_succ : ∀ x : EffectiveUpperChainIndex K dep, rung K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  size_rung : ∀ β i, i ≤ K.Q ^ 13 + 1 → sz K dep (rung K dep β i) = K.zW + i * K.L
  profile_rung : ∀ β i j, i ≤ rr K τ (G.Blk.l β) → aP K dep τ (rung K dep β i, j) = wtN (G.Blk.j β) i j
  a0_top : ∀ β j, a0 K dep τ (base K dep τ (β, false), j) = wtN (G.Blk.j β) (rr K τ (G.Blk.l β)) j
  interlace : ∀ (β : Blk dep) i, Interlace (wtN (n := n) (G.Blk.j β) (i + 1)) (wtN (G.Blk.j β) i)
  base_inj : Function.Injective (base K dep τ)
  thI_base : ∀ ω, (∀ α j, thI K dep τ ω (base K dep τ α, j) = th K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (base K dep τ) → thI K dep τ ω x = 0
  card : Fintype.card (EffectiveVariableIndex K dep) ≤ K.Q ^ 15 ∧ Fintype.card (EffectiveUpperChainIndex K dep) ≤ K.Q ^ 15 ∧ Fintype.card (BlockVariableName dep) ≤ K.Q ^ 15
  size : ∀ x, sz K dep x ∈ K.S.sizes ∧ K.zX ≤ sz K dep x
  sum : ∑ x, (aY K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (aP K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (th K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure ShearLaws : Prop where
  shT_base : ∀ z v, shT K dep τ z v ∘ base K dep τ = G.fr dep z (v ∘ base K dep τ)
  shW_inl : ∀ y v x, shW K dep y v (.inl x) = v (.inl x)
  ladder_shear : ∀ u y v, effectiveChainPartialSum K dep τ u (shW K dep y v) ∘ base K dep τ =
    G.fr dep (fun l => y l * u ^ rr K τ l) (effectiveChainPartialSum K dep τ u v ∘ base K dep τ)
  ladder_top : ∀ u β, ∃ f : (EffectiveUpperChainIndex K dep → ℤ) → ℤ, ∀ v, effectiveChainPartialSum K dep τ u v (base K dep τ (β, false)) =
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

def RungCombinatorics : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → RungLaws K dep τ
def ShearFacts : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ShearLaws K dep τ
def GramFacts : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → GramLaws K dep τ
def GramGain : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (N : ℕ) (s t : Blk dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : EffectiveVariableIndex K dep × Fin n → ℝ≥0,
    (∀ α j, a (base K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (base K dep τ) → a x = 0) ∧
    gd K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.hgt (sz K dep ∘ base K dep τ) (G.wt dep s t) - 2 * K.er 10 * K.lam * K.J) ≤
      ℓ * Gam K.S (fun x => (a x : ℝ)) fun x => (a0 K dep τ x : ℝ)
def ExistsBoxesWithCanonicalReps : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → Shape K dep τ → Nonempty (Ref K dep τ)
def GoodExists : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → Shape K dep τ → ∀ (R : Ref K dep τ) (cuts : List (ι → ℝ≥0)) (M : ℤ), cuts.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ (q : Nat.Primes) (m : ℕ), Good R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ cuts, R.Clean q ω
def LadderMove : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (q : Nat.Primes) (Z : EffectiveVariableIndex K dep → IVar) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : Blk dep) (i : ℕ), i + 1 ≤ rr K τ (G.Blk.l β) → IsCarriedByNearlyFixingElement Z pt
    (fun v => Function.update v (rung K dep β (i + 1)) (v (rung K dep β (i + 1)) + u * v (rung K dep β i))) p δ) →
  IsCarriedByNearlyFixingElement Z pt (effectiveChainPartialSum K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def LatticeFacts : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → R.Ladder q m ∧
  (∀ g : GG, Off (mvF g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π → dist (g • R.pt q m) (R.pt q m) ≤ m * (3 * K.er 60)) ∧
  LipLaw K q (R.pt q m)
def AnchorFree : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ) (g : GG),
  Off (mvF g R.Z) (app (effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π / 4) → Spread.Free K.S R.I R.F g⁻¹ (10 * K.π) 1
def AnchorSlope : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m →
  Spread.Slope K.S R.I (fun y => -TwistedHeight₂ d q (R.pt q m) y) ((K.Q : ℝ) ^ 8 * K.lam * K.J) (K.er 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def AnchorTop : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → TopLaw K q (R.pt q m) R.F
def AnchorGain : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → GainLaw K q (R.pt q m) R.F (sz K dep ∘ base K dep τ)
def AnchorSmall : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → SmallLaw K q (fun l => m * rr K τ l) (R.pt q m) R.F
def AnchorRay : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.Clean q ω →
  OnAuxiliaryCutRay K q (R.pt q m) R.F ω (R.auxiliaryPrimeLattice q m ω)
def AnchorShear : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → ∀ (ω : ι → ℝ≥0) (z : ι → ℤ) (g : GG), (∀ l, ω l ≠ τ l → z l = 0) →
  Off (mvF g R.Z) (app (shT K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.auxiliaryPrimeLattice q m ω) (R.auxiliaryPrimeLattice q m ω) ≤ K.er 10 * K.J
def AnchorMoves : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Nums → Shape K dep τ → ∀ (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ), Good R q m → (∀ l, τ l * K.J ≤ (m * rr K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * rr K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → ℤ) → GG, mv 0 = 1 ∧
  ∀ z, AdmissibleNumerators₂ K q (fun l => m * rr K τ l) z →
    Off (mvF (mv z) R.Z) (app (shT K dep τ z) R.Z) K.π ∧ Off (mvF (mv z) R.F) (G.fr dep z R.F) K.π
def AnchorExists : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → Shape K dep τ → ∀ (cuts : List (ι → ℝ≥0)) (M : ℤ), cuts.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) →
  ∃ a : Anchor K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ cuts, (∀ l, ω l = τ l ∨ ω l = 0) → a.HasNearlyFixedCutPoint ω

end AbcNumberFields.E.Scale
