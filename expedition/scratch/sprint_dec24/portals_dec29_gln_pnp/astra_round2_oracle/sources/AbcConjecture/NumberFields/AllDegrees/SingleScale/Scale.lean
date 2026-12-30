import AbcConjecture.NumberFields.AllDegrees.SingleScale.JetLiftStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)
open AbcNumberFields.E.Scale (wtN AdmissibleWeights)
open AbcNumberFields.G (Blk BlockVariableName)

structure Ctx (A : Host) (n : ℕ) where
  S : Window A n
  r : ℕ
  s : Fin r → A.O
  x : ℝ
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  zX : ℝ
  zW : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ

class Kind (σ : Type) where
  int : σ → Bool
def IsCarriedByMoveAtScale {X : Type} [MetricSpace X] [MulAction GG X] {σ : Type} [Fintype σ] (Z : σ → IVar) (pt : X) (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : GG, Off (mvF g Z) (app φ Z) p ∧ dist (g • pt) pt ≤ δ
def each {σ τ C : Type} (φ : (σ → ℤ) → τ → ℤ) (v : σ × C → ℤ) : τ × C → ℤ := fun l => φ (fun α => v (α, l.2)) l.1
def addTo {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + u * v γ)
def shV {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0

namespace Ctx
variable {A : Host} {n : ℕ} (K : Ctx A n)
abbrev C : Type := Finset (Fin K.r)
def lam : ℝ := K.S.lam
def er (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ
def row (b : Bool) (I : K.C) : A.O := if b then (if I = ∅ then 1 else 0) else jetRow K.s ∅ I
def val (c : K.C → ℤ) : A.O := ∑ I, (c I : A.O) * jetRow K.s ∅ I
def rows (σ : Type) [DecidableEq σ] [Kind σ] (α : σ) (l : σ × K.C) : A.O := if l.1 = α then K.row (Kind.int α) l.2 else 0
def fl {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := z l.1 + offset K.x l.2
def Size (b : Bool) (z : ℝ) : Prop := if b then z = K.zX else ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.zW + i * K.L
def Mild (c : ℕ) (y : A.M.F) : Prop := A.Obj (c * K.ρ) (c * K.D₀) y
def IsSmallCurveLabel (y : A.M.F) : Prop := A.Obj K.ρ₀ K.D₁ y
def Mid (y : A.M.F) : Prop := A.Obj (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
def IsStandardRepresentative {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → IVar) (w : σ → 𝒜 → A.O) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.Mild c y ∧ K.S.IsRep Z w a y e (i * K.π) (c * K.μ)
def hgt {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, Heights.mass n K.S.κ (fun j => a (α, j)) * z α

structure Nums : Prop where
  Q_ge : 100 ≤ K.Q
  n_pos : 0 < n
  n_le : n ≤ K.Q
  J_ge : (K.Q : ℝ) ^ 60 ≤ K.J
  lam_ge : (K.Q : ℝ) ^ 60 ≤ K.lam
  kap : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.tr ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  mg : K.S.mg ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.Rm ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.Dm ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  lost : 0 ≤ K.S.lost ∧ (K.Q : ℝ) ^ 20 * K.S.lost ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  room : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  prob : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.lP - K.zX) ≤ K.π
  zs : 1 ≤ K.zX ∧ 0 ≤ K.S.lP ∧ K.zX + K.S.lP ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.zX + 2 * K.x * K.r ≤ K.zW ∧ K.zW ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  win : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.zX ∧
    curveMargin K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  slim : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.er 60
  field : fieldLoss A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, lh (jetRow K.s ∅ I) ≤ K.J / K.Q
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
def HasOne : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → IVar), K.Size b z → IsConfiguration₂ V (fun I => z + offset K.x I) 0 →
  ∃ y, A.Obj K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.er 90 * K.lam * K.J) y ∧
    K.S.IsRep V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.er 90) (100 * K.π) (K.μ / (K.Q : ℝ) ^ 20)
def Express : Prop := ∀ (Λ : Type) [Fintype Λ] (z : Λ → A.O), Fintype.card Λ ≤ K.Q ^ 2 → ∃ (m : A.O) (c : Λ → K.C → ℤ),
  m ≠ 0 ∧ lh m ≤ K.J ∧ ∀ l, m * z l = K.val (c l) ∧ (z l = 0 → c l = 0) ∧
    ∀ I, |(c l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + lh (z l))
structure Std : Prop where
  num : K.Nums
  one : K.HasOne
  express : K.Express
end Ctx

variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : Kind (BlockVariableName dep) := ⟨Prod.snd⟩
structure Shape (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  depth_pos_and_le : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (Blk dep) ≤ K.Q

section Rungs
variable (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev UpperLevelIndex : Type := Blk dep × Fin (K.Q ^ 13 + 1)
abbrev ScaleVariable : Type := UpperLevelIndex K dep ⊕ BlockVariableName dep
def rr (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def rung (β : Blk dep) : ℕ → ScaleVariable K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def sz : ScaleVariable K dep → ℝ
  | .inl x => K.zW + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.zW
  | .inr (_, true) => K.zX
def aY (x : UpperLevelIndex K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ rr K τ (G.Blk.l x.1.1) then wtN (G.Blk.j x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def a0 : ScaleVariable K dep × Fin n → ℝ≥0
  | (.inl x, j) => aY K dep τ (x, j)
  | (.inr _, _) => 0
def aP : ScaleVariable K dep × Fin n → ℝ≥0
  | (.inl x, j) => aY K dep τ (x, j)
  | (.inr (β, false), j) => wtN (G.Blk.j β) 0 j
  | (.inr (_, true), _) => 0
def base : BlockVariableName dep → ScaleVariable K dep
  | (β, false) => rung K dep β (rr K τ (G.Blk.l β))
  | (β, true) => .inr (β, true)
def th (ω : ι → ℝ≥0) : BlockVariableName dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.Blk.l β) = τ (G.Blk.l β) then wtN (G.Blk.j β) (rr K τ (G.Blk.l β)) j else 0
  | ((_, false), _) => 0
def thI (ω : ι → ℝ≥0) : ScaleVariable K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => th K dep τ ω (x, j)
def blockChainPartialSum (u : ℤ) (v : ScaleVariable K dep → ℤ) : ScaleVariable K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ rr K τ (G.Blk.l x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (rung K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

instance : Kind (UpperLevelIndex K dep) := ⟨fun _ => false⟩
instance : Kind (ScaleVariable K dep) := ⟨Sum.elim (fun _ => false) Prod.snd⟩
def shT (z : ι → K.C → ℤ) : (ScaleVariable K dep × K.C → ℤ) → ScaleVariable K dep × K.C → ℤ :=
  shV (fun β : Blk dep => base K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.Blk.l β)
def shW (y : ι → K.C → ℤ) : (ScaleVariable K dep × K.C → ℤ) → ScaleVariable K dep × K.C → ℤ :=
  shV (fun β : Blk dep => (Sum.inr (β, false) : ScaleVariable K dep)) (fun β => .inr (β, true)) fun β => y (G.Blk.l β)
def frV (z : ι → K.C → ℤ) : (BlockVariableName dep × K.C → ℤ) → BlockVariableName dep × K.C → ℤ :=
  shV (fun β : Blk dep => ((β, false) : BlockVariableName dep)) (fun β => (β, true)) fun β => z (G.Blk.l β)
def frW (z : ι → K.C → ℤ) : BlockVariableName dep → BlockVariableName dep × K.C → A.O := G.fr dep (fun l => K.val (z l)) (K.rows (BlockVariableName dep))

structure Ref where
  I : Finset Name
  I' : Finset Name
  Z : ScaleVariable K dep × K.C → IVar
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → GG
  disj : Disjoint I I'
  depY : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set Name)
  depW : ∀ x c, DependsOn (Z (.inr x, c)) (I' : Set Name)
  conf : IsConfiguration₂ Z (K.fl (sz K dep)) 0
  confF : IsConfiguration₂ (Z ∘ Prod.map (base K dep τ) id) (K.fl (sz K dep ∘ base K dep τ)) 0
  rep₀ : K.IsStandardRepresentative (Z ∘ Prod.map Sum.inl id) (K.rows (UpperLevelIndex K dep)) (aY K dep τ) y₀ (K.er 60) 100 1
  rep₀' : K.IsStandardRepresentative Z (K.rows _) (a0 K dep τ) y₀ (K.er 60) 100 1
  repP : K.IsSmallCurveLabel yp ∧ K.IsStandardRepresentative Z (K.rows _) (aP K dep τ) yp (K.er 60) 100 1
  repΘ : ∀ ω, K.IsStandardRepresentative (Z ∘ Prod.map (base K dep τ) id) (K.rows (BlockVariableName dep)) (th K dep τ ω) (Θ ω) (K.er 60) 100 1
  repΘ' : ∀ ω, K.IsStandardRepresentative Z (K.rows _) (thI K dep τ ω) (Θ ω) (K.er 60) 100 1
  copies : U 0 = y₀ ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧ ∀ l ≤ K.j₀, K.Mild (K.Q ^ 43) (U l) ∧
    nrm (U l).ctr ≤ √2 ^ l * gd K.S (a0 K dep τ) 0 + 2 ^ l * (2 * K.er 60)
variable {K dep τ}
def Ref.F (R : Ref K dep τ) : BlockVariableName dep × K.C → IVar := R.Z ∘ Prod.map (base K dep τ) id
def Ref.pt (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.pl q).nu ((m : ℝ≥0) • R.y₀)
def Ref.referenceLatticeAt (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.pl q).nu ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure Good (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.zX
  step : ∀ (β : Blk dep) (i : ℕ), i + 1 ≤ rr K τ (G.Blk.l β) → IsCarriedByMoveAtScale (X := A.X q) R.Z ((A.pl q).nu ((m : ℝ≥0) • R.yp))
    (each (addTo (rung K dep β (i + 1)) (rung K dep β i) (((q : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20) (m * K.er 59)
  merge : ∀ l < K.j₀, A.B.col q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.col q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
def Ref.Clean (R : Ref K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.col q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def Ref.Ladder (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  IsCarriedByMoveAtScale R.Z (R.pt q m) (each (blockChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end Rungs

section Laws
variable (K : Ctx A n) {dep : ι → ℕ} (q : Nat.Primes) (Mx : ι → ℕ) (Λ : A.X q) (F : BlockVariableName dep × K.C → IVar)
def AdmissibleNumerators (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ Mx l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
def SmallN (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ, (∀ l I, |(y l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ Mx l
def LipLaw : Prop := Real.log (q : ℕ) * dist Λ Chain.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def TopLaw : Prop := ∀ (y : A.M.F) (e : ℝ), K.Mid y → 0 ≤ e → K.S.Shaped F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.TwistedHeight q Λ y ≤ K.er 10 * K.J * nrm y.ctr + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.er 40 * K.J
def GainLaw (zF : BlockVariableName dep → ℝ) : Prop := ∀ (N : ℕ) (s t : Blk dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.IsStandardRepresentative F (K.rows (BlockVariableName dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.er 50) 10 (K.Q ^ 10) →
  N * (K.hgt zF (G.wt dep s t) - K.er 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
def SmallLaw : Prop := ∀ z, SmallN K q Mx z →
  ∃ h : GG, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.er 10 * K.J ∧ Off (mvF h F) (app (frV K dep z) F) K.π
def MemCutRay (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.IsStandardRepresentative F (K.rows (BlockVariableName dep)) (G.wt dep 0 fun β => ω (G.Blk.l β)) x (K.er 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (nrm x.ctr + K.er 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * ip v.ctr x.ctr - K.er 10 * K.J * nrm v.ctr ≤ Real.log (q : ℕ) * (A.pl q).b v p
end Laws

structure Anchor (K : Ctx A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : BlockVariableName dep × K.C → IVar
  zF : BlockVariableName dep → ℝ
  Mx : ι → ℕ
  mv : (ι → K.C → ℤ) → GG
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  vol : (A.pl q).vol Λ = 0
  conf : IsConfiguration₂ F (K.fl zF) 0
  size : ∀ α, K.Size α.2 (zF α) ∧ K.zX ≤ zF α
  mx : ∀ l, τ l * K.J ≤ Mx l * Real.log (q : ℕ) ∧ Mx l * Real.log (q : ℕ) ≤ 2 * K.J
  mv_zero : mv 0 = 1
  mv_off : ∀ z, AdmissibleNumerators K q Mx 2 z → Off (mvF (mv z) F) (app (frV K dep z) F) K.π
  lip : LipLaw K q Λ
  top : TopLaw K q Λ F
  gain : GainLaw K q Λ F zF
  small : SmallLaw K q Mx Λ F

abbrev FamilySubobject (K : Ctx A n) (dep : ι → ℕ) := ∀ P : A.FieldPair, Hat A n P (BlockVariableName dep × K.C) → (A.res P).M.Sub Unit
def stp (K : Ctx A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : Blk dep → ℝ≥0) (b : ℝ) : FamilySubobject K dep :=
  fun P E => (K.S.pt (frW K dep z) (G.wt dep s t) P E).step b
def IsFixedByFamilyStabilizer {K : Ctx A n} {dep : ι → ℕ} (U : FamilySubobject K dep) : Prop := ∀ P ∈ K.S.W, ∀ E, Unif (fun ω α => E α ω) →
  ∀ h : GG, (∀ α, variableMap₂ h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E

namespace Anchor
variable {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : Anchor K dep τ)
abbrev Adm (z : ι → K.C → ℤ) : Prop := AdmissibleNumerators K a.q a.Mx 1 z
def ExistsNearlyFixedRayPoint (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.pl a.q).vol p = 0 ∧ MemCutRay K a.q a.Λ a.F ω p ∧
  ∀ z, a.Adm z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.er 10 * K.J
def IsAdmissibleAtomAtScale (x : G.Atom dep (ι → K.C → ℤ)) : Prop := a.Adm x.y ∧ AdmissibleWeights x.s x.t
def Ψ (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.Phi a.q (a.mv z • a.Λ) T
def WordReducesWithinAtScale (T : A.M.Sub Unit) (U : FamilySubobject K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.Word T ∧ -A.deg T + 4 ≤ c * K.D₀ ∧ K.S.Most (c * K.μ) fun P =>
    ∀ E, HatAt ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → ValLat.d1 (A.red P T) (U P E) ≤ ϱ
structure Vals where
  x : (Blk dep → ℝ≥0) → (Blk dep → ℝ≥0) → A.M.F
  lev : (Blk dep → ℝ≥0) → (Blk dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.Fin' (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.IsSmallCurveLabel (x s t) ∧ K.IsStandardRepresentative a.F (K.rows (BlockVariableName dep)) (G.wt dep s t) (x s t) (K.er 60) 100 1 ∧
    A.D (x s t) ≤ K.hgt a.zF (G.wt dep s t) + K.er 60 * K.lam * K.J ∧ nrm (x s t).ctr ≤ K.Q * K.lam ∧
    A.TwistedHeight a.q a.Λ (x s t) ≤ 2 * K.er 9 * K.lam * K.J
  win : ∀ s t b, b * K.sig ≤ lev s t b ∧ lev s t b ≤ b * K.sig + 2 * K.er 4
  tight : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.er 4 * K.J) ≤ A.Phi a.q a.Λ ((x s t).step (lev s t b))
variable {a}
def Vals.val (V : a.Vals) (x : G.Atom dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.mvS (a.mv x.y) ((V.x x.s x.t).step (V.lev x.s x.t x.β))
def Vals.fine (V : a.Vals) (x : G.Atom dep (ι → K.C → ℤ)) : FamilySubobject K dep := stp K x.y x.s x.t (V.lev x.s x.t x.β)
end Anchor

end AbcNumberFields.DegreeFree.Layer
