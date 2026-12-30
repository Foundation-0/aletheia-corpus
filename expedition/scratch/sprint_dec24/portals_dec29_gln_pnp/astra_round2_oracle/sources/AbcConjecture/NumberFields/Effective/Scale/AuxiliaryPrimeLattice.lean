import AbcConjecture.NumberFields.Effective.Scale.Defs
import AbcConjecture.Foundations.WittJets.LiouvillePoints.Locality

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure Shape (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  depth_pos_and_le : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (Blk dep) ≤ K.Q

def wtN {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section Rungs
variable (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev EffectiveUpperChainIndex : Type := Blk dep × Fin (K.Q ^ 13 + 1)
abbrev EffectiveVariableIndex : Type := EffectiveUpperChainIndex K dep ⊕ BlockVariableName dep
def rr (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def rung (β : Blk dep) : ℕ → EffectiveVariableIndex K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def sz : EffectiveVariableIndex K dep → ℝ
  | .inl x => K.zW + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.zW
  | .inr (_, true) => K.zX
def aY (x : EffectiveUpperChainIndex K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ rr K τ (G.Blk.l x.1.1) then wtN (G.Blk.j x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def a0 : EffectiveVariableIndex K dep × Fin n → ℝ≥0
  | (.inl x, j) => aY K dep τ (x, j)
  | (.inr _, _) => 0
def aP : EffectiveVariableIndex K dep × Fin n → ℝ≥0
  | (.inl x, j) => aY K dep τ (x, j)
  | (.inr (β, false), j) => wtN (G.Blk.j β) 0 j
  | (.inr (_, true), _) => 0
def base : BlockVariableName dep → EffectiveVariableIndex K dep
  | (β, false) => rung K dep β (rr K τ (G.Blk.l β))
  | (β, true) => .inr (β, true)
def th (ω : ι → ℝ≥0) : BlockVariableName dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.Blk.l β) = τ (G.Blk.l β) then wtN (G.Blk.j β) (rr K τ (G.Blk.l β)) j else 0
  | ((_, false), _) => 0
def thI (ω : ι → ℝ≥0) : EffectiveVariableIndex K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => th K dep τ ω (x, j)
def effectiveChainPartialSum (u : ℤ) (v : EffectiveVariableIndex K dep → ℤ) : EffectiveVariableIndex K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ rr K τ (G.Blk.l x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (rung K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
def shT (z : ι → ℤ) : (EffectiveVariableIndex K dep → ℤ) → EffectiveVariableIndex K dep → ℤ :=
  shA (fun β : Blk dep => base K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.Blk.l β)
def shW (y : ι → ℤ) : (EffectiveVariableIndex K dep → ℤ) → EffectiveVariableIndex K dep → ℤ :=
  shA (fun β : Blk dep => (Sum.inr (β, false) : EffectiveVariableIndex K dep)) (fun β => .inr (β, true)) fun β => y (G.Blk.l β)

structure Ref where
  I : Finset Name
  I' : Finset Name
  Z : EffectiveVariableIndex K dep → IVar
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  disj : Disjoint I I'
  depY : ∀ x, DependsOn (Z (.inl x)) (I : Set Name)
  depW : ∀ x, DependsOn (Z (.inr x)) (I' : Set Name)
  conf : IsConfiguration₂ Z (sz K dep) 0
  confF : IsConfiguration₂ (Z ∘ base K dep τ) (sz K dep ∘ base K dep τ) 0
  rep₀ : K.IsEffectiveStandardRep (Z ∘ Sum.inl) (aY K dep τ) y₀ (K.er 60) 100 1
  rep₀' : K.IsEffectiveStandardRep Z (a0 K dep τ) y₀ (K.er 60) 100 1
  repP : K.HasSmallRangeAndHeight yp ∧ K.IsEffectiveStandardRep Z (aP K dep τ) yp (K.er 60) 100 1
  repΘ : ∀ ω, K.IsEffectiveStandardRep (Z ∘ base K dep τ) (th K dep τ ω) (Θ ω) (K.er 60) 100 1
  repΘ' : ∀ ω, K.IsEffectiveStandardRep Z (thI K dep τ ω) (Θ ω) (K.er 60) 100 1
variable {K dep τ}
def Ref.F (R : Ref K dep τ) : BlockVariableName dep → IVar := R.Z ∘ base K dep τ
def Ref.pt (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.pl q).nu ((m : ℝ≥0) • R.y₀)
def Ref.auxiliaryPrimeLattice (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.pl q).nu ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure Good (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.S.W
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.zX
  step : ∀ (β : Blk dep) (i : ℕ), i + 1 ≤ rr K τ (G.Blk.l β) → IsCarriedByNearlyFixingElement (A := A) (q := q) R.Z ((A.pl q).nu ((m : ℝ≥0) • R.yp))
    (fun v => Function.update v (rung K dep β (i + 1)) (v (rung K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (rung K dep β i)))
    (K.π / (K.Q : ℝ) ^ 20) (m * K.er 59)
def Ref.Clean (R : Ref K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.col q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def Ref.Ladder (R : Ref K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  IsCarriedByNearlyFixingElement R.Z (R.pt q m) (effectiveChainPartialSum K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end Rungs

section Laws
variable (K : Ctx d n) {dep : ι → ℕ} (q : Nat.Primes) (Mx : ι → ℕ) (Λ : A.X q) (F : BlockVariableName dep → IVar)
def AdmissibleNumerators₂ (z : ι → ℤ) : Prop := ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ Mx l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
def SmallN (z : ι → ℤ) : Prop := ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l => y l * ((q : ℕ) : ℤ) ^ Mx l
def LipLaw : Prop := Real.log (q : ℕ) * dist Λ Chain.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def TopLaw : Prop := ∀ (y : A.M.F) (e : ℝ), K.Mid y → 0 ≤ e → Spread.Shaped K.S F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -TwistedHeight₂ d q Λ y ≤ K.er 10 * K.J * nrm y.ctr + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.er 40 * K.J
def GainLaw (zF : BlockVariableName dep → ℝ) : Prop := ∀ (N : ℕ) (s t : Blk dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.IsEffectiveStandardRep F ((N : ℝ≥0) • G.wt dep s t) y (N * K.er 50) 10 (K.Q ^ 10) →
  N * (K.hgt zF (G.wt dep s t) - K.er 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
def SmallLaw : Prop := ∀ z, SmallN K q Mx z →
  ∃ h : GG, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.er 10 * K.J ∧ Off (mvF h F) (G.fr dep z F) K.π
def OnAuxiliaryCutRay (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.IsEffectiveStandardRep F (G.wt dep 0 fun β => ω (G.Blk.l β)) x (K.er 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (nrm x.ctr + K.er 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * ip v.ctr x.ctr - K.er 10 * K.J * nrm v.ctr ≤ Real.log (q : ℕ) * (A.pl q).b v p
end Laws

structure Anchor (K : Ctx d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : BlockVariableName dep → IVar
  zF : BlockVariableName dep → ℝ
  Mx : ι → ℕ
  mv : (ι → ℤ) → GG
  mem : q ∈ K.S.W
  vol : (A.pl q).vol Λ = 0
  conf : IsConfiguration₂ F zF 0
  size : ∀ α, zF α ∈ K.S.sizes ∧ K.zX ≤ zF α
  gap : ∀ β, zF (β, true) + K.zX ≤ zF (β, false)
  mx : ∀ l, τ l * K.J ≤ Mx l * Real.log (q : ℕ) ∧ Mx l * Real.log (q : ℕ) ≤ 2 * K.J
  mv_zero : mv 0 = 1
  mv_off : ∀ z, AdmissibleNumerators₂ K q Mx z → Off (mvF (mv z) F) (G.fr dep z F) K.π
  lip : LipLaw K q Λ
  top : TopLaw K q Λ F
  gain : GainLaw K q Λ F zF
  small : SmallLaw K q Mx Λ F

def auxiliaryPrimeFrame {dep : ι → ℕ} {N : ℕ} (q : ℕ) (Mx : ι → ℕ) (z : ι → ℤ) (E : BlockVariableName dep → NameSampleSpace → ZMod N) : BlockVariableName dep → NameSampleSpace → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.Blk.l β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ Mx (G.Blk.l β) * E (β, true) ω
abbrev UniformFamilySubobject₂ (A : Arith) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → NameSampleSpace → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit
def AdmissibleWeights {dep : ι → ℕ} (s t : Blk dep → ℝ≥0) : Prop := (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace Anchor
variable {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : Anchor K dep τ)
abbrev Adm (z : ι → ℤ) : Prop := AdmissibleNumerators₂ K a.q a.Mx z
def HasNearlyFixedCutPoint (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.pl a.q).vol p = 0 ∧ OnAuxiliaryCutRay K a.q a.Λ a.F ω p ∧
  ∀ z, a.Adm z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.er 10 * K.J
def IsAdmissibleAtomAuxPrime (x : G.Atom dep (ι → ℤ)) : Prop := a.Adm x.y ∧ AdmissibleWeights x.s x.t
def Ψ (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := Phi d a.q (a.mv z • a.Λ) T
def stp (z : ι → ℤ) (s t : Blk dep → ℝ≥0) (b : ℝ) : UniformFamilySubobject₂ A n (BlockVariableName dep) :=
  fun P E => (K.S.ζ' P (auxiliaryPrimeFrame a.q a.Mx z E) (G.wt dep s t)).step b
def WordReducesWithinAuxPrime (T : A.M.Sub Unit) (U : UniformFamilySubobject₂ A n (BlockVariableName dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.Word T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.S.Most (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, HatAt ((P : ℕ) ^ n) a.F E (90 * K.π) → ValLat.d1 (A.red P T) (U P E) ≤ ϱ
def IsFixedByFamilyStabilizer₂ (U : UniformFamilySubobject₂ A n (BlockVariableName dep)) : Prop := ∀ P ∈ K.S.W, P ≠ a.q → ∀ E, Unif (fun ω α => E α ω) →
  ∀ h : GG, (∀ α, variableMap₂ h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E
structure Vals where
  x : (Blk dep → ℝ≥0) → (Blk dep → ℝ≥0) → A.M.F
  lev : (Blk dep → ℝ≥0) → (Blk dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.Fin' (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.HasSmallRangeAndHeight (x s t) ∧ K.IsEffectiveStandardRep a.F (G.wt dep s t) (x s t) (K.er 60) 100 1 ∧
    d.D (x s t) ≤ K.hgt a.zF (G.wt dep s t) + K.er 60 * K.lam * K.J ∧ nrm (x s t).ctr ≤ K.Q * K.lam ∧
    TwistedHeight₂ d a.q a.Λ (x s t) ≤ 2 * K.er 9 * K.lam * K.J
  win : ∀ s t b, b * K.sig ≤ lev s t b ∧ lev s t b ≤ b * K.sig + 2 * K.er 4
  tight : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.er 4 * K.J) ≤ Phi d a.q a.Λ ((x s t).step (lev s t b))
variable {a}
def Vals.val (V : a.Vals) (x : G.Atom dep (ι → ℤ)) : A.M.Sub Unit :=
  mvS A (a.mv x.y) ((V.x x.s x.t).step (V.lev x.s x.t x.β))
def Vals.fine (V : a.Vals) (x : G.Atom dep (ι → ℤ)) : UniformFamilySubobject₂ A n (BlockVariableName dep) := a.stp x.y x.s x.t (V.lev x.s x.t x.β)
end Anchor

end AbcNumberFields.E.Scale
