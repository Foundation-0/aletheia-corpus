import AbcConjecture.NumberFields.Foundations.LiouvilleRule
import AbcConjecture.Foundations.WittJets.Definitions.LimitStructures
import AbcConjecture.Foundations.WittJets.Definitions.Exact

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets (LatticeWord ExactnessPredicate Scale)

section Vocab
variable {ι : Type} (dep : ι → ℕ)

abbrev Blk : Type := WittJets.WittPolynomials.Var dep
def Blk.l {dep : ι → ℕ} (β : Blk dep) : ι := β.1.1
def Blk.j {dep : ι → ℕ} (β : Blk dep) : ℕ := β.1.2
abbrev BlockVariableName : Type := Blk dep × Bool

def fr {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : BlockVariableName dep → M) : BlockVariableName dep → M
  | (β, false) => E (β, false) + y (Blk.l β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : Blk dep → ℝ≥0) : BlockVariableName dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = Blk.j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def nb [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : Blk dep => Blk.l β ∈ T).card

structure Atom (V : Type) where
  y : V
  s : Blk dep → ℝ≥0
  t : Blk dep → ℝ≥0
  β : ℝ

variable {dep}
def Atom.map {V V' : Type} (f : V → V') (x : Atom dep V) : Atom dep V' := ⟨f x.y, x.s, x.t, x.β⟩
def Atom.Pos {V : Type} (x : Atom dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def atP [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ}
    (ζ : Heights.Comb W n) (E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)) (σ : ℝ) (x : Atom dep (ι → ZMod (p ^ n))) :
    W.M.Sub Unit :=
  (ζ (fr dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def mapPt {V V' : Type} (f : V → V') : Letter ι V → Letter ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace Scale
variable (dep) (s : Scale) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]
def vol (β : Blk dep) (α : ℝ) : Atom dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def cut (ω : ι → ℝ≥0) (γ : ℝ) : Atom dep V := ⟨0, 0, fun β => ω (Blk.l β), γ * s.N⟩
def near (z : V) (T : Finset ι) (θ : ℝ) : Atom dep V :=
  ⟨z, fun β => if Blk.l β ∈ T then 1 else 0, 0, nb dep T * s.A - θ * s.N⟩
def mβ (β : Blk dep) : LatticeWord (Atom dep V) := .atom (vol dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩
def M : LatticeWord (Atom dep V) :=
  match (Finset.univ : Finset (Blk dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .infs (mβ dep s β) (l.map (mβ dep s))
def O : LatticeWord (Atom dep V) :=
  M dep s ⊓ .sups (.atom (cut dep s 1 1)) ((Finset.univ : Finset (Blk dep)).toList.map fun β =>
    .atom (vol dep β (s.A + s.ε * s.N)))
def S : Letter ι V → LatticeWord (Atom dep V)
  | .t z T θ => (M dep s ⊓ .atom (near dep s z T θ)) ⊔ O dep s
  | .c ω γ => (M dep s ⊓ .atom (cut dep s ω γ)) ⊔ O dep s
end Scale
end Vocab

section World
variable {ι : Type}

def Admissible (R : Regime) (τ : ι → ℝ≥0) (x : ι → IntegerSeq) : Prop :=
  ∀ l, R.Exp (x l) ∧ R.sz (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
def RateZero (R : Regime) (x : ι → IntegerSeq) : Prop :=
  ∀ l, R.Exp (x l) ∧ R.sz (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
def residues (i m : ℕ) (x : ι → IntegerSeq) : ι → ZMod m := fun l => (x l i : ZMod m)

variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
structure TowerLimitStructure (X : ExactnessPredicate) (R : Regime) (τ : ι → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : RkLat 𝔏]
  val : Atom dep (ι → IntegerSeq) → 𝔏
  Tight : (ι → IntegerSeq) → Set 𝔏
  ix : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, Admissible R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : Blk dep → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  tight_val : ∀ x : Atom dep (ι → IntegerSeq), Admissible R τ x.y → x.Pos → val x ∈ Tight x.y
  tight_small : ∀ x : Atom dep (ι → IntegerSeq), RateZero R x.y → x.Pos → val x ∈ Tight 0
  tight_sup : ∀ z, Admissible R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  tight_inf : ∀ z, Admissible R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  indexLeDepthMulRel : ∀ u g S S', (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 ≤ g → ix u g S S' ≤ (LimitPlaceIndex.fin u).depth R * g * ValLat.rel S S'
  indexTriangle₂ : ∀ u g S S' S'', (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 ≤ g → ix u g S S'' ≤ ix u g S S' + ix u g S' S''
  indexSup₂ : ∀ u g z S', (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 ≤ g → Admissible R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ix u g (S₁ ⊔ S₂) S' ≤ ix u g S₁ S' + ix u g S₂ S'
  indexInf₂ : ∀ u g z S, (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 ≤ g → Admissible R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ix u g S (S₁ ⊓ S₂) ≤ ix u g S S₁ + ix u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 < (LimitPlaceIndex.fin u).depth R → 2 * (LimitPlaceIndex.fin u).depth R < τ l →
    0 ≤ g → Admissible R τ z → z l = cst u → (∀ b, s b = if Blk.l b = l then 1 else 0) →
    ix u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  depth_mul_rel_le : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (LimitPlaceIndex.fin (u f)).IsAdmissiblePlace R ∧ 0 ≤ g f) → Pairwise (fun f f' => (LimitPlaceIndex.fin (u f)).Disj R (.fin (u f'))) →
    Admissible R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (Blk.l β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (Blk.l β), γ⟩ ≤ K →
    (∑ f, (LimitPlaceIndex.fin (u f)).depth R * g f - γ) * ValLat.rel S K ≤ ∑ f, ix (u f) (g f) S K
  W : ∀ P : Nat.Primes, JetTheory.ResData P
  ζ : ∀ p : ℕ × Nat.Primes, Comb (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, BlockVariableName dep → JetTheory.NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.mostP, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ JetTheory.Unif fun ω α => E p α ω
  big : Tendsto σ R.mostP atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.mostP, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : LatticeWord (Atom dep (ι → IntegerSeq)), x.All (fun a => Admissible R τ a.y ∧ a.Pos) →
    x'.All (fun a => Admissible R τ a.y ∧ a.Pos) →
    Tendsto (fun p : ℕ × Nat.Primes => ValLat.rel ((x.map (Atom.map (residues p.1 _))).eval (atP (ζ p) (E p) (σ p)))
      ((x'.map (Atom.map (residues p.1 _))).eval (atP (ζ p) (E p) (σ p)))) R.mostP
      (𝓝 (ValLat.rel (x.eval val) (x'.eval val)))

attribute [instance] TowerLimitStructure.rk

variable {dep}
def TowerLimitStructure.eval {X : ExactnessPredicate} {R : Regime} {τ : ι → ℝ≥0} (W : TowerLimitStructure dep X R τ) (s : Scale) {V : Type} (Y : V → ι → IntegerSeq)
    (x : LatticeWord (Letter ι V)) : W.𝔏 :=
  (x.bind fun a => Scale.S dep s (mapPt Y a)).eval W.val
end World

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : JetTheory.ResData p} {n : ℕ}
def evP (s : Scale) (ζ : Heights.Comb W n) (E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)) (σ : ℝ) {V : Type}
    (y : V → ι → ℤ) (x : LatticeWord (Letter ι V)) : W.M.Sub Unit :=
  (x.bind fun a => Scale.S dep s (mapPt (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (atP ζ E σ)
def relLengthModPrime (s : Scale) (ζ : Heights.Comb W n) (E : BlockVariableName dep → JetTheory.NameSampleSpace → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  ValLat.rel ((Scale.M dep s (V := ι → ZMod (p ^ n))).eval (atP ζ E σ)) ((Scale.O dep s (V := ι → ZMod (p ^ n))).eval (atP ζ E σ))
end Mod

end AbcNumberFields.G
