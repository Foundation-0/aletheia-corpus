# Door 1 source appendix

The first file is the MIT challenge snapshot. Further excerpts come from individual gln modules checked against the local Git tree inventories. Line numbers start at 1 and include both endpoints. Source placeholders are preserved. This appendix is evidence, separate from the toy proofs.

## raw/mit_gln_challenge.lean

SHA-256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`

### L10215–10228

```lean
structure Lin where
  M : Type
  [group : AddCommGroup M]
  IsSub : ∀ {ι : Type}, AddSubgroup (ι → M) → Prop
  top {ι : Type} [Finite ι] : IsSub (⊤ : AddSubgroup (ι → M))
  inf {ι : Type} [Finite ι] {X Y : AddSubgroup (ι → M)} : IsSub X → IsSub Y → IsSub (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (ι → M)} : IsSub X → IsSub (X.map f.app)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : AddSubgroup (κ → M)} : IsSub X → IsSub (X.comap f.app)

attribute [instance] Lin.group

structure Lin.Sub (L : Lin) (ι : Type) where
  group : AddSubgroup (ι → L.M)
  isSub : L.IsSub group
```

### L10285–10298

```lean
def prod (X : L.Sub ι) (Y : L.Sub κ) : L.Sub (ι ⊕ κ) := X.comap .fst ⊓ Y.comap .snd

def pi (X : α → L.Sub ι) : L.Sub (α × ι) := inter fun a => (X a).comap (.pull (a, ·))

def sigma {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) : L.Sub (Σ a, ι a) :=
  inter fun a => (X a).comap (.pull (⟨a, ·⟩))

def left (κ : Type) [Finite κ] (X : L.Sub ι) : L.Sub (ι × κ) := inter fun k => X.comap (.pull (·, k))

def right (ι : Type) [Finite ι] (Y : L.Sub κ) : L.Sub (ι × κ) := pi fun _ => Y

def pow (ι : Type) [Finite ι] (Q : L.Sub Unit) : L.Sub ι := inter fun i => Q.comap (.pull fun _ => i)

def tens (X : L.Sub ι) (Y : L.Sub κ) : L.Sub (ι × κ) := X.left κ ⊓ Y.right ι
```

### L10329–10335

```lean
class RankLattice (α : Type*) [Lattice α] [OrderBot α] where
  rk : α → ℝ
  rk_bot : rk ⊥ = 0
  rk_sup_add_inf (a b : α) : rk (a ⊔ b) + rk (a ⊓ b) = rk a + rk b
  rk_strictMono : StrictMono rk

export RankLattice (rk rk_bot rk_sup_add_inf rk_strictMono)
```

### L10347–10359

```lean
def exc (a b : α) : ℝ := rk (a ⊔ b) - rk b

@[simp] theorem exc_nonneg (a b : α) : 0 ≤ exc a b := sorry

@[simp] theorem excess_self₃ (a : α) : exc a a = 0 := sorry

@[simp] theorem excess_eq_zero₂ : exc a b = 0 ↔ a ≤ b := sorry

theorem excess_triangle₄ (a b c : α) : exc a c ≤ exc a b + exc b c := sorry

instance (priority := 50) RankLattice.metric : MetricSpace α where
  dist a b := exc a b + exc b a
  dist_self := by simp
```

### L10387–10391

```lean
class Ranked (L : Lin) where
  rank {ι : Type} : L.Sub ι → ℝ
  rank_top : rank (⊤ : L.Sub Unit) = 1
  rank_exact {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : rank (X ⊓ ker f) + rank (X.map f) = rank X
  rank_strictMono {ι : Type} [Finite ι] : StrictMono (rank (ι := ι))
```

### L10397–10408

```lean
theorem rank_bot : rank (⊥ : L.Sub ι) = 0 := sorry

theorem rank_map {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} (h : ∀ x ∈ X, f.app x = 0 → x = 0) (e : X.map f = Y) :
    rank Y = rank X := sorry

theorem rank_prod (X : L.Sub ι) (Y : L.Sub κ) : rank (X.prod Y) = rank X + rank Y := sorry

instance instRankLatticeSub : RankLattice (L.Sub ι) where
  rk := rank
  rk_bot := rank_bot
  rk_strictMono := rank_strictMono
  rk_sup_add_inf X Y := by
```

### L10422–10423

```lean
class Complete (L : Lin) [Ranked L] : Prop where
  complete {ι : Type} [Finite ι] : CompleteSpace (L.Sub ι)
```

### L10443–10448

```lean
structure Class (L : Lin) where
  Mem : ∀ {ι : Type} [Finite ι], L.Sub ι → Prop
  top {ι : Type} [Finite ι] : Mem (⊤ : L.Sub ι)
  inf {ι : Type} [Finite ι] {X Y : L.Sub ι} : Mem X → Mem Y → Mem (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} : Mem X → Mem (X.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub κ} : Mem X → Mem (X.comap f)
```

### L10479–10483

```lean
structure Lax (L L' : Lin) where
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι
  map_top {ι : Type} [Finite ι] : toFun (⊤ : L.Sub ι) = ⊤
  map_bot {ι : Type} [Finite ι] : toFun (⊥ : L.Sub ι) = ⊥
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} : X ≤ Y.comap f → toFun X ≤ (toFun Y).comap f
```

### L10501–10503

```lean
structure Hom (L L' : Lin) extends Lax L L' where
  map_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : toFun (X.map f) = (toFun X).map f
  map_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ) : toFun (X.comap f) = (toFun X).comap f
```

### L10528–10529

```lean
structure Emb (L L' : Lin) [Ranked L] [Ranked L'] extends Hom L L' where
  rk_eq {ι : Type} [Finite ι] (X : L.Sub ι) : rk (toFun X) = rk X
```

### L10565–10663

```lean
def Site : Type := ℝ

instance instDecidableEqSite : DecidableEq Site := Classical.decEq _

class Sited (L : Lin) extends Ranked L where
  perm : Equiv.Perm Site → Emb L L
  perm_one {ι : Type} [Finite ι] (X : L.Sub ι) : perm 1 X = X
  perm_mul {ι : Type} [Finite ι] (g h) (X : L.Sub ι) : perm (g * h) X = perm g (perm h X)
  exists_fixed {ι : Type} [Finite ι] (X : L.Sub ι) : ∃ S : Set Site, S.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ S, g s = s) → perm g X = X

export Sited (perm perm_one perm_mul)

attribute [simp] perm_one

def On [Sited L] (S : Set Site) : Class L where
  Mem X := ∃ T ⊆ S, T.Countable ∧ ∀ g : Equiv.Perm Site, (∀ s ∈ T, g s = s) → perm g X = X
  top := ⟨∅, by simp⟩
  inf := fun ⟨T, h, c, e⟩ ⟨T', h', c', e'⟩ => ⟨T ∪ T', Set.union_subset h h', c.union c', fun g hg => by
    rw [Hom.map_inf, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩
  map := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_map, e g hg]⟩
  comap := fun ⟨T, h, c, e⟩ => ⟨T, h, c, fun g hg => by rw [Hom.map_comap, e g hg]⟩

class Tensor (L : Lin) extends Sited L where
  rk_tens {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} : On S X → On Sᶜ Y → rk (X.tens Y) = rk X * rk Y

structure Divisors where
  P : Type
  group : Submodule ℝ (P → ℝ)
  sup_mem {D E : P → ℝ} : D ∈ group → E ∈ group → D ⊔ E ∈ group
  degree : group →ₗ[ℝ] ℝ
  degree_nonneg (D : group) : 0 ≤ D → 0 ≤ degree D

instance instLatticeSubtypeForallPRealMemSubmoduleGroup (𝒟 : Divisors) : Lattice 𝒟.group :=
  Subtype.lattice (fun _ _ => 𝒟.sup_mem) fun D E h h' => by simpa [neg_sup] using neg_mem (𝒟.sup_mem (neg_mem h) (neg_mem h'))

def Mat.Integral {T : Type} [LE T] (f : Mat ι κ) (D : ι → T) (E : κ → T) : Prop :=
  ∀ k (x : ι → ℤ), (∀ i, D i ≤ E k → x i = 0) → f.app x k = 0

class Degrees (L : Lin) [Ranked L] where
  divisors : Divisors
  Bdl : Class L
  ht {ι : Type} [Finite ι] : L.Sub ι → ℝ
  vol {ι : Type} [Finite ι] (D : ι → divisors.group) (X : L.Sub ι) : ℝ
  dense {ι : Type} [Finite ι] : Dense {X : L.Sub ι | Bdl X}
  closed {ι : Type} [Finite ι] (c : ℝ) : IsClosed {X : L.Sub ι | Bdl X ∧ ht X ≤ c}
  ht_nonneg {ι : Type} [Finite ι] {X : L.Sub ι} : Bdl X → 0 ≤ ht X
  ht_top {ι : Type} [Finite ι] : ht (⊤ : L.Sub ι) = 0
  ht_prod {ι κ : Type} [Finite ι] [Finite κ] {X : L.Sub ι} {Y : L.Sub κ} : Bdl X → Bdl Y → ht (X.prod Y) = ht X + ht Y
  continuous_vol {ι : Type} [Finite ι] (D : ι → divisors.group) : Continuous (vol D)
  vol_zero {ι : Type} [Finite ι] (X : L.Sub ι) : vol (fun _ => 0) X = 0
  vol_bot {ι : Type} [Finite ι] (D : ι → divisors.group) : vol D (⊥ : L.Sub ι) = 0
  vol_add {ι : Type} [Finite ι] (D E) (X : L.Sub ι) : vol (fun i => D i + E) X = vol D X + rk X * divisors.degree E
  vol_prod {ι κ : Type} [Finite ι] [Finite κ] (D E) (X : L.Sub ι) (Y : L.Sub κ) : vol (Sum.elim D E) (X.prod Y) = vol D X + vol E Y
  vol_diagonal (D E : divisors.group) :
    vol (Sum.elim (fun _ => D) fun _ => E) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = divisors.degree (D ⊓ E)
  exact {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {D E} {X : L.Sub ι} : f.Integral D E → Bdl X →
    vol D X - ht X ≤ (vol D (X ⊓ ker f) - ht (X ⊓ ker f)) + (vol E (X.map f) - ht (X.map f))

export Degrees (Bdl ht vol)

section

variable [Ranked L] [Degrees L]

abbrev Lin.Div (L : Lin) [Ranked L] [Degrees L] : Type := (Degrees.divisors L).group

def ddeg : L.Div →ₗ[ℝ] ℝ := (Degrees.divisors L).degree

def deg (D : ι → L.Div) (X : L.Sub ι) : ℝ := vol D X - ht X

def SlopesLe (D : ι → L.Div) (Y' Y : L.Sub ι) (a : ℝ) : Prop :=
  ∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X - deg D Y' ≤ a * (rk X - rk Y')

def lenAt (V : L.Div) (f : Mat ι κ) (X : L.Sub ι) : ℝ := -vol (Sum.elim (fun _ => 0) fun _ => -V) (X.map (.pair (1 : Mat ι ι) f))

def distAt (V : L.Div) (X Y : L.Sub ι) : ℝ := 2 * lenAt V (.fst + .snd) (X.prod Y) / ddeg V - rk X - rk Y

end

structure IsPacking (Φ : L.Sub (ι ⊕ Unit)) : Prop where
  source : ∃ Q : L.Sub Unit, Φ.map .fst = Q.pow ι
  target : Φ.map .snd = ⊤
  functional : Φ ⊓ ker .fst = ⊥
  injective : Φ ⊓ ker .snd = ⊥

class Invariant (L : Lin) [Sited L] [Degrees L] : Prop where
  bdl_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bdl X → Bdl (perm g X)
  ht_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : Bdl X → ht (perm g X) = ht X
  vol_perm {ι : Type} [Finite ι] (g D) (X : L.Sub ι) : vol D (perm g X) = vol D X

class World (L : Lin) extends Tensor L, Complete L, Degrees L, Invariant L where
  exists_packing (ι : Type) [Finite ι] [Nonempty ι] : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Bdl Φ ∧ ht Φ = 0
  deg_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} :
    On S X → On Sᶜ Y → Bdl X → Bdl Y → deg (fun p => D p.1 + E p.2) (X.tens Y) = rk Y * deg D X + rk X * deg E Y
  slopes_tens {ι κ : Type} [Finite ι] [Finite κ] (D : ι → L.Div) (E : κ → L.Div) {S : Set Site} {X' X : L.Sub ι} {Y' Y : L.Sub κ} :
    On S X' → On S X → On Sᶜ Y' → On Sᶜ Y → Bdl X' → Bdl X → Bdl Y' → Bdl Y → X' ≤ X → Y' ≤ Y →
      let F (p : ι × κ) := D p.1 + E p.2
      deg F (X'.tens Y ⊔ X.tens Y') = deg F (X'.tens Y) + deg F (X.tens Y') - deg F (X'.tens Y') ∧
        ∀ a b, SlopesLe D X' X a → SlopesLe E Y' Y b → SlopesLe F (X'.tens Y ⊔ X.tens Y') (X.tens Y) (a + b)
```

### L11768–11787

```lean
structure Theta (L : Lin) [World L] where
  primes : PrimeDivisors L Nat.Primes
  A : ℝ → L.Sub Unit
  uniformContinuous : UniformContinuous A
  ht_le : ∃ C, ∀ t, Bdl (A t) ∧ ht (A t) ≤ C * Real.exp t
  congruent : ∃ C, ∀ h > 0, ∀ᶠ p : Nat.Primes in cofinite, ∀ t, ∀ j ≥ (1 : ℕ),
    distAt ((h * Real.exp t * Real.log p) • primes.div p) (A (t + j * Real.log p)) (A t) ≤ C * h
  exists_ne : ∃ s t, A s ≠ A t

def Theta.field (Θ : Theta L) : SubField L := fieldOf Θ.A

structure Above (Θ : Theta L) (Z : Flow) where
  field : SubField L
  act : Acts Z field
  le : Θ.field ≤ field
  act_theta (u t) : act u (Θ.A t) = Θ.A (t + Z.pos u)

structure Cover (Θ : Theta L) (Z : Flow) extends Above Θ Z where
  faithful (g) : Z.pos g = 0 → (∀ (ι : Type) [Finite ι] (X : L.Sub ι), field X → act g X = X) → g = 1
  fixed {ι : Type} [Finite ι] {X : L.Sub ι} : field X → (∀ g, Z.pos g = 0 → act g X = X) → Θ.field X
```

### L12270–12277

```lean
structure PPoint (C P : Class L) (F : Lin) [Sited F] where
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → F.Sub ι
  le : C ≤ P
  rk_eq {ι : Type} [Finite ι] {X : L.Sub ι} : P X → rk (toFun X) = rk X
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} :
    P X → P Y → X ≤ Y.comap f → toFun X ≤ (toFun Y).comap f
  map_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : P X → toFun (perm g X) = perm g (toFun X)
  map_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : C X → toFun (X.map f) = (toFun X).map f
```

### L13673–13692

```lean
namespace Maass.Legs

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology
variable {L Ω Ω' : Lin} [World L] [Tensor Ω] [Tensor Ω'] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι : Type} [Finite ι] {u : Z} {ℓ : ℝ}

abbrev CoverPoint (N : Cover Θ Z) (Ω : Lin) [Tensor Ω] := GaussianFoundations.PPoint Neutral N.field.toClass Ω

namespace CoverPoint

variable (x : CoverPoint N Ω)

def periods : Subgroup Z where
  carrier := {u | ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → x (N.act u X) = x X}
  one_mem' _ _ _ m := by rw [N.act.one_apply m]
  mul_mem' h h' _ _ X m := by rw [N.act.mul_apply _ _ m, h' _ _ (N.act.mem _ m), h _ _ m]
  inv_mem' {u} h _ _ X m := by rw [← h _ _ (N.act.mem u⁻¹ m), N.act.apply_apply _ _ m, inv_mul_cancel, N.act.one_apply m]

end CoverPoint

end Maass.Legs
```

### L13707–13711

```lean
def IsAbsolute (N : Cover Θ Z) : Prop := IsClosure Θ.field N.field

structure IsFrobenius (N : Cover Θ Z) (p : Nat.Primes) (z : Z) : Prop where
  pos : Z.pos z = Real.log p
  point : ∃ (Ω : Lin) (_ : Tensor Ω) (x : CoverPoint N Ω), z ∈ x.periods ∧ Z.HasLength x.periods (Real.log p)
```

### L14047–14061

```lean
namespace Maass.Legs

open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter Topology NumberField MeasureTheory
open GaussianFoundations.Ideles (Place pnorm)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {𝔭 𝔮 : Place F}

theorem exists_pnorm_eq_pow (h : (p.1 : 𝓞 F) ∈ 𝔭.asIdeal) : ∃ f, 0 < f ∧ f ≤ Module.finrank ℚ F ∧ pnorm 𝔭 = p.1 ^ f := sorry

variable (F p) in
def primesAbove : Finset (Place F) := Set.Finite.toFinset (s := {𝔭 | (p.1 : 𝓞 F) ∈ 𝔭.asIdeal}) <|
  (Ideles.finite_pnorm_le F (p.1 ^ Module.finrank ℚ F : ℕ)).subset fun _ h =>
    let ⟨_, _, l, e⟩ := exists_pnorm_eq_pow h; (Nat.cast_le (α := ℝ)).2 (e.trans_le (Nat.pow_le_pow_right p.2.pos l))

end Maass.Legs
```

### L14081–14111

```lean
variable (E) in
abbrev IdeleClasses := Ideles.Class E ⧸ Ideles.U E 1

noncomputable def primeDegree (𝔭 : Place E) : ℕ := ArithmeticFunction.cardFactors (pnorm 𝔭)

variable (N E) in
structure Labels where
  group : Subgroup Z
  isOpen : IsOpen (group : Set Z)
  index : group.index = Module.finrank ℚ E
  cls : group →ₜ* IdeleClasses E
  cycles : ∀ᶠ p in cofinite, ∀ θ, IsFrobenius N p θ → ∃ g : primesAbove E p → Z,
    Function.Bijective (fun x : Σ 𝔭 : primesAbove E p, Fin (primeDegree 𝔭.1) => (↑(θ ^ x.2.1 * g x.1) : Z ⧸ group)) ∧
      ∀ 𝔭, ∃ u : group, u = (g 𝔭)⁻¹ * θ ^ primeDegree 𝔭.1 * g 𝔭 ∧ cls u = primeClass 𝔭.1

namespace Labels

variable (Λ : Labels N E)

structure IsFrob (𝔭 : Place E) (u : Λ.group) : Prop where
  cls : Λ.cls u = primeClass 𝔭
  power : ∃ p θ, 𝔭 ∈ primesAbove E p ∧ IsFrobenius N p θ ∧ u = θ ^ primeDegree 𝔭

def Represents (α : Place E → Multiset ℂ) : Prop := ∃ (d : ℕ) (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin d) ℂ),
  ∀ᶠ 𝔭 in cofinite, ∀ u, Λ.IsFrob 𝔭 u → (ρ u).1.charpoly.roots = α 𝔭

end Labels

def Represents (Θ : Integers.Theta L) (α : Place E → Multiset ℂ) : Prop := ∃ (Z : Flow) (N : Cover Θ Z) (Λ : Labels N E), Λ.Represents α

end LanglandsGroupTheory
```

### L27608–27636

```lean
@[ext] structure AlgebraicPrime where
  p : ℕ
  abs : AbsoluteValue Qbar ℝ
  spec : (p = 0 ∧ ∃ σ : Qbar →+* ℂ, ∀ x, abs x = ‖σ x‖) ∨
    ∃ (_ : Fact p.Prime) (σ : Qbar →+* ℂ_[p]), ∀ x, abs x = ‖σ x‖

instance instMeasurableSpaceGalQ : MeasurableSpace GalQ := borel _

instance instBorelSpaceGalQ : BorelSpace GalQ := sorry

def haar : Measure GalQ := Measure.haarMeasure ⊤

def countPrimes : Measure ℕ := Measure.count.restrict {p | p = 0 ∨ p.Prime}

namespace AlgebraicPrime

instance instSMulGalQ : SMul GalQ AlgebraicPrime where
  smul g v := ⟨v.p, v.abs.comp (f := (g.symm : Qbar →+* Qbar)) g.symm.injective, v.spec.imp
    (fun ⟨h, σ, e⟩ => ⟨h, σ.comp g.symm, fun _ => e _⟩) fun ⟨h, σ, e⟩ => ⟨h, σ.comp g.symm, fun _ => e _⟩⟩

theorem exists_over (p : ℕ) : ∃ v : AlgebraicPrime, v.p = if p.Prime then p else 0 := sorry

def base (p : ℕ) : AlgebraicPrime := (exists_over p).choose

def IsFrob (v : AlgebraicPrime) (σ : GalQ) : Prop := v.p.Prime ∧ ∀ x : Qbar, IsIntegral ℤ x → v.abs (σ x - x ^ v.p) < 1

def IsInertia (v : AlgebraicPrime) (σ : GalQ) : Prop := v.p.Prime ∧ ∀ x : Qbar, IsIntegral ℤ x → v.abs (σ x - x) < 1

def frob (v : AlgebraicPrime) : GalQ := Classical.epsilon v.IsFrob
```

### L27732–27761

```lean
structure Index where
  carrier : Type
  𝒰 : Ultrafilter carrier
  U : carrier → ℝ
  one_le (i) : 1 ≤ U i
  tendsto : Tendsto U 𝒰 atTop

namespace Index

instance instCoeSortType : CoeSort Index Type := ⟨carrier⟩

variable (I : Index)

def lim (f : I → ℝ) : ℝ := limUnder I.𝒰 f

def SizeLE (m : I → ℝ) (a : ℝ) : Prop := ∀ b > a, ∀ᶠ i in I.𝒰, |m i| ≤ Real.exp (b * I.U i)

abbrev Negligible (m : I → ℝ) : Prop := I.SizeLE m 0

def Moderate (m : I → ℝ) : Prop := ∃ a, I.SizeLE m a

structure HasSize (m : I → ℝ) (a : ℝ) : Prop where
  pos : ∀ᶠ i in I.𝒰, 0 < m i
  tendsto : Tendsto (fun i => Real.log (m i) / I.U i) I.𝒰 (𝓝 a)

def Poly (m : I → ℝ) : Prop := ∃ k : ℕ, ∀ᶠ i in I.𝒰, |m i| ≤ I.U i ^ k

def Modulus (n : I → ℕ) : Prop := ∃ C : ℝ, ∀ᶠ i in I.𝒰, (n i : ℝ) ≤ C * I.U i

def Sample (Ω : I → Type) : Prop := I.Moderate fun i => Nat.card (Ω i)
```

### L27835–27930

```lean
def ent (q : Setoid Ω) : ℝ := (∑ᶠ x, Real.log (Nat.card Ω / Nat.card {y // q x y})) / Nat.card Ω

def IsChart (q : ι → Setoid Ω) : Prop := Function.Bijective fun x k => Quotient.mk (q k) x

def IsEquipartitionReading₂ (q : Setoid Ω) : Prop := ∀ x x', Nat.card {y // q x y} = Nat.card {y // q x' y}

def complete (q : Setoid Ω) : Fin 2 → Setoid Ω := ![q, Classical.epsilon fun r => IsChart ![q, r]]

def gauss [Fintype ι] (q : ι → Setoid Ω) : Measure (ι → ℝ) := .pi fun k => gaussianReal 0 (ent (q k)).toNNReal

end

structure Spaces where
  L : Type → Type
  [rankLat : ∀ Ω, CompleteLattice (L Ω)]
  [rankLatRk : ∀ Ω, GaussianFoundations.RankLattice (L Ω)]
  [rankLatCs : ∀ Ω, CompleteSpace (L Ω)]
  map {Ω Ω' : Type} : Ω ≃ Ω' → L Ω → L Ω'
  inl {Ω : Type} (Ω' : Type) : L Ω → L (Ω × Ω')
  chart {Ω ι : Type} : (ι → Setoid Ω) → (ι → ℝ) → GaussianFoundations.Flag (L Ω)

attribute [instance] Spaces.rankLat Spaces.rankLatRk Spaces.rankLatCs

namespace Spaces

variable (S : Spaces) {Ω Ω' : Type}

abbrev Flag (Ω : Type) := GaussianFoundations.Flag (S.L Ω)

def inr (Ω) (X : S.L Ω') : S.L (Ω × Ω') := S.map (.prodComm _ _) (S.inl Ω X)

def move (e : Ω ≃ Ω') (y : S.Flag Ω) : S.Flag Ω' := flagImage₂ (S.map e) y

def oplus (y : S.Flag Ω) (y' : S.Flag Ω') : S.Flag (Ω × Ω') := (flagImage₂ (S.inl Ω') y + flagImage₂ (S.inr Ω) y')

def read (q : Setoid Ω) : S.Flag Ω := S.chart (complete q) ![1, 0]

def whole (Ω : Type) (b : ℝ) : S.Flag Ω := S.chart (fun _ : Unit => ⊥) fun _ => b

def Exact : Prop := ∀ {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (X : S.L Ω) (Y : S.L Ω'),
  GaussianFoundations.rk (S.inl Ω' X ⊓ S.inr Ω Y) = GaussianFoundations.rk X * GaussianFoundations.rk Y

end Spaces

structure System extends Spaces where
  total_eq (Ω) : GaussianFoundations.rk (⊤ : L Ω) = 1
  exists_map {Ω Ω'} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') : ∃ g : GaussianFoundations.Flag.Map (L Ω) (L Ω'), g.IsEmb ∧ ⇑g = map e
  map_refl {Ω} [Finite Ω] [Nonempty Ω] (X : L Ω) : map (.refl Ω) X = X
  map_trans {Ω Ω' Ω''} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') (f : Ω' ≃ Ω'') (X) : map (e.trans f) X = map f (map e X)
  exists_inl (Ω Ω') [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] : ∃ g : GaussianFoundations.Flag.Map (L Ω) (L (Ω × Ω')), g.IsEmb ∧ ⇑g = inl Ω'
  map_inl {Ω Ω' Γ Γ'} [Finite Ω] [Nonempty Ω] [Finite Γ] [Nonempty Γ] (e : Ω ≃ Ω') (f : Γ ≃ Γ') (X) :
    map (e.prodCongr f) (inl Γ X) = inl Γ' (map e X)
  assoc {Ω Ω' Ω''} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ω''] [Nonempty Ω''] (X : L Ω) :
    map (.prodAssoc Ω Ω' Ω'') (inl Ω'' (inl Ω' X)) = inl (Ω' × Ω'') X
  unit {Ω} [Finite Ω] [Nonempty Ω] (X : L Ω) : map (.prodPUnit Ω) (inl Unit X) = X
  events {Ω ι} [Finite Ω] [Nonempty Ω] [Fintype ι] {q : ι → Setoid Ω} : IsChart q →
    ∃ ev : Set (ι → ℝ) → L Ω, (∀ A, MeasurableSet A → GaussianFoundations.rk (ev A) = (gauss q).real A) ∧
      (∀ A B, MeasurableSet A → MeasurableSet B → ev (A ∪ B) = ev A ⊔ ev B ∧ ev (A ∩ B) = ev A ⊓ ev B) ∧
      ∀ c t, (chart q c) t = ev {g | t ≤ c ⬝ᵥ g}
  chart_congr {Ω ι ι'} [Finite Ω] [Nonempty Ω] [Finite ι] [Finite ι'] {q : ι → Setoid Ω} {q' : ι' → Setoid Ω} {c c'} :
    IsChart q → IsChart q' → (∀ (t : ℝ) x y, (∀ k, t ≤ c k → q k x y) ↔ ∀ k, t ≤ c' k → q' k x y) →
    chart q c = chart q' c'
  dist_read {Ω} [Finite Ω] [Nonempty Ω] {q q' : Setoid Ω} : IsEquipartitionReading₂ q → IsEquipartitionReading₂ q' →
    dist (toSpaces.read q) (toSpaces.read q') ≤ 10000 * √(2 * ent (q ⊓ q') - ent q - ent q')
  move_chart {Ω Ω' ι} [Finite Ω] [Nonempty Ω] [Finite ι] (e : Ω ≃ Ω') {q : ι → Setoid Ω} (c) : IsChart q →
    toSpaces.move e (chart q c) = chart (fun k => (q k).comap e.symm) c
  oplus_chart {Ω Ω' ι ι'} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite ι] [Finite ι']
      {q : ι → Setoid Ω} {q' : ι' → Setoid Ω'} (c c') : IsChart q → IsChart q' →
    toSpaces.oplus (chart q c) (chart q' c') =
      chart (Sum.elim (fun k => (q k).comap Prod.fst) fun k => (q' k).comap Prod.snd) (Sum.elim c c')

structure System.Hom (S T : System) where
  sub {Ω : Type} : S.L Ω → T.L Ω
  exists_sub (Ω) [Finite Ω] [Nonempty Ω] : ∃ g : GaussianFoundations.Flag.Map (S.L Ω) (T.L Ω), g.IsSpec ∧ ⇑g = sub
  sub_map {Ω Ω'} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') (X) : sub (S.map e X) = T.map e (sub X)
  sub_inl {Ω Ω'} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (X : S.L Ω) : sub (S.inl Ω' X) = T.inl Ω' (sub X)
  indep {Ω Ω'} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (X : S.L Ω) (Y : T.L Ω') :
    GaussianFoundations.rk (T.inl Ω' (sub X) ⊓ T.inr Ω Y) = GaussianFoundations.rk X * GaussianFoundations.rk Y
  push_chart {Ω ι} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} (c) : IsChart q →
    flagImage₂ sub (S.chart q c) = T.chart q c

def System.Hom.flag {S T : System} {Ω : Type} (f : S.Hom T) (y : S.Flag Ω) : T.Flag Ω := flagImage₂ f.sub y

def System.Hom.id {S : System} (h : S.Exact) : S.Hom S :=
  ⟨fun X => X, fun _ _ _ => ⟨.id, GaussianFoundations.Flag.Map.IsEmb.id.toIsSpec, rfl⟩, fun _ _ => rfl, fun _ => rfl, h,
    fun _ _ => FiniteCoverTheory.Flags.push_id _⟩

inductive Formula (α : Type*)
  | var (a : α)
  | inf (p q : Formula α)
  | sup (p q : Formula α)

def Formula.eval {α L : Type*} [Lattice L] (f : α → L) : Formula α → L
  | var a => f a
  | inf p q => p.eval f ⊓ q.eval f
  | sup p q => p.eval f ⊔ q.eval f
```

### L27960–28045

```lean
structure Preworld extends System where
  ht {Ω : Type} : L Ω → ℝ≥0∞
  Place : Type 1
  [measureSpace : MeasureSpace Place]
  char : Place → ℕ
  anchor : Place → GalQ
  R : Place → ℝ → System
  red (ω : Place) (Δ : ℝ) : toSystem.Hom (R ω Δ)
  hn {Ω : Type} : (AlgebraicPrime → GaussianFoundations.Flag (L Ω)) → GaussianFoundations.Flag (L Ω)

attribute [instance] Preworld.measureSpace

namespace Preworld

variable (W : Preworld) {Ω : Type}

def pri (ω : W.Place) : AlgebraicPrime := W.anchor ω • AlgebraicPrime.base (W.char ω)

def frob (ω : W.Place) : GalQ := W.anchor ω * (AlgebraicPrime.base (W.char ω)).frob * (W.anchor ω)⁻¹

def height (y : W.Flag Ω) : ℝ≥0∞ := ∫⁻ t, W.ht (y t)

def meet (ω : W.Place) (Δ : ℝ) (X Y : W.L Ω) : ℝ := GaussianFoundations.rk ((W.red ω Δ).sub X ⊓ (W.red ω Δ).sub Y)

def above (p : ℕ) : Measure W.Place := volume.restrict {ω | W.char ω = p}

end Preworld

structure HeightedPlaceSystem extends Preworld where
  ht_bot (Ω : Type) [Finite Ω] [Nonempty Ω] : ht (⊥ : L Ω) = 0
  ht_top (Ω : Type) [Finite Ω] [Nonempty Ω] : ht (⊤ : L Ω) = 0
  ht_submod {Ω : Type} [Finite Ω] [Nonempty Ω] (X Y : L Ω) : ht (X ⊓ Y) + ht (X ⊔ Y) ≤ ht X + ht Y
  height_lowerSemicontinuous (Ω : Type) [Finite Ω] [Nonempty Ω] : LowerSemicontinuous (ht : L Ω → _)
  ht_dense (Ω : Type) [Finite Ω] [Nonempty Ω] : Dense {X : L Ω | ht X ≠ ∞}
  ht_map {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') (X : L Ω) : ht (map e X) = ht X
  ht_inl {Ω : Type} (Ω' : Type) [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (X : L Ω) : ht (inl Ω' X) = ht X
  ht_chart {Ω ι : Type} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} (c : ι → ℝ) (t : ℝ) : IsChart q →
    ht (Ω := Ω) ((chart q c) t) = 0
  law : MeasurePreserving (fun ω => (char ω, anchor ω)) volume (countPrimes.prod haar)
  char_spec (ω : Place) : char ω = 0 ∨ (char ω).Prime
  measurable_meet {Ω : Type} [Finite Ω] [Nonempty Ω] (X Y : L Ω) :
    Measurable fun x : Place × ℝ => toPreworld.meet x.1 x.2 X Y
  antitone_meet {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : Place) (X Y : L Ω) : Antitone fun Δ => toPreworld.meet ω Δ X Y
  tendsto_meet {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : Place) (X Y : L Ω) {Δ : ℝ} : Δ ≤ 0 →
    Tendsto (fun Δ => toPreworld.meet ω Δ X Y) (𝓝[>] 0) (𝓝 (toPreworld.meet ω Δ X Y))
  meet_neutral {Ω : Type} [Finite Ω] [Nonempty Ω] (ω : Place) (Δ : ℝ) {X Y : L Ω} : ht X = 0 → ht Y = 0 →
    toPreworld.meet ω Δ X Y = GaussianFoundations.rk (X ⊓ Y)
  liouville {Ω : Type} [Finite Ω] [Nonempty Ω] (X Y : L Ω) {Δ : Place → ℝ} : Measurable Δ →
    ∫⁻ ω, .ofReal (Δ ω * (toPreworld.meet ω (Δ ω) X Y - GaussianFoundations.rk (X ⊓ Y))) ≤ ht X + ht Y
  exact : toSpaces.Exact
  exact_zero (ω : Place) {Δ : ℝ} : Δ ≤ 0 → (R ω Δ).Exact
  exact_limit {I : Type} (𝒰 : Ultrafilter I) (ω : I → Place) (Δ : I → ℝ) {Ω Ω' : I → Type}
      [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)]
      (p : Formula (∀ i, L (Ω i))) (q : Formula (∀ i, L (Ω' i))) : ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in 𝒰,
    let X := p.eval fun X => (red (ω i) (c * Δ i)).sub (X i)
    let Y := q.eval fun Y => (red (ω i) (c * Δ i)).sub (Y i)
    |GaussianFoundations.rk ((R (ω i) (c * Δ i)).inl (Ω' i) X ⊓ (R (ω i) (c * Δ i)).inr (Ω i) Y) - GaussianFoundations.rk X * GaussianFoundations.rk Y| ≤ ε
  harderNarasimhan_move {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} : AlgebraicPrime.Simple C →
    hn (fun v => toSpaces.move e (C v)) = toSpaces.move e (hn C)
  harderNarasimhan_mono {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} : AlgebraicPrime.Simple C → AlgebraicPrime.Simple C' →
    (∀ v, C v ≤ C' v) → hn C ≤ hn C'
  length_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} : AlgebraicPrime.Simple C → GaussianFoundations.Flag.mean (hn C) = ∫ v, GaussianFoundations.Flag.mean (C v)
  harderNarasimhan_shift {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} {c : AlgebraicPrime → ℝ} : AlgebraicPrime.Simple C → AlgebraicPrime.Simple c →
    hn (fun v => GaussianFoundations.Flag.shift (C v) (c v)) = GaussianFoundations.Flag.shift (hn C) (∫ v, c v)
  harderNarasimhan_oplus {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} {C' : AlgebraicPrime → GaussianFoundations.Flag (L Ω')} :
    AlgebraicPrime.Simple C → AlgebraicPrime.Simple C' → hn (fun v => toSpaces.oplus (C v) (C' v)) = toSpaces.oplus (hn C) (hn C')
  harderNarasimhan_chart {Ω ι : Type} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} {c : AlgebraicPrime → ι → ℝ} : IsChart q →
    AlgebraicPrime.Simple c → hn (fun v => chart q (c v)) = chart q fun k => ∫ v, c v k
  le_pair_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} (z : GaussianFoundations.Flag (L Ω)) : AlgebraicPrime.Simple C →
    ENNReal.ofReal ((∫ v, GaussianFoundations.Flag.pair (C v) z) - GaussianFoundations.Flag.pair (hn C) z) ≤ toPreworld.height z
  height_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} {b : AlgebraicPrime → ℝ} : AlgebraicPrime.Simple C → AlgebraicPrime.Simple b →
    (∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) → toPreworld.height (hn C) ≤ .ofReal (4 * (∫ v, b v) ^ 2)
  distOne_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} {b : AlgebraicPrime → ℝ} : AlgebraicPrime.Simple C → AlgebraicPrime.Simple C' →
    AlgebraicPrime.Simple b → (∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) → (∀ v, (C' v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) →
    dist₁ (hn C) (hn C') ≤ 100 * √((∫ v, b v) * ∫ ω,
      let v := toPreworld.pri ω; dist₁ ((red ω (2 * b v)).flag (C v)) ((red ω (2 * b v)).flag (C' v)))
  size_harderNarasimhan {Ω : Type} [Finite Ω] [Nonempty Ω] {C C' : AlgebraicPrime → GaussianFoundations.Flag (L Ω)} {b : AlgebraicPrime → ℝ} {n : ℕ} {P : ℕ → L Ω} :
    AlgebraicPrime.Simple C → AlgebraicPrime.Simple C' → AlgebraicPrime.Simple b → (∀ v, (C v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) → (∀ v, (C' v ∈ Set.Icc (GaussianFoundations.Flag.const (-b v)) (GaussianFoundations.Flag.const (b v)))) →
    (∀ k < n, ht (P k) = 0) → (Finset.range n).sup P = ⊤ → ∑ k ∈ .range n, GaussianFoundations.rk (P k) = 1 →
    (∀ v t (X : L Ω), X = (C' v) t → ht X = 0 ∧ ∑ k ∈ .range n, GaussianFoundations.rk (X ⊓ P k) = GaussianFoundations.rk X) →
    ‖hn C‖ ^ 2 ≤ ‖hn C'‖ ^ 2 + 1000 * (∫ v, b v) * √((∫ v, b v) * ∫ ω,
      let v := toPreworld.pri ω; let r := red ω (2 * b v)
      gradedFlagDist n (fun k => r.sub ((Finset.range k).sup P)) (r.flag (C v)) (r.flag (C' v)))
  measurable_len {Ω : Type} [Finite Ω] [Nonempty Ω] (p : Formula (L Ω)) (Δ : ℝ) :
    Measurable fun ω => GaussianFoundations.rk (p.eval (red ω Δ).sub)

```

### L28063–28192

```lean
@[simps] def shear {X X' : Type} [AddCommGroup X] [AddCommGroup X'] (f : X →+ X') : X × X' ≃ X × X' where
  toFun x := (x.1, x.2 + f x.1)
  invFun x := (x.1, x.2 - f x.1)
  left_inv _ := by simp
  right_inv _ := by simp

namespace Spaces

variable (S : Spaces) {X X' : Type} [AddCommGroup X] [AddCommGroup X']

def quot (D : AddSubgroup X) : S.Flag X := S.read (QuotientAddGroup.leftRel D)

open Classical in
def along (j : X →+ X') (y : S.Flag X) : S.Flag X' :=
  if h : ∃ e : X × (X' ⧸ j.range) ≃+ X', ∀ x, e (x, 0) = j x then S.move h.choose.toEquiv (flagImage₂ (S.inl _) y) else 0

variable (R : Type) [CommRing R] [Adic R]

abbrev Boxes (M : Type) [AddCommGroup M] [Module R M] := ∀ n : ℕ, ℕ → S.Flag (Res R M n)

def β : S.Boxes R R := fun _ t =>
  S.chart ![Setoid.ker fun x => Res.val x % Adic.L R ^ t, Setoid.ker fun x => Res.val x / Adic.L R ^ t] ![-1, 0]

end Spaces

structure Fibre (I : Index) (S : I → System) where
  base (i : I) : (S i).Exact
  R : ℝ → I → System
  red (c : ℝ) (i : I) : (S i).Hom (R c i)
  antitone (i : I) {Ω : Type} [Finite Ω] [Nonempty Ω] (X Y : (S i).L Ω) :
    AntitoneOn (fun c => GaussianFoundations.rk ((red c i).sub X ⊓ (red c i).sub Y)) (.Ioi 0)
  exact {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)]
      (p : Formula (∀ i, (S i).L (Ω i))) (q : Formula (∀ i, (S i).L (Ω' i))) : ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in I.𝒰,
    let X := p.eval fun X => (red c i).sub (X i)
    let Y := q.eval fun Y => (red c i).sub (Y i)
    |GaussianFoundations.rk ((R c i).inl (Ω' i) X ⊓ (R c i).inr (Ω i) Y) - GaussianFoundations.rk X * GaussianFoundations.rk Y| ≤ ε

def Fibre.self (I : Index) (S : I → System) (h : ∀ i, (S i).Exact) : Fibre I S where
  base := h
  R _ := S
  red _ i := .id (h i)
  antitone _ _ _ _ _ _ _ _ _ _ _ := le_rfl
  exact p q ε hε := .of_forall fun _ => .of_forall fun i => by
    intro X Y
    rw [h i X Y, sub_self, abs_zero]
    exact hε.le

def Index.Tame (I : Index) {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] (y : ∀ i, GaussianFoundations.Flag (L i)) : Prop :=
  ∀ ε > 0, ∃ b > 0, ∀ᶠ i in I.𝒰, dist (y i) (clip (y i) (-(b * √(I.U i))) (b * √(I.U i))) ≤ ε * √(I.U i)

namespace Fibre

variable {I : Index} {S : I → System} (φ : Fibre I S) {Ω X X' : I → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]

def Same (y z : ∀ i, (S i).Flag (Ω i)) : Prop :=
  ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in I.𝒰, dist ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) ≤ ε * √(I.U i)

def pairing (y z : ∀ i, (S i).Flag (Ω i)) : ℝ :=
  limUnder (𝓝[>] 0) fun c => I.lim fun i => GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) / I.U i

def Mor (Y : ∀ i, (S i).Flag (X i)) (Y' : ∀ i, (S i).Flag (X' i)) (f : ∀ i, X i →+ X' i) : Prop :=
  φ.Same (fun i => (S i).move (shear (f i)) ((S i).oplus (Y i) (Y' i))) fun i => (S i).oplus (Y i) (Y' i)

structure State (Y : ∀ i, (S i).Flag (X i)) : Prop where
  finite (i) : Finite (X i)
  sample : I.Sample X
  tame : I.Tame Y
  mean : Tendsto (fun i => GaussianFoundations.Flag.mean (Y i) / √(I.U i)) I.𝒰 (𝓝 0)
  self : φ.Mor Y Y fun _ => .id _
  zero : φ.Mor (fun _ => 0) Y fun _ => .id _
  whole : ∃ b > 0, φ.Mor Y (fun i => (S i).whole (X i) (-b)) fun _ => .id _
  cancel : φ.pairing Y (fun i => (S i).whole (X i) 1) + φ.pairing Y (fun i => (S i).whole (X i) (-1)) = 0

def rk (Y : ∀ i, (S i).Flag (X i)) (f : ∀ i, X i →+ X' i) : ℝ := -φ.pairing Y fun i => (S i).quot (f i).ker

structure Box (Y : ∀ i, (S i).Flag (X i)) (D : ∀ i, AddSubgroup (X i)) : Prop extends φ.State Y where
  opp : let Λ i := (S i).quot (D i); φ.pairing Y Y + 2 * φ.pairing Y Λ + φ.pairing Λ Λ = 0

variable {R M M' : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

def Bdd (Y : ∀ i, (S i).Boxes R M) (Y' : ∀ i, (S i).Boxes R M') (f : I → M →ₗ[R] M') (a : ℝ) : Prop :=
  ∀ n t t' : I → ℕ, I.Modulus n → t ≤ n → t' ≤ n →
    I.SizeLE (fun i => (Adic.L R : ℝ) ^ t i / (Adic.L R : ℝ) ^ t' i) (-a) →
    φ.Mor (fun i => Y i (n i) (t i)) (fun i => Y' i (n i) (t' i)) fun i => Res.map (n i) (f i)

def Vec (Y : ∀ i, (S i).Boxes R M) (x : I → M) (a : ℝ) : Prop :=
  φ.Bdd (fun i => (S i).β R) Y (fun i => .toSpanSingleton R M (x i)) a

structure IsLattice (Y : ∀ i, (S i).Boxes R M) : Prop where
  box (n t : I → ℕ) : I.Modulus n → t ≤ n →
    φ.Box (fun i => Y i (n i) (t i)) fun i => (Res.down R M (n i) (t i)).ker
  smul (m : I → ℤ) (a : ℝ) : I.SizeLE (fun i => m i) a → φ.Bdd Y Y (fun i => m i • .id) a
  down (n n' t : I → ℕ) : I.Modulus n → n' ≤ n → t ≤ n' →
    φ.Mor (fun i => Y i (n i) (t i)) (fun i => Y i (n' i) (t i)) fun i => Res.down R M (n i) (n' i)

end Fibre

namespace HeightedPlaceSystem

variable (W : HeightedPlaceSystem) (I : Index)

abbrev Fibre := ShtukaTheory.Fibre I fun _ => W.toSystem

def generic : W.Fibre I := .self I _ fun _ => W.exact

def fibre (ω : I → W.Place) (Δ : I → ℝ) : W.Fibre I where
  base _ := W.exact
  R c i := W.R (ω i) (c * Δ i)
  red c i := W.red (ω i) (c * Δ i)
  antitone i _ _ _ X Y c hc c' hc' le := by
    rcases le_total 0 (Δ i) with h | h
    · exact W.antitone_meet (ω i) X Y (mul_le_mul_of_nonneg_right le h)
    · exact (tendsto_nhds_unique (W.tendsto_meet (ω i) X Y (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc') h))
        (W.tendsto_meet (ω i) X Y (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) h))).le
  exact p q := W.exact_limit I.𝒰 ω Δ p q

variable {I} {Ω : I → Type}

def HeightLE (y : ∀ i, W.Flag (Ω i)) (H : I → ℝ) : Prop :=
  ∃ z, (W.generic I).Same y z ∧ ∀ᶠ i in I.𝒰, W.height (z i) ≤ .ofReal (H i * √(I.U i))

def Low (y : ∀ i, W.Flag (Ω i)) (s : I → ℝ) : Prop := ∀ m, I.HasSize m 0 → W.HeightLE y fun i => s i / m i

variable {R M : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]

structure LowLattice (Y : I → W.Boxes R M) (s : I → ℝ) : Prop extends (W.generic I).IsLattice Y where
  low (n t : I → ℕ) : I.Modulus n → t ≤ n → W.Low (fun i => Y i (n i) (t i)) s

end HeightedPlaceSystem
```

### L28240–28314

```lean
structure GalRep (R O : Type) [CommRing R] [Adic R] [Ring O] [Algebra R O] where
  G : Subgroup GalQ
  ρ : GalQ → O
  map_one : ρ 1 = 1
  map_mul : ∀ g ∈ G, ∀ h ∈ G, ρ (g * h) = ρ g * ρ h
  cont (n : ℕ) : ∀ᶠ g in 𝓝 1, g ∈ G ∧ ρ g - 1 ∈ mults R O n
  S : Finset ℕ
  unram (v : AlgebraicPrime) (σ : GalQ) : v.p ∉ S → v.IsInertia σ → σ ∈ G ∧ ρ σ = 1
  two : 2 ∈ S
  three : 3 ∈ S

namespace GalRep

variable {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M] (V : GalRep R O)

def conj (g : GalQ) : O →ₗ[R] O := .mulLeftRight R (V.ρ g, V.ρ g⁻¹)

structure IsFrame (e : ℕ) (g : Fin (Module.finrank R O) → GalQ) : Prop where
  mem (j) : g j ∈ V.G
  span : mults R O e ≤ .span R (.range fun j => V.ρ (g j))

def cls (e : ℕ) (g : GalQ) : Set GalQ := {σ | σ ∈ V.G ∧ V.ρ σ - V.ρ g ∈ mults R O (e + 1)}

def expo : ℕ := sInf {e | ∃ g, V.IsFrame e g}

def frame : Set GalQ := ⋃ j, V.cls V.expo (Classical.epsilon (V.IsFrame V.expo) j)

open Classical in
def raw (A : Set GalQ) (x : ℝ) (v : AlgebraicPrime) : ℝ := if v.p ∈ Galois.window V.S x ∧ v.frob ∈ A then Real.log v.p / v.p else 0

variable (W : HeightedPlaceSystem)

def mark (z : O) {n : ℕ} (y : W.Flag (Res R M n)) : W.Flag (Res R (O ⊗[R] M) n) :=
  W.along (Res.map n (TensorProduct.mk R O M z)) y

def spread (A : Set GalQ) (x s : ℝ) {n : ℕ} (y : W.Flag (Res R M n)) : W.Flag (Res R (O ⊗[R] M) n) :=
  ((s⁻¹ : ℝ) • (W.hn fun v => ((s * (V.raw A x v / ∫ u, V.raw A x u) : ℝ) • ((Module.finrank R O : ℝ) • mark W (V.ρ v.frob) y))))

def win (n : ℕ) : ℝ := Real.exp (Real.log n ^ 2)

def tensor (s : ℝ) (Y : W.Boxes R M) : W.Boxes R (O ⊗[R] M) := fun n t => V.spread W V.frame (win n) s (Y n t)

def shtuka (s : ℝ) : W.Boxes R O := fun n t =>
  W.move (Shtuka.resEquiv n (TensorProduct.rid R O)) (V.tensor W s (W.β R) n t)

end GalRep

namespace Shtuka

variable {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  (W : HeightedPlaceSystem) (V : I → GalRep R O)

structure Small (tr : O →ₗ[R] R) : Prop extends IsTrace tr where
  free : Module.Free R O
  finite : Module.Finite R O
  nontrivial : Nontrivial O
  degree : ∃ C : ℕ, ∀ᶠ i in I.𝒰, (V i).G.index ≤ C
  frame : ∃ e, ∀ᶠ i in I.𝒰, ∃ g, (V i).IsFrame e g
  ramified : I.Poly fun i => Galois.logSum (V i).S
  traces : ∃ C : ℕ, ∀ᶠ i in I.𝒰, ∀ v : AlgebraicPrime, v.p.Prime → C ≤ v.p → v.p ∉ (V i).S → v.frob ∈ (V i).G →
    ∃ m u : ℤ, m ≠ 0 ∧ |m| ≤ v.p ^ C ∧ |u| ≤ v.p ^ C ∧ m * tr ((V i).ρ v.frob) = u

abbrev Z (s : I → ℝ) : I → W.Boxes R O := fun i => (V i).shtuka W (s i)

structure Good (p : I → ℕ) : Prop where
  prime : ∀ᶠ i in I.𝒰, (p i).Prime
  notMem : ∀ᶠ i in I.𝒰, p i ∉ (V i).S
  moderate : I.Moderate fun i => p i

def DegOne (ω : I → W.Place) : Prop := ∀ᶠ i in I.𝒰, W.frob (ω i) ∈ (V i).G

structure GoodPlace (ω : I → W.Place) : Prop extends Good V fun i => W.char (ω i) where
  degOne : DegOne W V ω

end Shtuka
```

### L28570–28580

```lean
variable (W : HeightedPlaceSystem) {Ω : Type}

def mean (d : AlgebraicPrime → ℝ) (s : ℝ) (C : AlgebraicPrime → W.Flag Ω) : W.Flag Ω := ((s⁻¹ : ℝ) • (W.hn fun v => ((s * d v : ℝ) • C v)))

def horizontal (w : Weight) (C : AlgebraicPrime → W.Flag Ω) (s : ℝ) (σ : GalQ) : W.Flag Ω :=
  mean W (fun v => w.d (σ⁻¹ • v)) s fun v => C (σ⁻¹ • v)

def TheoremC : Prop := ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (K : Level) (w : Weight) (C : AlgebraicPrime → W.Flag Ω) (p : ℕ),
  K.Sees w.d → K.Sees C → (∀ v, W.height (C v) = 0) → K.Good p → (∀ v, w.d v ≠ 0 → K.Good v.p ∧ v.p ≠ p) →
  ∀ ω, W.char ω = p → ∀ s > 0, ∀ σ,
    (W.red ω 0).flag (horizontal W w C (p * s) ((W.frob ω)⁻¹ * σ)) = (W.red ω 0).flag (horizontal W w C s σ)
```

### L28646–28689

```lean
noncomputable abbrev Spanned : Subalgebra ℤ_[ℓ] (Module.End ℚ_[ℓ] V) := Algebra.adjoin ℤ_[ℓ] (.range ρ)

noncomputable def matrixOf (g : NumberFieldGaloisGroup K) : Spanned ρ := ⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩

structure GoodPrime (p : ℕ) : Prop where
  prime : p.Prime
  large : 3 < p
  field : ¬ (p : ℤ) ∣ NumberField.discr K
  rep (u : Place K) (σ : NumberFieldGaloisGroup K) : ↑p ∈ u.asIdeal → IsInertiaAt u σ → ρ σ = 1

structure FrobAt {I : Index} (ω : I → W.Place) (F : I → NumberFieldGaloisGroup K) : Prop where
  moderate : I.Moderate fun i => W.char (ω i)
  good : ∀ᶠ i in I.𝒰, GoodPrime ρ (W.char (ω i))
  frob : ∀ᶠ i in I.𝒰, toQ K (F i) = W.frob (ω i)

def AtPrimes (I : Index) (P : ℝ → (I → W.Place) → (I → NumberFieldGaloisGroup K) → Prop) : Prop :=
  ∀ (p : I → ℕ) (a : ℝ), I.SizeLE (fun i => p i) a → (∀ᶠ i in I.𝒰, GoodPrime ρ (p i)) →
    ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ F, FrobAt W ρ ω F → P a ω F

structure ShtukaOf (θ : ℝ) (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)) (I : Index)
    (s : I → ℝ) : Prop where
  low : W.LowLattice (Z ∘ s) s
  scale (m : I → ℝ) (n t : I → ℕ) : I.HasSize m 0 → I.Modulus n → t ≤ n →
    (W.generic I).Same (fun i => Z (m i * s i) (n i) (t i)) fun i => Z (s i) (n i) (t i)
  value (ω F) (Δ : I → ℝ) : FrobAt W ρ ω F → (W.fibre I ω Δ).IsLattice (Z ∘ s)
  frobenius (ω F) (j : I → ℕ) : FrobAt W ρ ω F →
    let s' i := (W.char (ω i) : ℝ) ^ j i * s i
    let conj g := LinearMap.mulLeftRight ℤ_[ℓ] (matrixOf ρ g, matrixOf ρ g⁻¹)
    (W.fibre I ω s).Bdd (Z ∘ s') (Z ∘ s) (fun i => conj (F i ^ j i)) 0 ∧
    (W.fibre I ω s).Bdd (Z ∘ s) (Z ∘ s') (fun i => conj (F i ^ j i)⁻¹) 0
  short : AtPrimes W ρ I fun a ω F => (W.fibre I ω s).Vec (Z ∘ s) (fun i => matrixOf ρ (F i)) (θ * a)
  unique (Y : I → W.Boxes ℤ_[ℓ] (Spanned ρ)) : W.LowLattice Y s →
    AtPrimes W ρ I (fun a ω F => (W.fibre I ω s).Vec Y (fun i => matrixOf ρ (F i)) (θ * a)) →
    ∀ n t : I → ℕ, I.Modulus n → t ≤ n → (W.generic I).Same (fun i => Z (s i) (n i) (t i)) fun i => Y i (n i) (t i)
  algebra : AtPrimes W ρ I fun _ ω _ => let φ := W.fibre I ω s
    φ.Vec (Z ∘ s) 1 0 ∧ (∀ x y a b, φ.Vec (Z ∘ s) x a → φ.Vec (Z ∘ s) y b → φ.Vec (Z ∘ s) (x * y) (a + b)) ∧
    ∀ x a, φ.Vec (Z ∘ s) x a ↔ φ.Bdd (Z ∘ s) (fun _ => W.β ℤ_[ℓ]) (fun i => tr ∘ₗ .mulRight ℤ_[ℓ] (x i)) a

def RepresentationHasShtuka : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [NumberField K] (V : Type) [AddCommGroup V]
    [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V] [Nontrivial V]
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V) (C θ : ℝ), IsNumberFieldGaloisRepresentation ρ → ρ.IsSemisimpleRepresentation → 0 ≤ θ →
  (∀ᶠ u : Place K in cofinite, ∀ σ, IsFrobeniusAt u σ → SmallTrace (ρ σ) (C * (ResidueFieldSize u : ℝ) ^ θ)) →
  ∃ (tr : Spanned ρ →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) (Z : ℝ → W.Boxes ℤ_[ℓ] (Spanned ρ)), (∀ x, tr x = LinearMap.trace ℚ_[ℓ] V x.1) ∧
    ∀ (I : Index) (s : I → ℝ), (∀ i, 0 < s i) → ShtukaOf W ρ θ tr Z I s
```

### L37222–37223

```lean
def Shtukas : Prop := ∃ (_ : NoisesExist) (B : Base) (S : ModelOverPrimes.Sites B.zones.D) (W : HeightedPlaceSystem), Nonempty (W.In S) ∧
  Scaling.TheoremC W ∧ Statement.RepresentationHasShtuka W ∧ LangTheoremOverIntegers W ∧ ∀ m : Positive.Motive, m.IsPositive W
```

### L37755–37755

```lean
theorem shtukas_definition : AbelianMotives.Shtukas ∧ ∀ B : AbelianMotives.Base, (type_of% (GaussianFoundations.Crossings.κ_spec B.R.curve)) ∧ B.R.curve.square.thin.NeBot := sorry
```

## [Results/Clauses/Shtukas/Defs.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/Shtukas/Defs.lean)

SHA-256 `2c85f8d2414083e0c03c5336f6b7402e3f0a0299d37c90bc7e44750cbbadf260`

### L8–22

```lean
namespace MainClauses.ShtukasOverIntegers

universe u

abbrev Forms (K : Type*) [Field K] (n : ℕ) := Module.Dual K (Fin n → K)

structure JetFiltration (K : Type*) [Field K] [CharZero K] (n : ℕ) where
  W : ℕ → Submodule K (Forms K n)
  antitone : Antitone W
  W_zero : W 0 = ⊤
  eventually_bot : ∃ N, ∀ j, N ≤ j → W j = ⊥

namespace JetFiltration

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}
```

### L30–51

```lean
def steps (U : Submodule K (Forms K n)) : ℕ → Submodule K (Forms K n)
  | 0 => ⊤
  | 1 => U
  | _ + 2 => ⊥

def ofSubspace (U : Submodule K (Forms K n)) : JetFiltration K n where
  W := steps U
  antitone := antitone_nat_of_succ_le fun j =>
    match j with
    | 0 => le_top
    | 1 => bot_le
    | _ + 2 => bot_le
  W_zero := rfl
  eventually_bot := ⟨2, fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rfl⟩

instance instZero : Zero (JetFiltration K n) := ⟨ofSubspace ⊥⟩

def c (A : JetFiltration K n) : ℕ := ∑ᶠ j : ℕ, Module.finrank K (A.W (j + 1))

def IsOrderOne (A : JetFiltration K n) : Prop := A.W 2 = ⊥
```

### L56–67

```lean
def reesLattice (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra K O]
    (A : JetFiltration K n) : Submodule O (Fin n → O) :=
  ⨅ j : ℕ, ⨅ ℓ ∈ A.W j, Submodule.comap (extendForm O ℓ) (IsLocalRing.maximalIdeal O ^ j : Ideal O)

def d (A B : JetFiltration K n) (i j : ℕ) : ℕ :=
  Module.finrank K (A.W i ⊓ B.W j : Submodule K (Forms K n))

def m (A B : JetFiltration K n) (i j : ℕ) : ℤ :=
  (d A B i j : ℤ) - d A B (i + 1) j - d A B i (j + 1) + d A B (i + 1) (j + 1)

def pos (A B : JetFiltration K n) : Multiset ℤ :=
  ∑ᶠ p : ℕ × ℕ, Multiset.replicate (m A B p.1 p.2).toNat ((p.2 : ℤ) - (p.1 : ℤ))
```

### L104–111

```lean
structure CutsIntoBands {X : Type*} [Zero X] (C : Finset PositiveReals) (T : PositiveReals → X) : Prop where
  const : ∀ μ ν, (∀ x ∈ C, x < μ ↔ x < ν) → T μ = T ν
  below : ∀ μ, (∀ x ∈ C, μ ≤ x) → T μ = 0
  above : ∀ μ, (∀ x ∈ C, x < μ) → T μ = 0

structure BandFunction (K : Type*) [Field K] [CharZero K] (n : ℕ) where
  T : PositiveReals → JetFiltration K n
  bands : ∃ C, CutsIntoBands C T
```

### L139–144

```lean
def right (T : BandFunction K n) (c : PositiveReals) : JetFiltration K n :=
  (T.existsUnique_right c).exists.choose

def legs (T : BandFunction K n) : Set PositiveReals := {c | T.T c ≠ T.right c}

def type (T : BandFunction K n) (c : PositiveReals) : Multiset ℤ := (T.T c).pos (T.right c)
```

### L221–230

```lean
structure ShtukaCondition {K : Type*} [Field K] [CharZero K] {n m : ℕ} (𝒯 : Subgroup PositiveReals)
    (T : PositiveReals → JetFiltration K n) (a : Fin m → PositiveReals) (l : Fin m → Multiset ℤ) : Prop where
  dense : Dense (𝒯 : Set PositiveReals)
  compact : ∃ x y : PositiveReals, ∀ μ, μ ∉ Set.Icc x y → T μ = 0
  left_const : ∀ μ, ∃ ν, ν < μ ∧ ∀ ξ ∈ Set.Ioc ν μ, T ξ = T μ
  strictMono : StrictMono a
  type_ne : ∀ i, l i ≠ Multiset.replicate n 0
  modification : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ 𝒯, 1 < t.1 → t.1 < 1 + ε →
    (∀ μ, (∀ i, μ ∉ Set.Ioc (a i) (t * a i)) → T (μ / t) = T μ) ∧
      ∀ i, ∀ μ ∈ Set.Ioc (a i) (t * a i), (T (μ / t)).pos (T μ) = l i
```

## [GaussianModel/AllRanks/ShtukaField/Legs.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/AllRanks/ShtukaField/Legs.lean)

SHA-256 `392c0a9458d882791210f1722f5ed2335ac9467fdbb92c63f9473f55b8e00ac2`

### L10–29

```lean
namespace Sht
variable (L n) [NeZero n]

theorem exists_leg₁ : ∃ σ : PartialFieldEmb (legField L n) (Sht (matrices L) n), ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, legField L n Z → HasValues (σ Z) fun _ => Z := by
  obtain ⟨σ, h⟩ := Tangent.IsLeg.exists_leg (L := L) (n := n) (s := fun _ => 0) (by simpa using Tangent.isLeg_one (n := n) (matrices L))
  exact ⟨σ, fun z => by simpa only [(closedFlow L).zero (legField_le_closure L n z)] using h z⟩

theorem exists_leg₂ : ∃ σ : PartialFieldEmb (legField L n) (Sht (matrices L) n), ∀ {ι : Type} [Finite ι] {Z : L.Sub ι}, legField L n Z →
    HasValues (σ Z) fun x => frob L (density x.g).log Z :=
  Tangent.IsLeg.exists_leg (by simpa only [Real.exp_log (density_pos _)] using Tangent.isLeg_density (n := n) (matrices L))

def leg₁ : PartialFieldEmb (legField L n) (Sht (matrices L) n) := (exists_leg₁ L n).choose

def leg₂ : PartialFieldEmb (legField L n) (Sht (matrices L) n) := (exists_leg₂ L n).choose

variable {L} (h : legField L n Z)
include h

theorem hasValues_leg₁ : HasValues (leg₁ L n Z) fun _ => Z := (exists_leg₁ L n).choose_spec h
theorem hasValues_leg₂ : HasValues (leg₂ L n Z) fun x => frob L (density x.g).log Z := (exists_leg₂ L n).choose_spec h
```

### L37–48

```lean
theorem flow_leg₁ (ξ : ℝ) : flow _ n ξ (leg₁ L n Z) = leg₁ L n (frob L ξ Z) :=
  ext_emb fun x => ((hasValues_leg₁ n h).emb_flow x ξ).trans ((hasValues_leg₁ n (legField_frob h ξ)).emb_eq x).symm

theorem flow_leg₂ (ξ : ℝ) : flow _ n ξ (leg₂ L n Z) = leg₂ L n (frob L ξ Z) := ext_emb fun x => ((hasValues_leg₂ n h).emb_flow x ξ).trans <|
  .trans (by simp only [← (closedFlow L).add _ _ (legField_le_closure L n h), add_comm]) (emb_leg₂ (legField_frob h ξ) x).symm

theorem act_leg₁ (g : GL (Fin n) 𝔸) : act _ g (leg₁ L n Z) = leg₁ L n Z := by
  by_cases m : g ∈ linearGL n; swap; · rw [act_of_notMem m]; rfl
  exact ext_emb fun x => ((hasValues_leg₁ n h).emb_act x m).trans ((hasValues_leg₁ n h).emb_eq x).symm

theorem act_leg₂ {g} (m : g ∈ linearGL n) : act _ g (leg₂ L n Z) = leg₂ L n (frob L (absDet g).log Z) := ext_emb fun x => ((hasValues_leg₂ n h).emb_act x m).trans <|
  .trans (by simp only [← (closedFlow L).add _ _ (legField_le_closure L n h), density_mul, density_inv, Real.log_mul (absDet_pos g).ne' (density_pos _).ne', add_comm])
```

## [GaussianModel/FormsAsCovers/FibrePowers/Shtuka/Legs.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/FibrePowers/Shtuka/Legs.lean)

SHA-256 `9f6d634aeb158243ebbe28c856b6bb71e3dbf24481c4880532d76f44cc2678d2`

### L6–13

```lean
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Filter Topology Finset FarHeightComposite
open Grand.Variety (late)

structure Factor.Legs (𝓕 : Factor) (M : Fin 2 → Sys 𝓕.F) : Prop where
  size (i) : ∃ s, 𝓕.H.Size (M i) s
  heights : ∃ h ∈ 𝓕.H, ∃ h' ∈ 𝓕.H, 𝓕.φ.Leg h (M 0) ∧ 𝓕.φ.Leg h' (M 1) ∧ Count.Sizes.Size {h'} (M 0) 0

```

## [GaussianModel/FormsAsCovers/MainTheorem/PiecesTheorem/Legs/Defs.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/FormsAsCovers/MainTheorem/PiecesTheorem/Legs/Defs.lean)

SHA-256 `8ce77e936c8382ea0d7b620a4c4b14b8a594c713d5383d365a5d8180d3658e85`

### L73–81

```lean
theorem toSquare_flow (m : legFunctions _ n X) (t : ℝ) : toSquare h ((Sht.scaling _ n).emb t X) = F.sqScaling.emb t (toSquare h X) := by
  rw [toSquare_apply, toOne_flow m, h.emb_flow, toSquare_apply]

theorem toSquare_legs {Z : F.lin.Sub ι} (z : legField L n (F.incl Z)) :
    toSquare h (Sht.leg₁ L n (F.incl Z)) = F.leg₁ Z ∧ toSquare h (Sht.leg₂ L n (F.incl Z)) = F.leg₂ Z := by
  simp only [toSquare_apply, toOne_legs z]; exact ⟨h.emb_leg₁ (legField_base.ge z), h.emb_leg₂ (legField_base.ge z)⟩

theorem legs_mem_range {Z : F.lin.Sub ι} (z : legField L n (F.incl Z)) : (toSquare h).range (F.leg₁ Z) ∧ (toSquare h).range (F.leg₂ Z) :=
  ⟨⟨_, (legFunctions_legs z).1, (toSquare_legs h z).1⟩, _, (legFunctions_legs z).2, (toSquare_legs h z).2⟩
```

## [GaussianModel/Foundations/Cube/Volumes/Defs.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Cube/Volumes/Defs.lean)

SHA-256 `1d59835a75b22d129ea845376b334543d490cecb5782bc8fa9a95f86f9bdaae2`

### L9–56

```lean
variable (A s) in
def locals : Subring (Lam A s) := Subring.closure {x | ∃ a g h e, x = term a (loc g h) e}

variable (A s) in
def shorts : Subring (Lam A s) := Subring.closure {x | ∃ γ e, x = term 1 γ e}

def Full {ι κ : Type} [Fintype κ] (m : Matrix ι κ (Lam A s)) : Prop :=
  ∃ a : Matrix κ ι (Lam A s), (∀ k i, a k i ∈ locals A s) ∧ (∀ i, (m * a) i i = 1) ∧
    ∀ i j, i ≠ j → (m * a) i j = 0

structure IsVolume (O O' : Subring (Lam A s)) (vol : MatFun (Lam A s)) : Prop where
  one : vol (1 : Matrix Unit Unit (Lam A s)) = 0
  left {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (f : Matrix ι' ι (Lam A s))
    (m : Matrix ι κ (Lam A s)) : Fintype.card ι' = Fintype.card ι → (∀ i j, f i j ∈ O) → Full m →
    Full (f * m) → vol (f * m) ≤ vol m
  right {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ (Lam A s))
    (a : Matrix κ κ' (Lam A s)) : (∀ i j, a i j ∈ O') → Full m → Full (m * a) → vol (m * a) ≤ vol m
  tri {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (x : Matrix ι κ' (Lam A s)) (b : Matrix ι' κ' (Lam A s)) :
    Full a → Full b → Full (fromBlocks a x 0 b) → vol a + vol b ≤ vol (fromBlocks a x 0 b)
  add {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (b : Matrix ι' κ' (Lam A s)) : Full a → Full b →
    vol (fromBlocks a 0 0 b) = vol a + vol b
  rows {ι κ : Type} [Fintype ι] [Fintype κ] (d : ι → ℝ) (m : Matrix ι κ (Lam A s)) : Full m →
    vol (.of fun i k => shift A s (d i) * m i k) = vol m - ∑ i, d i

variable (s) in
structure Volumes (Φ : Coeffs K A) {P : Type} [Fintype P] (v : P → AbsoluteValue K ℝ)
    (C D : ℝ) where
  vol : MatFun (Lam A s)
  volAt : P → ℝ → MatFun (Lam A s)
  isVolume : IsVolume (Φ.int s (zero K) 1) (Φ.intLoc s (zero K) 1) vol
  isVolumeAt (p : P) (ε : ℝ) : 0 < ε → IsVolume (Φ.int s (v p) ε) (Φ.intLoc s (v p) ε) (volAt p ε)
  tail (x : s) (a : ℝ) : 0 ≤ a → vol (mergeRow A {x} a) ≤ C * Real.exp (-a)
  euclid (Z : Finset s) : ∫ a in Set.Ioi 0, vol (mergeRow A Z a) = D * Z.card
  le_mean {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) (ε : ℝ) : 0 < ε →
    Full m → Fintype.card P * vol m ≤ ∑ p, volAt p ε m
  short {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) (p : P) (ε : ℝ) : 0 < ε →
    Full m → (∀ i k, m i k ∈ shorts A s) → volAt p ε m = vol m
  tendsto {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) (p : P) : Full m →
    Tendsto (fun ε => volAt p ε m) (𝓝[>] 0) (𝓝 (vol m))

variable (K) in
def HasVolumes : Prop :=
  ∀ (U : Ultrafilter ℕ) (N : ℕ → ℕ), ∃ C D : ℝ, 0 < D ∧
    ∀ (A : Type) [Ring A] (Φ : Coeffs K A) (s : Type) [Fintype s] [DecidableEq s]
      (P : Type) [Fintype P] (v : P → AbsoluteValue K ℝ), Φ.U = U → Φ.N = N → Φ.Covers v →
      (∃ l : ℕ, Fintype.card s = 4 ^ l) → Nonempty (Volumes s Φ v C D)
```

## [GaussianModel/Foundations/Cube/Volumes/ConvexDuality.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Cube/Volumes/ConvexDuality.lean)

SHA-256 `055ed1e7181f49db489a6f1c66eaf99941f4577b69e9fd2af5a5596c1efe6f3b`

### L145–148

```lean
theorem exists_extreme {E I : Type*} [TopologicalSpace E] [T2Space E] (P : Type*) [Fintype P]
    {V : Set E} (hV : IsCompact V) (hne : V.Nonempty) (f : I → E → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ x ∈ V, ∀ y : P → E, (∀ p, y p ∈ V) → (∀ i, Fintype.card P * f i x ≤ ∑ p, f i (y p)) →
      ∀ p i, f i (y p) = f i x := by
```

## [GaussianModel/Foundations/Cube/Volumes/SwapDisplacement.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Cube/Volumes/SwapDisplacement.lean)

SHA-256 `3b1c054497fb50a3571c263118ffb5c38c05bff20d41a51b61e20fc210bdfcb5`

### L86–93

```lean
def δ (w : MatFun (Lam A s)) (Z : Finset s) : ℝ := ∫ a in Ioi 0, w (mergeRow A Z a)

theorem δ_zoom (j) (r : MatFun (Lam A s)) (Z) : δ (zoom j r) Z = 4 ^ j * Δ r Z := by
  simp only [δ, zoom_mergeRow, integral_div, integral_comp_mul_left_Ioi (gap r Z) 0 (τ_pos j), mul_zero]
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; simp [τ, Δ]; ring

variable (𝒞 Φ) in
def ratios : Set ℝ := {x | ∃ j, ∃ r ∈ ranks₀ Unit 𝒞 Φ j, x = 4 ^ j * Δ r {()}}
```

### L158–175

```lean
theorem δ_le (hU : Φ.U = Φ'.U) (hN : Φ.N = Φ'.N) (hw : w ∈ volumes₀ s 𝒞 Φ) (Z) :
    δ w Z ≤ sSup (ratios 𝒞 Φ') * Z.card :=
  le_on_closure (s := limits s 𝒞 Φ (zero K) fun _ => 1)
    (f := (δ · Z)) (fun _ ⟨_, hr, l⟩ =>
    le_of_tendsto' ((δ_continuous 𝒞 Φ Z).2.2 hr l) fun j => Δ_le (hr j) hU hN Z)
    (δ_continuous 𝒞 Φ Z).1 continuousOn_const hw

theorem δ_symmDiff (hw : w ∈ volumes₀ s 𝒞 Φ) (Z Z') : δ w (symmDiff Z Z') ≤ δ w Z + δ w Z' := by
  have c := δ_continuous (s := s) 𝒞 Φ
  refine le_on_closure (s := limits s 𝒞 Φ (zero K) fun _ => 1)
    (f := (δ · (symmDiff Z Z'))) (g := fun w => δ w Z + δ w Z') (fun _ ⟨r, hr, l⟩ => ?_)
    (c _).1 ((c _).1.add (c _).1) hw
  refine le_of_tendsto_of_tendsto' ((c _).2.2 hr l) (((c _).2.2 hr l).add ((c _).2.2 hr l)) fun j => ?_
  grw [(hr j).1.Δ_symmDiff, mul_add]

theorem exists_long (hU : Φ'.U = Φ.U) (hN : Φ'.N = Φ.N) {l : ℕ} (hs : Fintype.card s = 4 ^ l) :
    ∃ w ∈ volumes₀ s 𝒞 Φ, sSup (ratios 𝒞 Φ') * Fintype.card s ≤ δ w .univ := by
  have S := scales₀ s 𝒞 Φ
```

## [GaussianModel/Foundations/Cube/Volumes/Main.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Cube/Volumes/Main.lean)

SHA-256 `56a4cb7a49d9f525ac3ff795b88911504599318f8d1d3cfa17b9dd6bf223f80b`

### L66–73

```lean
theorem exists_volAt (hv : Φ.Covers v) (hx : x ∈ volumes₀ s 𝒞 Φ)
    (short : ∀ y : P → MatFun (Lam A s), (∀ p, y p ∈ volumes₀ s 𝒞 Φ) →
      (∀ m : Mx (Lam A s), Full m.m → (∀ i k, m.m i k ∈ shorts A s) → Fintype.card P * x m.m ≤ ∑ p, y p m.m) →
      ∀ p (m : Mx (Lam A s)), Full m.m → (∀ i k, m.m i k ∈ shorts A s) → y p m.m = x m.m)
    (all : ∀ y : P → MatFun (Lam A s), (∀ p, y p ∈ volumes₀ s 𝒞 Φ) →
      (∀ m : Mx (Lam A s), Full m.m → Fintype.card P * x m.m ≤ ∑ p, y p m.m) →
      ∀ p (m : Mx (Lam A s)), Full m.m → y p m.m = x m.m)
    {C D} (hC : Tails 𝒞 C) (hD : ∀ Z, δ x Z = D * Z.card) : Nonempty (Volumes s Φ v C D) := by
```

### L107–153

```lean
theorem exists_volumes {A' : Type} [Ring A'] {Φ' : Coeffs K A'} (hU : Φ.U = Φ'.U) (hN : Φ.N = Φ'.N)
    (hv : Φ.Covers v) {l : ℕ} (hs : Fintype.card s = 4 ^ l) {C} (hC : Tails 𝒞 C) :
    Nonempty (Volumes s Φ v C (sSup (ratios 𝒞 Φ'))) := by
  have cV := (scales₀ s 𝒞 Φ).isCompact
  obtain ⟨co, int, -⟩ := δ_continuous 𝒞 Φ (.univ : Finset s)
  let V := volumes₀ s 𝒞 Φ ∩ (δ · .univ) ⁻¹' Ici (sSup (ratios 𝒞 Φ') * Fintype.card s)
  have c : IsCompact V := cV.of_isClosed_subset (co.preimage_isClosed_of_isClosed cV.isClosed isClosed_Ici) inter_subset_left
  let I := {m : Mx (Lam A s) // Full m.m ∧ ∀ i k, m.m i k ∈ shorts A s}
  obtain ⟨x₁, h₁, e₁⟩ := exists_extreme P c (exists_long hU.symm hN.symm hs) (fun (m : I) w => w m.1.m)
    fun _ => continuous_at _
  obtain ⟨x, ⟨⟨hx, long⟩, same⟩, e⟩ := exists_extreme P (V := V ∩ ⋂ m : I, {w | w m.1.m = x₁ m.1.m})
    (c.inter_right (isClosed_iInter fun _ => isClosed_eq (continuous_at _) continuous_const))
    ⟨x₁, h₁, mem_iInter.2 fun _ => rfl⟩ (fun (m : {m : Mx (Lam A s) // Full m.m}) w => w m.1.m) fun _ => continuous_at _
  replace same (m : I) : x m.1.m = x₁ m.1.m := mem_iInter.1 same m
  replace long : _ ≤ δ x .univ := long
  have short (y : P → MatFun (Lam A s)) (hy : ∀ p, y p ∈ volumes₀ s 𝒞 Φ)
      (h : ∀ m : I, Fintype.card P * x m.1.m ≤ ∑ p, y p m.1.m) : ∀ p (m : I), y p m.1.m = x₁ m.1.m := by
    refine e₁ y (fun p => ⟨hy p, (eq_of_mean (fun p => δ_le hU hN (hy p) .univ) ?_ p).ge⟩) fun m => same m ▸ h m
    grw [Finset.card_univ, long]
    unfold δ
    rw [← integral_const_mul, ← integral_finsetSum _ fun p _ => int _ (hy p)]
    exact integral_mono ((int x hx).const_mul _) (integrable_finsetSum _ fun p _ => int _ (hy p)) fun a =>
      h ⟨⟨mergeRow A .univ a⟩, full_mergeRow _ _, fun _ => Bool.forall_bool.2 ⟨one_mem _, Subring.subset_closure ⟨_, _, rfl⟩⟩⟩
  refine exists_volAt hv hx (fun y hy h p m a b => (short y hy (fun m => h _ m.2.1 m.2.2) p ⟨m, a, b⟩).trans
    (same ⟨m, a, b⟩).symm) (fun y hy h p m hm => e y (fun p => ?_) (fun m => h _ m.2) p ⟨m, hm⟩) hC fun Z => ?_
  · have := short y hy (fun m => h _ m.2.1) p
    refine ⟨⟨hy p, long.trans_eq (congrArg _ (funext fun a => ?_))⟩, mem_iInter.2 this⟩
    let m : I := ⟨⟨mergeRow A .univ a⟩, full_mergeRow _ _, fun _ =>
      Bool.forall_bool.2 ⟨one_mem _, Subring.subset_closure ⟨_, _, rfl⟩⟩⟩
    exact (same m).trans (this m).symm
  · have := δ_symmDiff hx Z Zᶜ
    rw [symmDiff_compl_self, Finset.top_eq_univ] at this
    rw [← Z.card_add_card_compl, Nat.cast_add] at long
    linarith [δ_le hU hN hx Z, δ_le hU hN hx Zᶜ]

end CubeVolumes

open CubeVolumes GaussianFoundations.Cost in
theorem hasVolumes {K : Type} [Field K] (𝒞 : ComplexityMeasureFamily K) : HasVolumes K := by
  intro U N
  obtain ⟨C, hC⟩ := exists_tails 𝒞
  by_cases h : ∃ (A : Type) (_ : Ring A) (Φ : Coeffs K A), Φ.U = U ∧ Φ.N = N
  · obtain ⟨A', _, Φ', rfl, rfl⟩ := h
    exact ⟨C, _, ratios_pos 𝒞 Φ', fun A _ Φ s _ _ P _ v hU hN hv ⟨l, hs⟩ => exists_volumes hU hN hv hs hC⟩
  · exact ⟨C, 1, one_pos, fun A _ Φ s _ _ P _ v hU hN => (h ⟨A, _, Φ, hU, hN⟩).elim⟩

end GaussianFoundations.Cube
```

## [ForMathlib/CatZeroCone/Basic.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/CatZeroCone/Basic.lean)

SHA-256 `c25128b7f5629f86d8a7c1627e38a9b7dc7e5f13908405c6719d1a09d1576139`

### L21–26

```lean
class CatZeroCone (X : Type*) extends
    MetricSpace X, CompleteSpace X, Zero X, MulAction ℝ≥0 X, Inner ℝ X, ConeAdd X where
  inner_eq : ∀ x y : X, ⟪x, y⟫ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2
  inner_smul_left : ∀ (a : ℝ≥0) (x y : X), ⟪a • x, y⟫ = a * ⟪x, y⟫
  dist_midpoint_sq_le : ∀ w x y : X, dist w ((2⁻¹ : ℝ≥0) • (x ∔ y)) ^ 2 ≤
    (dist w x ^ 2 + dist w y ^ 2) / 2 - dist x y ^ 2 / 4
```

## [ForMathlib/CatZeroCone/Ultralimit.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/CatZeroCone/Ultralimit.lean)

SHA-256 `b9d22a881559ee9e9a1cd8f318a5d6ea2e94be357090e4b10169c3434ea0adcb`

### L9–15

```lean
variable {I : Type*} (𝒰 : Ultrafilter I) (X Y : I → Type*) [∀ i, CatZeroCone (X i)]
    [∀ i, CatZeroCone (Y i)]

variable {X} in
def IsBoundedAlong (x : ∀ i, X i) : Prop := ∃ C, ∀ᶠ i in 𝒰, ‖x i‖ ≤ C

def BoundedFamily : Type _ := {x : ∀ i, X i // IsBoundedAlong 𝒰 x}
```

### L231–235

```lean
noncomputable instance : CatZeroCone (Ultralimit 𝒰 X) :=
  have out (ξ : Ultralimit 𝒰 X) := ξ.represents_out
  have inner (ξ η) := (out ξ).tendsto_inner (out η)
  have sq (ξ η) := ((out ξ).tendsto_dist (out η)).pow 2
  { one_smul ξ := ((out ξ).smul 1).unique (out ξ) fun _ => one_smul ..
```

## [GaussianModel/Foundations/RiemannRoch/Main.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/RiemannRoch/Main.lean)

SHA-256 `24d3397134439ac07ebf3f3288dc0c89e520850fa2aff2e63387a273d58adc1e`

### L89–95

```lean
  obtain ⟨z, dense⟩ := TopologicalSpace.exists_dense_seq Z
  choose ξ P resolves using fun n => stage _ (tolerance_pos₂ n) n ((Finset.range n).image z)
  choose L world φ S swaps' k count _ _ f using fun n => exists_factor ((P n).E_lt_top (tolerance_le₂ n))
    (Neutral.finsetInf fun i _ => (P n).neutral_K i) Neutral.top
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) L (fun n => (ξ n).exp) Nat.hyperfilter_le_atTop fun _ => Real.exp_pos _
  have sub n := Set.subset_iUnion (fun n => (P n).sites ∪ S n) n
  let Ω : Tower := ⟨L, L', _, Λ, fun n => (P n).map (k n), ⋃ n, (P n).sites ∪ S n, Set.countable_iUnion fun n => (P n).countable.union (count n),
```

## [GaussianModel/Foundations/Orbits/WeilInequality.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/WeilInequality.lean)

SHA-256 `38f435b57957aa923e8c8798731cb9d8457aed09e389c1a9ca58e43dbb35ab36`

### L16–24

```lean
structure Crossings : Prop where
  pos (γ) : 0 < Z.pos (τ γ)
  continuous : Continuous f
  compact : HasCompactSupport f
  nonneg (u) : 0 ≤ f u
  one : 0 < f 1
  le : ∃ C ≥ 0, ∀ᶠ z in comap Z.pos atTop, ∀ (s : Finset Γ) (k : Γ → ℕ), (∀ γ ∈ s, f (τ γ ^ k γ * z⁻¹) ≠ 0) →
    ∑ γ ∈ s, Z.pos (τ γ) * (f (τ γ ^ k γ * z⁻¹) - C / √(Z.exp z)) ≤ m * Z.exp z + C * √(Z.exp z)

```

### L145–146

```lean
theorem sum_le : ∃ C, ∀ᶠ z in comap Z.pos atTop, ∀ s : Finset Γ, ∑ γ ∈ s, Z.pos (τ γ) * f (τ γ * z⁻¹) ≤ m * Z.exp z + C * √(Z.exp z) :=
  h.sum_pow_le.imp fun _ h => h.mono fun _ h s => by simpa using h s 1
```

## [GaussianModel/Foundations/Theta/WeilInequality.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Theta/WeilInequality.lean)

SHA-256 `7e290fe4799d22364e482549e40ef36f5d82985b6aea33fcd34db53b7feb5425`

### L9–10

```lean
theorem weilBound_of_flows
    (H : ∀ N ≠ 0, ∃ (Z : Flow) (q : Onto K Z), (primes q (.refl _)).WeilInequality ∧ ∀ u, q.map u = 1 → u ∈ U K N) : WeilBound K := by
```

## [GaussianModel/Foundations/Hecke/Defs.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Hecke/Defs.lean)

SHA-256 `62ed708a9f6e7524adaef9b9296eeca35bfa82f7783c61dad71f062f4d77a26e`

### L12–15

```lean
def WeilBound : Prop := ∀ (χ : Class K →ₜ* Circle) (ε : ℝ), 0 < ε → ∃ f : Class K → ℝ,
  Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧ (∀ u, f u ≠ 0 → ‖(χ u : ℂ) - 1‖ < ε ∧ |pos u| < ε) ∧
    ∃ C y : ℝ, ∀ z, y ≤ pos z → ∑' v : DegOne K, Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹) ≤
      Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u) + C * Real.exp (pos z / 2)
```

## [GaussianModel/Foundations/Hecke/WeilInequality.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Hecke/WeilInequality.lean)

SHA-256 `ea7f520dc216a6732eafa35a760709fe885770ea95075dfb3eb521f71bb4fdd8`

### L9–21

```lean
def primeSum (z : Class K) : ℝ := ∑' v : DegOne K, Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹)

def slack (z : Class K) : ℝ := Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u) + C * Real.exp (pos z / 2) - primeSum f z

def characterMellinTransform (s : ℂ) : ℂ := ∫ u, exp (s * pos u) * (χ u : ℂ)⁻¹ * f u

structure Bounds : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f
  nonneg : 0 ≤ f
  ne_zero : f ≠ 0
  small (u) : f u ≠ 0 → pos u < Real.log 2
  slack (z) : 0 ≤ slack f C z
```

### L29–30

```lean
theorem _root_.GaussianFoundations.WeilBound.exists_bounds (W : WeilBound K) {P : ℂ × ℝ → Prop} (near : ∀ᶠ x in 𝓝 (1, 0), P x) :
    ∃ f C, Bounds f C ∧ ∀ u, f u ≠ 0 → P (χ u, pos u) := by
```

