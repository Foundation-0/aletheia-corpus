import Erdos1183.TerminalRowLaw

/-! Prices for a list of simultaneous tests at one common height.
In any list the requested site sets must have disjoint fair images.
The tested colour is fixed throughout the list. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open scoped Classical
noncomputable section

variable {Ω α β : Type*} [Fintype Ω]

def Apart (K : ℕ → β) (T U : Finset ℕ) :=
  ∀ x ∈ T, ∀ y ∈ U, K x ≠ K y

def Simultaneous (μ : Law Ω) (E : Set Ω) (X : Ω → Finset ℕ) (K : ℕ → β)
    (sites : α → Finset ℕ) (price : α → ℝ) :=
  ∀ L : List α, L.Pairwise (fun a b => Apart K (sites a) (sites b)) →
    μ.P {ω | ω ∈ E ∧ ∀ a ∈ L, sites a ⊆ X ω} ≤ (L.map price).prod

structure FixedAnchor (P : World) (S : Finset ℕ) (i : ℕ) where
  n : ℕ
  d : ℕ
  t : ℕ
  q : ℕ
  x : Fin q → ℕ
  valid : Anchored P S S i n d t x

structure FixedMixed (P : World) (S : Finset ℕ) (i : ℕ) where
  Y : Finset ℕ
  Z : Finset ℕ
  inside : Y ⊆ S
  bound : Y.card ≤ 2^(32*i)
  full : Set.InjOn (P.phase.slow (epoch P.B i)) ↑Y
  nested : Z ⊆ Y
  fair : Set.InjOn (P.refined i) ↑Z

structure FixedSeed (P : World) (S : Finset ℕ) (J : ℕ) where
  Y : Finset ℕ
  inside : Y ⊆ S
  full : Set.InjOn (P.phase.slow J) ↑Y

variable {P : World} {S : Finset ℕ} {i J : ℕ}

def FixedAnchor.sites (a : FixedAnchor P S i) :=
  univ.biUnion fun j : Fin a.q => (range a.n).image fun t => a.x j+t*a.d

def FixedAnchor.price (a : FixedAnchor P S i) := anchorPrice i a.q 32

def FixedMixed.price (a : FixedMixed P S i) :=
  2*(1/2:ℝ)^a.Z.card * Real.exp (-mixedRate (epoch P.B i)*(a.Y.card-a.Z.card:ℕ))

def FixedSeed.price (a : FixedSeed P S J) :=
  Real.exp (-(finalRate (budget J) J/8) * a.Y.card)

def PayAnchors (μ : Law Ω) (E : Set Ω) (X : Ω → Finset ℕ) (P : World)
    (S : Finset ℕ) (i : ℕ) :=
  Simultaneous μ E X (P.refined i) (FixedAnchor.sites (S := S) (P := P) (i := i)) FixedAnchor.price

def PayMixed (μ : Law Ω) (E : Set Ω) (X : Ω → Finset ℕ) (P : World)
    (S : Finset ℕ) (i : ℕ) :=
  Simultaneous μ E X (P.refined i) (FixedMixed.Y (S := S) (P := P) (i := i)) FixedMixed.price

def PaySeed (μ : Law Ω) (E : Set Ω) (X : Ω → Finset ℕ) (P : World)
    (S : Finset ℕ) (J : ℕ) :=
  Simultaneous μ E X (P.refined J) (FixedSeed.Y (S := S) (P := P) (J := J)) FixedSeed.price

end
end Erdos1183.Terminal.Run
