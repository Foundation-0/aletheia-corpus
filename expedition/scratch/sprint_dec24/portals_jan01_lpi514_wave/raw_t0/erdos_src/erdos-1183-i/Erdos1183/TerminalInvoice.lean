import Erdos1183.TerminalTensor
import Erdos1183.TerminalFlavor
import Erdos1183.TreeTop

/-! The local price of a failing vote and its use on an arbitrary
finite collection. The realized support may depend on the outcome. -/

namespace Erdos1183.Terminal.Run
open Finset Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {Ω ι : Type} [Fintype Ω] {μ : Law Ω} {E B : Set Ω} {X : Ω → Finset ℕ}
variable {K N C D i m : ℕ} {F : Profile K} {A : Tree.Compare.Clock.Setup F}
variable {S U : Finset ℕ} {P : World} {b : Bool} {f : Flavor}

structure Envelope (P : World) (S U : Finset ℕ) (N C c n : ℕ) : Prop where
  within : U ⊆ range (N+1)
  size : U.card ≤ n^c
  width : n ≤ N+1
  localEdge : Anchor.Collar P S U n (idx n-C)
  tierEdge : Anchor.TierCollar P S U N (idx n-C)

def Object (P : World) (S : Finset ℕ) (i : ℕ) : Flavor → Type
  | .mixed => FixedMixed P S i
  | .anchor => FixedAnchor P S i
  | .seed => FixedSeed P S i

def Flavor.support (P : World) (S : Finset ℕ) (i : ℕ) :
    (f : Flavor) → Object P S i f → Finset ℕ
  | .mixed => FixedMixed.Y
  | .anchor => FixedAnchor.sites
  | .seed => FixedSeed.Y

def Flavor.fee (P : World) (S : Finset ℕ) (i : ℕ) :
    (f : Flavor) → Object P S i f → ℝ
  | .mixed => FixedMixed.price
  | .anchor => FixedAnchor.price
  | .seed => FixedSeed.price

theorem Flavor.nonneg (f : Flavor) (a : Object P S i f) : 0 ≤ f.fee P S i a := by
  cases f
  · change 0 ≤ FixedMixed.price _
    unfold FixedMixed.price
    positivity
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le

def Paid (μ : Law Ω) (E : Set Ω) (X : Ω → Finset ℕ) (P : World)
    (S : Finset ℕ) (i : ℕ) (f : Flavor) :=
  Simultaneous μ E X (P.refined i) (f.support P S i) (f.fee P S i)

def UnitPrice (A : Tree.Compare.Clock.Setup F) (P : World) (S : Finset ℕ)
    (N C D m : ℕ) :=
  ∀ {Ω : Type} [Fintype Ω] (μ : Law Ω) (E : Set Ω) (X : Ω → Finset ℕ) (U : Finset ℕ)
    (b : Bool) (f : Flavor) (i : ℕ), ValidFlavor P C f i m →
    Envelope P S U N C (F.c+3) m →
    (∀ ω ∈ E, X ω ⊆ U) →
    (∀ ω ∈ E, Remote.Truncated P.book P.top (padAt m) (X ω)) →
    (∀ ω ∈ E, Bad A P S N C b f i m (X ω)) →
    (∀ a, μ.P {ω | ω ∈ E ∧ f.support P S i a ⊆ X ω} ≤ f.fee P S i a) →
    μ.P E ≤ 1/(m:ℝ)^D

omit [Fintype Ω] in
theorem lifted_property {g : Finset ℕ → Prop} (hb : B ⊆ E) (h : ∀ ω ∈ E, g (X ω)) :
    ∀ ω ∈ lifted B, g (liftedX X ω) := by
  rintro _ ⟨ω,hω,rfl⟩
  exact h _ (hb hω)

theorem UnitPrice.stable (h : UnitPrice A P S N C D m)
    (hv : ValidFlavor P C f i m) (hu : Envelope P S U N C (F.c+3) m)
    (hx : ∀ ω ∈ E, X ω ⊆ U)
    (ht : ∀ ω ∈ E, Remote.Truncated P.book P.top (padAt m) (X ω))
    (hb : ∀ ω ∈ E, Bad A P S N C b f i m (X ω)) :
    StableBill (f.support P S i) (f.fee P S i) X E (1/(m:ℝ)^D) := by
  intro B he ν
  exact h ν _ _ U b f i hv hu
    (lifted_property (g := (· ⊆ U)) he hx)
    (lifted_property (g := Remote.Truncated P.book P.top (padAt m)) he ht)
    (lifted_property (g := Bad A P S N C b f i m) he hb)

theorem Paid.joint [Fintype ι] (hp : Paid μ B X P S i f)
    {n : ι → ℕ} {U : ι → Finset ℕ} {Y : ι → Ω → Finset ℕ}
    (h : ∀ j, UnitPrice A P S N C D (n j))
    (hv : ∀ j, ValidFlavor P C f i (n j))
    (hu : ∀ j, Envelope P S (U j) N C (F.c+3) (n j))
    (he : E ⊆ B)
    (ha : ∀ ω ∈ E, ∀ j, Y j ω ⊆ U j) (hx : ∀ ω ∈ E, ∀ j, Y j ω ⊆ X ω)
    (ht : ∀ ω ∈ E, ∀ j, Remote.Truncated P.book P.top (padAt (n j)) (Y j ω))
    (hb : ∀ ω ∈ E, ∀ j, Bad A P S N C b f i (n j) (Y j ω))
    (hd : ∀ ω ∈ E, ∀ j k, j ≠ k → Apart (P.refined i) (Y j ω) (Y k ω)) :
    μ.P E ≤ ∏ j, 1/(n j:ℝ)^D :=
  Simultaneous.tensor hp hx he f.nonneg hd
    (fun j => UnitPrice.stable (h j) (hv j) (hu j)
      (fun ω hω => ha ω hω j) (fun ω hω => ht ω hω j) (fun ω hω => hb ω hω j))

end
end Erdos1183.Terminal.Run
