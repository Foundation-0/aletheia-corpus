import Erdos1183.WorldCircuit
import Erdos1183.WorldFrozen

/-! The cutoff precedes signs A and trials B. D, U, V are exclusive
upper endpoints for signs, ordinary trials and supermask decisions.
The latter two can differ just before the ordinary round. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B D U V : ℕ} {α Ξ : Type*} {R : α → Record}

inductive Field
  | sign (i : ℕ)
  | trial (u l : ℕ)
  | mask (u : ℕ)
deriving DecidableEq

def Field.Same (P : World) (x y : ℕ) : Field → Prop
  | .sign i => P.refined i x = P.refined i y
  | .trial u l => P.phase.name u l x = P.phase.name u l y
  | .mask u => P.phase.name u 0 x = P.phase.name u 0 y

structure Pins (ι Y : Type*) where
  field : ι → Field
  home : ι → ℕ
  sign : ℕ → ℕ → ι
  trial : ℕ → ℕ → ℕ → ι
  bits : ℕ → ℕ → Finset ι
  hit : ℕ → ℕ → Set Y
  cost : ℕ → ℕ → ℝ

namespace Pins
variable (p : Pins ι Y)

def mark (P : World) (v : ι) (f : Field) (x : ℕ) :=
  p.field v = f ∧ f.Same P (p.home v) x

structure Signs (P : World) (S : Finset ℕ) (A D : ℕ) : Prop where
  tag : ∀ i, A ≤ i → i < D → ∀ x ∈ S, p.mark P (p.sign i x) (.sign i) x
  eq : ∀ i, A ≤ i → i < D → ∀ x ∈ S, ∀ y ∈ S,
    P.refined i x = P.refined i y → p.sign i x = p.sign i y

structure Trials (P : World) (S : Finset ℕ) (B U : ℕ) : Prop where
  tag : ∀ u, B ≤ u → u < U → ∀ l ≤ group u, ∀ x ∈ S, p.mark P (p.trial u l x) (.trial u l) x
  eq : ∀ u, B ≤ u → u < U → ∀ l ≤ group u, ∀ x ∈ S, ∀ y ∈ S,
    P.phase.name u l x = P.phase.name u l y → p.trial u l x = p.trial u l y

structure Masks (P : World) (S : Finset ℕ) (B V : ℕ) : Prop where
  tag : ∀ u, B ≤ u → u < V → ∀ x ∈ S, ∀ v ∈ p.bits u x,
    p.mark P v (.mask (epoch P.B u)) x
  eq : ∀ u, B ≤ u → u < V → ∀ x ∈ S, ∀ y ∈ S, P.phase.name u 0 x = P.phase.name u 0 y →
    p.bits u x = p.bits u y ∧ p.hit x u = p.hit y u

structure Valid (P : World) (S : Finset ℕ) (A B D U V : ℕ) : Prop where
  signs : p.Signs P S A D
  trials : p.Trials P S B U
  masks : p.Masks P S B V

def admits (y : Y) (f : ι → Bool) (u x : ℕ) : Bool :=
  decide (y ∈ p.hit x u ∧ f ∈ passes (p.bits u x))

structure Decoded (P : World) (S : Finset ℕ) (A B D U V : ℕ)
    (r : Record) (y : Y) (b : Bank ι) (read : (ι → Bool) → Record) : Prop where
  earlier : ∀ f, (read f).before A B = r
  sign : ∀ f i, A ≤ i → i < D → ∀ x ∈ S, (read f).signBit i x = f (p.sign i x)
  fair : ∀ i, A ≤ i → i < D → ∀ x ∈ S, (b (p.sign i x)).1 = 1/2
  trial : ∀ f u, B ≤ u → u < U → ∀ l ≤ group u, ∀ x ∈ S, (read f).trial u l x = f (p.trial u l x)
  rate : ∀ u, B ≤ u → u < U → ∀ l ≤ group u, ∀ x ∈ S,
    (b (p.trial u l x)).1 = gate (epoch P.B u) u (budget u) l
  cover : ∀ f u, B ≤ u → u < V → ∀ x ∈ S,
    (read f).super (epoch P.B u) x = p.admits y f u x
  price : ∀ u, B ≤ u → u < V → ∀ x ∈ S,
    (∏ k ∈ p.bits u x, (b k).1) * p.cost x u = Zrate (epoch P.B u)

structure Reserved [Fintype Y] (P : World) (S : Finset ℕ) (B V : ℕ) (μ : Law Y) : Prop where
  pos : ∀ x u, 0 < p.cost x u
  precise : ∀ I ⊆ S, ∀ f : ℕ → ℕ, (∀ x ∈ I, B ≤ f x ∧ f x < V) →
    Set.InjOn (fun x => (epoch P.B (f x),P.phase.name (f x) 0 x)) ↑I →
    μ.P {y | ∀ x ∈ I, y ∈ p.hit x (f x)} ≤ ∏ x ∈ I, 2*p.cost x (f x)
  rich : ∀ u, B ≤ u → u < V → ∀ I ⊆ S, Set.InjOn (P.phase.name u 0) ↑I →
    ∀ q : ℝ, 0 ≤ q → q ≤ Zrate (epoch P.B u) →
      μ.E (fun y => ∏ x ∈ I, (1 - q / p.cost x u * ind (p.hit x u) y)) ≤
        Real.exp (-(q / 2) * I.card)
  floor : ∀ u, B ≤ u → u < V → ∀ x ∈ S, Zrate (epoch P.B u) ≤ p.cost x u

theorem Reserved.selected [Fintype Y] {p : Pins ι Y} {μ : Law Y}
    (h : p.Reserved P S B V μ) (I : Finset ℕ) (hi : I ⊆ S) (hin : Set.InjOn P.baseName ↑I)
    (f : ℕ → ℕ) (hf : ∀ x ∈ I, B ≤ f x ∧ f x < V) :
    μ.P {y | ∀ x ∈ I, y ∈ p.hit x (f x)} ≤ ∏ x ∈ I, 2*p.cost x (f x) := by
  apply h.precise I hi f hf
  intro x hx y hy he
  apply hin hx hy
  obtain ⟨ht,hu⟩ := Prod.mk.inj he
  have hs := (Prod.mk.inj hu).1
  change P.book.W P.top (exacted (epoch P.B (f x))) (P.atPos x) =
    P.book.W P.top (exacted (epoch P.B (f y))) (P.atPos y) at hs
  rw [ht] at hs
  exact Layout.w_eq.mpr ((Layout.w_eq.mp hs).mono le_rfl le_rfl (Nat.zero_le _))

end Pins

end World
end
end Erdos1183
