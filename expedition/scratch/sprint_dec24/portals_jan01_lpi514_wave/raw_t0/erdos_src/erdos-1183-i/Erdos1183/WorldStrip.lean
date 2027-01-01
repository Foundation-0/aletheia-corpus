import Erdos1183.WorldStage

/-! Seed addresses for the initial word at each origin. A footprint
indexes every independent bit read at a site, including collateral
observations from a different original band. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}

structure Strip (P : World) (S L : Finset ℕ) (ι : Type*) where
  gpin : ℕ → ℕ → ι
  base : (ι → Bool) → ℕ → ℕ → Bool
  support : ℕ → ℕ → Finset ι
  footprint : ℕ → Finset ι
  read : ∀ i ∈ L, ∀ x ∈ S, Reads (κ := fun _ => Bool) (support i x) (fun f => base f i x)
  kept : ∀ i ∈ L, ∀ x ∈ S, support i x ⊆ footprint x
  marked : ∀ i ∈ L, ∀ x ∈ S, gpin i x ∈ footprint x
  free : ∀ i ∈ L, ∀ x ∈ S, ∀ y ∈ S, gpin i x ∉ support i y
  main : ∀ i ∈ L, ∀ x ∈ S, ∀ y ∈ S, gpin i x ∈ footprint y →
    P.phase.main i x = P.phase.main i y
  same : ∀ i ∈ L, ∀ x ∈ S, ∀ y ∈ S, P.refined i x = P.refined i y → gpin i x = gpin i y

namespace Strip
variable (a : Strip P S L ι)

structure Realizes (a : Strip P S L ι) (read : (ι → Bool) → Record) (p : Bank ι) : Prop where
  fair : ∀ i ∈ L, ∀ x ∈ S, (p (a.gpin i x)).1 = 1/2
  start : ∀ f i, i ∈ L → ∀ x ∈ S,
    (read f).incoming P i x = (a.base f i x ^^ f (a.gpin i x))

theorem match_sign (hi : i ∈ L) (hx : x ∈ S) (hy : y ∈ S) (he : a.gpin i x = a.gpin i y) :
    P.phase.main i x = P.phase.main i y :=
  a.main i hi x hx y hy (he.symm ▸ a.marked i hi y hy)

end Strip
end World
end
end Erdos1183
