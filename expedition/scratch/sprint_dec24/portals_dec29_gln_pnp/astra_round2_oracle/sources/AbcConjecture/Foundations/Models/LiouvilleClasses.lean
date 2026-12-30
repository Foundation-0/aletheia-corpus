module

public import AbcConjecture.Foundations.Models.Tensor

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

variable {V : Type} {X : V → Type}

abbrev E2 := EuclideanSpace ℝ (Fin 2)

structure Flat extends PFun E2 where
  eucl : ∀ p q, toPFun.d p q = dist p q

namespace Flat
variable (F : Flat)

instance instTopologicalSpace : TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance

def Homog : Prop := ∀ (x : Placed E2) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x

noncomputable def V1 {V : Type} [Fintype V] (y : V → E2) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2

end Flat

def PlaneMod (O : ThresholdClass) : Prop := ∃ F : Flat, F.Mod O

abbrev PlaneMod1 : Prop := PlaneMod ThresholdClass.any

def Flat.Approximable (F : Flat) (x : Placed E2) (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
      (∀ z, ∃ n : ℤ, pw m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (at' (y p) x.y) ≤ s * m)) ∧
    ∀ z, |(pw m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p

structure LiouvilleClass where
  K : Set Flat
  closed : IsClosed K
  homog : ∀ G ∈ K, G.Homog
  F : Flat
  mem : F ∈ K
  minimal : ∀ G ∈ K, G.Below F.toPFun → G = F
  liouville : ∀ (L : List (Placed E2)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
    ∀ (x : Placed E2) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.NatsLe N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.Approximable x S s H (C * N) → v - κ * N ≤ max s 0

end AbcFoundations
