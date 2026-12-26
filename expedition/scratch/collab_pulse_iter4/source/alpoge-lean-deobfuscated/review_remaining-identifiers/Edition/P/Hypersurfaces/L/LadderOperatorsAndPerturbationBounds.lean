/- Reading edition
Defines commutation and anticommutation operator structures, rapidly decaying sequence
coordinates, spectral split data, and small differential perturbation structures, and
states existence, coercive surjectivity, harmonic transport, and cubic-error norm and
pairing estimates.
-/

import Mathlib

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace SmoothHypersurfaces2.OperatorModel

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

def IsAdjointPair2 (X Y : Module.End ℂ S) : Prop := ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, Y v⟫_ℂ

theorem IsAdjointPair2.symm {X Y : Module.End ℂ S} (h : IsAdjointPair2 X Y) : IsAdjointPair2 Y X := fun u v => by
  rw [← inner_conj_symm, ← h v u, inner_conj_symm]

section DoubleComplex
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure LadderCutoffAlgebra (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  adj : ∀ i, IsAdjointPair2 (c i) (c' i)
  comm : ∀ i j, Commute (c i) (c j)
  comm' : ∀ i j, Commute (c' i) (c' j)
  anticomm : ∀ i j, c i * c' j - c' j * c i = if i = j then 1 else 0
  symm : ∀ k, IsAdjointPair2 (π k) (π k)
  idem : ∀ j k, j ≤ k → π j * π k = π j ∧ π k * π j = π j
  zero : π 0 = 0
  shift : ∀ i k, c i * π (k + 1) = π k * c i
  shift' : ∀ i k, c' i * π k = π (k + 1) * c' i

structure LadderCutoffTopology (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  fin : ∀ k, FiniteDimensional ℂ (LinearMap.range (π k))
  lim : ∀ u, Tendsto (fun k => π k u) atTop (𝓝 u)
  cutoffTail : ∀ (k : ℕ) u, k * ‖u - π k u‖ ^ 2 ≤ ∑ i, ‖c i u‖ ^ 2
  cyc : ∀ W : Submodule ℂ S, (∀ w, (∀ i, c i w = 0) → w ∈ W) → (∀ i, ∀ u ∈ W, c' i u ∈ W) → ∀ k u, π k u ∈ W

def LadderCompactness2 (c : ι → Module.End ℂ S) : Prop := ∀ u : ℕ → S, (∃ B, ∀ k, ‖u k‖ ≤ B) →
  (∀ i (j : ℕ), ∃ B, ∀ k, ‖(c i ^ j) (u k)‖ ≤ B) → ∃ (v : S) (σ : ℕ → ℕ), StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 v)

structure AnticommLadderAlgebra (e e' : ι → Module.End ℂ S) : Prop where
  adj : ∀ i, IsAdjointPair2 (e i) (e' i)
  anti : ∀ i j, e i * e j + e j * e i = 0
  anticommDual : ∀ i j, e' i * e' j + e' j * e' i = 0
  isActiveSlot : ∀ i j, e i * e' j + e' j * e i = if i = j then 1 else 0

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure RapidDecayCoords (co : S →ₗ[ℂ] (ι → ℕ) → V) : Prop where
  inner : ∀ u v, HasSum (fun α => ⟪co u α, co v α⟫_ℂ) ⟪u, v⟫_ℂ
  range : ∀ f, (∃ u, co u = f) ↔ ∀ j : ℕ, Summable fun α : ι → ℕ => (1 + ∑ i, (α i : ℝ)) ^ j * ‖f α‖ ^ 2

structure CoordLadderAction (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) : Prop where
  down : ∀ i u α, co (c i u) α = ((Real.sqrt ((α i : ℝ) + 1) : ℝ) : ℂ) • co u (α + Pi.single i 1)
  up : ∀ i u α, co (c' i u) α = ((Real.sqrt (α i : ℝ) : ℝ) : ℂ) • co u (α - Pi.single i 1)
  cut : ∀ k u α, co (π k u) α = if ∑ i, α i < k then co u α else 0

end DoubleComplex

def RapidDecaySpaceExists : Prop := ∀ (ι V : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V],
  ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : InnerProductSpace ℂ S) (co : S →ₗ[ℂ] (ι → ℕ) → V), RapidDecayCoords co

def RapidDecayOperatorsExist : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V), RapidDecayCoords co →
  Function.Injective co ∧ (∃ c c' π, CoordLadderAction co c c' π) ∧
    ∀ T : Module.End ℂ V, ∃ X : Module.End ℂ S, ∀ u α, co (X u) α = T (co u α)

def CoordActionImpliesAlgebra : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V) (c c' : ι → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S), RapidDecayCoords co → CoordLadderAction co c c' π → LadderCutoffAlgebra c c' π

def CoordActionImpliesTopology : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), RapidDecayCoords co → CoordLadderAction co c c' π → LadderCutoffTopology c c' π

def CoordActionImpliesCompact : Prop := ∀ (ι V S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (ι → ℕ) → V)
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S), RapidDecayCoords co → CoordLadderAction co c c' π → LadderCompactness2 c

def ModelExistenceStatement : Prop := ∀ (κ V S : Type) [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] (co : S →ₗ[ℂ] (κ ⊕ κ → ℕ) → V) (c c' : κ ⊕ κ → Module.End ℂ S)
  (π : ℕ → Module.End ℂ S) (v : V), RapidDecayCoords co → CoordLadderAction co c c' π → ∃ l : S →ₗ[ℂ] ℂ,
    (∀ u, HasSum (fun α : κ → ℕ => ⟪v, co u (Sum.elim α α)⟫_ℂ) (l u)) ∧ ∀ i u, l (c (.inr i) u) = l (c' (.inl i) u)

def AnticommRepExists : Prop := ∀ n : ℕ, ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
  (_ : FiniteDimensional ℂ V) (e e' : Fin n ⊕ Fin n → Module.End ℂ V) (v : V), AnticommLadderAlgebra e e' ∧ ‖v‖ = 1 ∧
    ∀ i, e' (.inl i) v = 0 ∧ e (.inr i) v = 0

def CutoffCoerciveSurjectivity : Prop := ∀ (ι S : Type) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  (c c' : ι → Module.End ℂ S) (π : ℕ → Module.End ℂ S) (Q : Module.End ℂ S) (B : Set (Module.End ℂ S)),
  LadderCutoffAlgebra c c' π → LadderCutoffTopology c c' π → LadderCompactness2 c → IsAdjointPair2 Q Q → Q ∈ B → (∀ i, c i ∈ B) →
  (∀ X ∈ B, ∀ i, c i * X - X * c i ∈ B ∧ c' i * X - X * c' i ∈ B) → (∀ X ∈ B, ∃ C, ∀ u, ‖X u‖ ≤ C * (‖u‖ + ‖Q u‖)) →
    ∃ (m : ℕ) (C : ℝ), (∀ u, ‖u‖ ≤ C * (‖Q u‖ + ‖π m u‖)) ∧ Function.Surjective (Q * Q + π m : Module.End ℂ S)

variable (S) in
structure HodgeData where
  (D D' H G : Module.End ℂ S)
  γ : ℝ
  nonneg10 : 0 ≤ γ
  adj : IsAdjointPair2 D D'
  sq : D * D = 0
  sq' : D' * D' = 0
  eigen : IsAdjointPair2 H H
  adjShift : IsAdjointPair2 G G
  split : H + (D * D' + D' * D) * G = 1
  pairMap3 : D * H = 0
  pairEq : D' * H = 0
  HD : H * D = 0
  hHD : H * D' = 0
  hMulZero : H * G = 0
  comm : ∀ X, Commute X (D * D' + D' * D) → Commute X H ∧ Commute X G
  fin : FiniteDimensional ℂ (LinearMap.range H)
  remainderBound : ∀ u, ‖u - H u‖ ≤ γ * (‖D u‖ + ‖D' u‖)

def HodgeDataExistence : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (D D' π : Module.End ℂ S) (C : ℝ),
  IsAdjointPair2 D D' → D * D = 0 → IsAdjointPair2 π π → π * π = π → FiniteDimensional ℂ (LinearMap.range π) →
  (∀ u, ‖u‖ ≤ C * (‖(D + D') u‖ + ‖π u‖)) → Function.Surjective ((D + D') * (D + D') + π : Module.End ℂ S) →
    ∃ h : HodgeData S, h.D = D ∧ h.D' = D'

def graphNorm (D D' : Module.End ℂ S) (u : S) : ℝ := ‖u‖ + ‖D u‖ + ‖D' u‖

structure TwinDiffOperators (D D' P P' : Module.End ℂ S) : Prop where
  adj : IsAdjointPair2 D D'
  sq : D * D = 0
  adjoints : IsAdjointPair2 P P'
  hSquare : P * P = 0
  sq' : D' * D' = 0
  hPSqPrime : P' * P' = 0
  hAnticommDP : D * P + P * D = 0
  hDPPrime : D * P' + P' * D = 0
  hDPrimeP : D' * P + P * D' = 0
  hDPrimePPrime : D' * P' + P' * D' = 0
  hAnticommEq : P * P' + P' * P = D * D' + D' * D

structure NilpotentCommutatorRelations (D D' P P' x x' A A' : Module.End ℂ S) : Prop where
  adj : IsAdjointPair2 x x'
  normal : Commute x x'
  adjointPair : IsAdjointPair2 A A'
  hCommDX : Commute D x
  hCommDPrime : Commute D' x'
  hCommPPrimeX : Commute P' x
  hCommPxPrime : Commute P x'
  hACommutator : A = P * x - x * P
  hAEqPrime : A' = x' * P' - P' * x'
  hASq : A * A = 0
  hASqPrime : A' * A' = 0

structure SmallDiffPerturbation (h h₁ : HodgeData S) (P P' x x' A A' : Module.End ℂ S) (δ : ℝ) : Prop where
  kahler : TwinDiffOperators h.D h.D' P P'
  shift : NilpotentCommutatorRelations h.D h.D' P P' x x' A A'
  decompLeft : h₁.D = h.D + A
  decomp : h₁.D' = h.D' + A'
  nonneg : 0 ≤ δ
  small : δ ≤ 1 / 4
  bound : ∀ u, (h.γ + 1) * ‖A u‖ ≤ δ * graphNorm h.D h.D' u
  bound' : ∀ u, (h.γ + 1) * ‖A' u‖ ≤ δ * graphNorm h.D h.D' u

def HodgeData.swap3 (h : HodgeData S) : HodgeData S where
  D := h.D'
  D' := h.D
  H := h.H
  G := h.G
  γ := h.γ
  nonneg10 := h.nonneg10
  adj := h.adj.symm
  sq := h.sq'
  sq' := h.sq
  eigen := h.eigen
  adjShift := h.adjShift
  split := by rw [add_comm (h.D' * h.D)]; exact h.split
  pairMap3 := h.pairEq
  pairEq := h.pairMap3
  HD := h.hHD
  hHD := h.HD
  hMulZero := h.hMulZero
  comm := fun X hX => h.comm X (by rwa [add_comm] at hX)
  fin := h.fin
  remainderBound := fun u => by rw [add_comm]; exact h.remainderBound u

theorem SmallDiffPerturbation.swap3 {h h₁ : HodgeData S} {P P' x x' A A' : Module.End ℂ S} {δ : ℝ} (N : SmallDiffPerturbation h h₁ P P' x x' A A' δ) :
    SmallDiffPerturbation h.swap3 h₁.swap3 P' P (-x') (-x) A' A δ where
  kahler := ⟨N.kahler.adj.symm, N.kahler.sq', N.kahler.adjoints.symm, N.kahler.hPSqPrime, N.kahler.sq, N.kahler.hSquare,
    N.kahler.hDPrimePPrime, N.kahler.hDPrimeP, N.kahler.hDPPrime, N.kahler.hAnticommDP, by
      rw [add_comm, N.kahler.hAnticommEq, add_comm]; rfl⟩
  shift := ⟨fun u v => by simp [N.shift.adj.symm u v], N.shift.normal.symm.neg_left.neg_right, N.shift.adjointPair.symm,
    N.shift.hCommDPrime.neg_right, N.shift.hCommDX.neg_right, N.shift.hCommPxPrime.neg_right, N.shift.hCommPPrimeX.neg_right,
    by rw [N.shift.hAEqPrime]; noncomm_ring, by rw [N.shift.hACommutator]; noncomm_ring, N.shift.hASqPrime, N.shift.hASq⟩
  decompLeft := N.decomp
  decomp := N.decompLeft
  nonneg := N.nonneg
  small := N.small
  bound := fun u => by have := N.bound' u; simp only [graphNorm, HodgeData.swap3] at this ⊢; linarith
  bound' := fun u => by have := N.bound u; simp only [graphNorm, HodgeData.swap3] at this ⊢; linarith

def HodgeData.term (h : HodgeData S) (A : Module.End ℂ S) (k : ℕ) : Module.End ℂ S := (-(h.D' * h.G * A)) ^ k

def HasProjectedSeriesLimit (h h₁ : HodgeData S) (A : Module.End ℂ S) (β w : S) : Prop :=
  Tendsto (fun N => h₁.H (∑ k ∈ Finset.range N, h.term A k β)) atTop (𝓝 w)

def HarmonicTermRecurrenceAndBounds : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : HodgeData S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), SmallDiffPerturbation h h₁ P P' x x' A A' δ → ∀ β, h.H β = β →
  (∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) ∧ h.D' (h.term A k β) = 0 ∧ h.H (h.term A (k + 1) β) = 0 ∧
    graphNorm h.D h.D' (h.term A k β) ≤ δ ^ k * ‖β‖) ∧ ‖h.term A 1 β‖ ^ 2 = ‖x β‖ ^ 2 - ‖h.H (x β)‖ ^ 2

def HarmonicTransportExists : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : HodgeData S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), SmallDiffPerturbation h h₁ P P' x x' A A' δ →
  (∃ U : Module.End ℂ S, ∀ β, h.H β = β → HasProjectedSeriesLimit h h₁ A β (U β) ∧ h₁.H (U β) = U β) ∧
    ∀ u, h₁.H u = u → h.H u = 0 → u = 0

def TransportNormUpperBound : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : HodgeData S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), SmallDiffPerturbation h h₁ P P' x x' A A' δ → ∀ β w, h.H β = β → HasProjectedSeriesLimit h h₁ A β w →
    ‖w‖ ^ 2 ≤ ‖β‖ ^ 2 + ‖h.H (x' β)‖ ^ 2 - ‖h.H (x β)‖ ^ 2 + 20 * δ ^ 3 * ‖β‖ ^ 2

def iteratedCorrection (K A y : Module.End ℂ S) : Module.End ℂ S :=
  y - (y * K * A + A * K * y) + (y * K * A * K * A + A * K * y * K * A + A * K * A * K * y)

def DualTransportErrorBound : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h h₁ : HodgeData S)
  (P P' x x' A A' : Module.End ℂ S) (δ : ℝ), SmallDiffPerturbation h h₁ P P' x x' A A' δ → ∀ β β' w w', h.H β = β → h.H β' = β' →
  HasProjectedSeriesLimit h h₁ A β w → HasProjectedSeriesLimit h.swap3 h₁.swap3 A' β' w' → ⟪w', w⟫_ℂ = ⟪β', β⟫_ℂ ∧
    ∀ (y : Module.End ℂ S) (c : ℝ), Commute y h₁.D → (∀ u v, ‖⟪v, y u⟫_ℂ‖ ≤ c * graphNorm h.D h.D' v * graphNorm h.D h.D' u) →
      ‖⟪w', y w⟫_ℂ - ⟪β', iteratedCorrection (h.D' * h.G) A y β⟫_ℂ‖ ≤ 20 * c * δ ^ 3 * ‖β'‖ * ‖β‖

end SmoothHypersurfaces2.OperatorModel
