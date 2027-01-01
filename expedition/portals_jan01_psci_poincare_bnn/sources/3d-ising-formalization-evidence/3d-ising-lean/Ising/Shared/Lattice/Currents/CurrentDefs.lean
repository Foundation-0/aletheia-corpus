import Ising.Shared.Foundations.GibbsModel

/-!
# Random currents on a finite graph: definitions

Verbatim from `Challenge_full.lean` (section "Random currents, avoidance probability and the
doubling shells"): the Ising expectation on a finite graph, currents, their sources and traced
graph, and the double random current weight and probability.
-/

open Filter Topology

namespace Ising3D

noncomputable section

/-- `σ_x σ_y` on the unordered pair `e = s(x, y)`. -/
def pairSpin {V : Type*} [DecidableEq V] (S : Finset V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦ spin S x * spin S y, fun _ _ ↦ mul_comm _ _⟩

/-- The Ising expectation `⟨A⟩` on the finite graph with vertex set `Vs`, bond set `E` and
couplings `J`, at zero field. -/
def graphGibbs {V : Type*} [DecidableEq V] (Vs : Finset V) (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (A : Finset V → ℝ) : ℝ :=
  (∑ S ∈ Vs.powerset, A S * Real.exp (∑ e ∈ E, J e * pairSpin S e)) /
    ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, J e * pairSpin S e)

/-- The weight `w(n) = ∏_e J_e^{n_e} / n_e!` of a current `n` on the bonds `E`. -/
def currentWeight {V : Type*} (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (n : E → ℕ) : ℝ :=
  ∏ e : E, J e ^ n e / ((n e).factorial : ℝ)

/-- The sources `∂n` of a current: the vertices of odd degree. -/
def currentSources {V : Type*} (E : Finset (Sym2 V)) (n : E → ℕ) : Set V :=
  {v | Odd (∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e)}

/-- The graph traced by a current: the bonds `e` with `n_e > 0`. -/
def currentGraph {V : Type*} (E : Finset (Sym2 V)) (n : E → ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ h : e ∈ E, 0 < n ⟨e, h⟩}

/-- The double-current weight `Σ_{∂n₁ = A, ∂n₂ = B} w(n₁) w(n₂) 1[P(n₁ + n₂)]` of an event `P`
of the union of the two currents. -/
def doubleCurrentWeight {V : Type*} (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A B : Set V)
    (P : SimpleGraph V → Prop) : ℝ :=
  ∑' p : (E → ℕ) × (E → ℕ),
    Set.indicator {p : (E → ℕ) × (E → ℕ) | currentSources E p.1 = A ∧
        currentSources E p.2 = B ∧ P (currentGraph E (p.1 + p.2))}
      (fun p ↦ currentWeight E J p.1 * currentWeight E J p.2) p

/-- The double random current probability `P^{A,B}[P]`. -/
def doubleCurrentProb {V : Type*} (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A B : Set V)
    (P : SimpleGraph V → Prop) : ℝ :=
  doubleCurrentWeight E J A B P / doubleCurrentWeight E J A B fun _ ↦ True

end

end Ising3D
