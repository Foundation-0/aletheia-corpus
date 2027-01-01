import Ising.Shared.Consequences.Correlations.Switching
import Ising.Shared.Lattice.Graphs.GraphGriffiths
import Ising.Shared.Criticality.InfraredBounds.Definitions

/-!
# Random-current responses: definitions

Definitions of the module `curResp_` (random-current responses, edge deletion, four-source
channels and the square cavity), covering the claims P2-CURRENT-RESPONSE-v1,
P2-EDGE-DELETION-v1, P2-PLAQUETTE-CROSSING-v1, P2-CUBE-PAIRING-v1 and P1-CAVITY-v1 of the
upstream package. Setting: a finite graph with vertex set `Vs`, bond set `E` (no loops, ends in
`Vs`), nonnegative couplings `J`, zero field; correlations are `graphGibbs`, currents and
double currents are those of `CurrentDefs.lean`.

* `curResp_corr`, `curResp_Zspin`: the correlation `⟨σ_A⟩` and the spin partition function.
* `curResp_pivotal`, `curResp_oddPivotal`, `curResp_pivCount`, `curResp_meanPiv`: pivotal bonds
  of the traced graph, their `A`-odd version, their number and its mean under `P^{ab,∅}`.
* `curResp_weightF`, `curResp_singleF`: double and single current sums of a test function.
* `curResp_chan`, `curResp_split`, `curResp_allConn`: the normalised four-source channels.
* `curResp_bdry`: the boundary (odd-degree vertices) of a set of bonds.
* `curResp_corner`, `curResp_holedTorus`: the elementary plaquette of the torus `(ℤ/L)³` and
  the torus with the four bonds of this plaquette removed.
* `curResp_cubeEdges`, `curResp_cubeTerm`: the cube `{0,1}³` and its alternating terminals.
* `curResp_shift`, `curResp_C`, `curResp_vec`: the shift operators on functions of subsets of
  the four terminals, the perimeter operator and the square-symmetric source vectors.
-/

open Filter Topology

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- The correlation `c_A = ⟨σ_A⟩` of the finite graph. -/
def curResp_corr (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Finset V) : ℝ :=
  graphGibbs Vs E J fun S ↦ ∏ x ∈ A, spin S x

/-- The spin partition function `Σ_σ exp(Σ_e J_e σ_e)` of the finite graph. -/
def curResp_Zspin (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) : ℝ :=
  ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, J e * pairSpin S e)

/-- `f` is pivotal for `a ↔ b` in the support graph `G`: `f` is an edge of `G` and removing it
disconnects `a` from `b`. -/
def curResp_pivotal (a b : V) (f : Sym2 V) (G : SimpleGraph V) : Prop :=
  f ∈ G.edgeSet ∧ ¬ (G.deleteEdges {f}).Reachable a b

open Classical in
/-- `f = s(u, v)` is `A`-odd pivotal in `G`: a bridge of `G` such that the side of `u` contains
an odd number of vertices of `A`. -/
def curResp_oddPivotal (A : Finset V) (f : Sym2 V) (G : SimpleGraph V) : Prop :=
  f ∈ G.edgeSet ∧ ∃ u v : V, f = s(u, v) ∧ ¬ (G.deleteEdges {f}).Reachable u v ∧
    Odd (A.filter fun x ↦ (G.deleteEdges {f}).Reachable u x).card

open Classical in
/-- The number `B_{ab}` of bonds of `E` pivotal for `a ↔ b` in `G`. -/
def curResp_pivCount (E : Finset (Sym2 V)) (a b : V) (G : SimpleGraph V) : ℕ :=
  (E.filter fun f ↦ curResp_pivotal a b f G).card

/-- The mean pivotal count `b_G(a, b) = Σ_f P^{ab,∅}(f pivotal)`. -/
def curResp_meanPiv (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (a b : V) : ℝ :=
  ∑ f ∈ E, doubleCurrentProb E J {a, b} ∅ (curResp_pivotal a b f)

/-- The double-current sum `Σ_{∂n₁ = A, ∂n₂ = B} w(n₁) w(n₂) F(n₁ + n₂)` of a test function `F`
of the total current. -/
def curResp_weightF (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A B : Set V)
    (F : (E → ℕ) → ℝ) : ℝ :=
  ∑' p : (E → ℕ) × (E → ℕ),
    Set.indicator {p : (E → ℕ) × (E → ℕ) | currentSources E p.1 = A ∧ currentSources E p.2 = B}
      (fun p ↦ currentWeight E J p.1 * currentWeight E J p.2 * F (p.1 + p.2)) p

/-- The single-current sum `Σ_{∂n = A} w(n) F(n)`. -/
def curResp_singleF (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Set V) (F : (E → ℕ) → ℝ) :
    ℝ :=
  ∑' n : E → ℕ, Set.indicator {n : E → ℕ | currentSources E n = A}
    (fun n ↦ currentWeight E J n * F n) n

/-- The normalised four-source channel `W^{1234,∅}[P] / Z_∅²`. -/
def curResp_chan (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (v : Fin 4 → V)
    (P : SimpleGraph V → Prop) : ℝ :=
  doubleCurrentWeight E J {v 0, v 1, v 2, v 3} ∅ P / currentSum E J ∅ ^ 2

/-- The pair channel `x y | z w`: `x ↔ y`, `z ↔ w`, and `x ↮ z`. -/
def curResp_split (x y z w : V) (G : SimpleGraph V) : Prop :=
  G.Reachable x y ∧ G.Reachable z w ∧ ¬ G.Reachable x z

/-- All four terminals connected. -/
def curResp_allConn (v : Fin 4 → V) (G : SimpleGraph V) : Prop :=
  G.Reachable (v 0) (v 1) ∧ G.Reachable (v 0) (v 2) ∧ G.Reachable (v 0) (v 3)

open Classical in
/-- The boundary `∂T` (odd-degree vertices) of a set `T` of bonds. -/
def curResp_bdry (Vs : Finset V) (T : Finset (Sym2 V)) : Finset V :=
  Vs.filter fun x ↦ Odd (T.filter fun f ↦ x ∈ f).card

/-- The four corners `0, e₀, e₀ + e₁, e₁` of the elementary plaquette of the torus. -/
def curResp_corner (L : ℕ) : Fin 4 → InfraSite L :=
  ![0, infraUnit L 0, infraUnit L 0 + infraUnit L 1, infraUnit L 1]

/-- The bonds of the torus with the four edges of the elementary plaquette removed. -/
def curResp_holedTorus (L : ℕ) [NeZero L] : Finset (Sym2 (InfraSite L)) :=
  infraEdges L \ {s(curResp_corner L 0, curResp_corner L 1),
    s(curResp_corner L 1, curResp_corner L 2), s(curResp_corner L 2, curResp_corner L 3),
    s(curResp_corner L 3, curResp_corner L 0)}

/-- The twelve bonds of the cube `{0,1}³`, vertices numbered `4x + 2y + z`. -/
def curResp_cubeEdges : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(0, 2), s(0, 4), s(1, 3), s(1, 5), s(2, 3), s(2, 6), s(3, 7), s(4, 5), s(4, 6),
    s(5, 7), s(6, 7)}

/-- The alternating terminals `(0,0,0), (1,1,0), (1,0,1), (0,1,1)` of the cube. -/
def curResp_cubeTerm : Fin 4 → Fin 8 := ![0, 6, 5, 3]

/-- The shift `(J_T W)(S) = W(S △ T)` on functions of subsets of the four terminals. -/
def curResp_shift (T : Finset (Fin 4)) (W : Finset (Fin 4) → ℝ) : Finset (Fin 4) → ℝ :=
  fun S ↦ W (symmDiff S T)

/-- The perimeter operator `C = J₀₁ + J₁₂ + J₂₃ + J₃₀`. -/
def curResp_C (W : Finset (Fin 4) → ℝ) : Finset (Fin 4) → ℝ :=
  fun S ↦ curResp_shift {0, 1} W S + curResp_shift {1, 2} W S + curResp_shift {2, 3} W S +
    curResp_shift {3, 0} W S

/-- The square-symmetric source vector with entries `x` (empty), `a` (adjacent pairs),
`b` (diagonal pairs), `c` (all four), and `0` on odd sets. -/
def curResp_vec (x a b c : ℝ) : Finset (Fin 4) → ℝ := fun S ↦
  if S = ∅ then x else if S.card = 4 then c
  else if S = {0, 2} ∨ S = {1, 3} then b else if S.card = 2 then a else 0

end

end Ising3D
