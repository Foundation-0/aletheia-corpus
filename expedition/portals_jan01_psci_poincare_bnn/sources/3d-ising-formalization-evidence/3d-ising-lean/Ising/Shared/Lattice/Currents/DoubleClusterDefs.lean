import Ising.Shared.Lattice.Graphs.ReflectionGraph

/-!
# The double-cluster quotient: definitions and the local replica expansion

Upstream claim DOUBLE-CLUSTER-QUOTIENT-v1 (a finite identity on finite graphs). For a finite graph
`G = (Vs, E)` (vertices `Vs : Finset V`, edges `E : Finset (Sym2 V)` with endpoints in `Vs`) and a
coupling `K`, with the conventions of `graphGibbs` (a configuration is its set `S ⊆ Vs` of minus
spins, `pairSpin S e = σ_x σ_y` on `e = s(x, y)`):

* `quickDoubleCluster_Z Vs E K = Σ_σ exp (K Σ_{e ∈ E} σ_x σ_y)`, the unnormalised partition
  function (the denominator of `graphGibbs Vs E (fun _ ↦ K)`).
* `quickDoubleCluster_graph ω`, the graph `(V, ω)` of the open bonds `ω ⊆ E`;
  `quickDoubleCluster_comp ω x`, the component of `x`; `quickDoubleCluster_comps Vs ω`, the set
  `C(ω)` of components of `(Vs, ω)` (isolated vertices included), `k(ω)` its cardinality.
* `quickDoubleCluster_Zminus Vs E ω K = Σ_ρ exp (-K Σ_{e ∈ E} ρ_{C(x)} ρ_{C(y)})`, the
  antiferromagnetic partition function of the quotient `Q_ω = G/ω`: the sum is over the sign
  assignments `ρ` of the components, and every edge of `E` is kept (loops and parallel edges
  included), since the sum runs over the original edges.
* `quickDoubleCluster_weight Vs E ω K = 2^{k(ω)} (e^{4K} - 1)^{|ω|} e^{-K|E|} Z⁻_{Q_ω}(K)`, the
  weight `W_K(ω)`.
* `quickDoubleCluster_open K S S' e`, the opening probability of the bond `e` in the bond
  construction (`1 - e^{-4K}` if both replicas agree across `e`, `0` otherwise) and
  `quickDoubleCluster_joint E K S S' ω`, the joint weight of two replicas and a bond set.
* `quickDoubleCluster_const Vs ω`, the configurations that are constant on the components of
  `ω`; `quickDoubleCluster_lift Vs ω T`, the configuration with minus spins on the components
  in `T`; `quickDoubleCluster_afNum`, `quickDoubleCluster_afCorr`, the antiferromagnetic quotient
  correlation `c^{AF}_{C,D}`.

The local replica expansion (step 1 of the upstream proof): with `t = σ σ'`,
`e^{K s (1 + t)} = e^{-K (1 + t)} [1 + a 1{s = 1} 1{t = 1}]`, `a = e^{4K} - 1`, edge by edge. In
the bond-construction form: `quickDoubleCluster_joint_eq`, `quickDoubleCluster_sum_joint`.
-/

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-! ### Bond spins -/

/-- `pairSpin S s(x, y) = σ_x σ_y`. -/
theorem quickDoubleCluster_pairSpin_mk (S : Finset V) (x y : V) :
    pairSpin S s(x, y) = spin S x * spin S y := rfl

/-- Spins square to one. -/
theorem quickDoubleCluster_spin_mul_self (S : Finset V) (x : V) : spin S x * spin S x = 1 := by
  unfold spin
  split_ifs <;> norm_num

/-- A bond spin is `1` or `-1`. -/
theorem quickDoubleCluster_pairSpin_eq (S : Finset V) (e : Sym2 V) :
    pairSpin S e = 1 ∨ pairSpin S e = -1 := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [quickDoubleCluster_pairSpin_mk]
    unfold spin
    split_ifs <;> norm_num

/-- The bond spin of the product configuration `σ σ'` (symmetric difference of the sets of minus
spins) is the product of the bond spins. -/
theorem quickDoubleCluster_pairSpin_symmDiff (S T : Finset V) (e : Sym2 V) :
    pairSpin (symmDiff S T) e = pairSpin S e * pairSpin T e := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [quickDoubleCluster_pairSpin_mk, spin_symmDiff]
    ring

/-- The two spins of a bond agree iff the bond spin is `1`. -/
theorem quickDoubleCluster_pairSpin_eq_one_iff (S : Finset V) (x y : V) :
    pairSpin S s(x, y) = 1 ↔ (x ∈ S ↔ y ∈ S) := by
  rw [quickDoubleCluster_pairSpin_mk]
  unfold spin
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy] <;> norm_num

/-! ### Definitions -/

/-- The unnormalised zero-field Ising partition function `Z_G(K) = Σ_σ exp (K Σ_{e ∈ E} σ_x σ_y)`
of the graph `(Vs, E)`: the denominator of `graphGibbs Vs E (fun _ ↦ K)`. -/
noncomputable def quickDoubleCluster_Z (Vs : Finset V) (E : Finset (Sym2 V)) (K : ℝ) : ℝ :=
  ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, K * pairSpin S e)

/-- The graph `(V, ω)` of the open bonds. -/
def quickDoubleCluster_graph (ω : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (ω : Set (Sym2 V))

/-- Equality of components is decided classically. -/
noncomputable instance quickDoubleCluster_decEq (ω : Finset (Sym2 V)) :
    DecidableEq (quickDoubleCluster_graph ω).ConnectedComponent :=
  Classical.decEq _

/-- The component of the vertex `x` in the graph of the open bonds `ω`. -/
def quickDoubleCluster_comp (ω : Finset (Sym2 V)) (x : V) :
    (quickDoubleCluster_graph ω).ConnectedComponent :=
  (quickDoubleCluster_graph ω).connectedComponentMk x

/-- The set `C(ω)` of the components of `(Vs, ω)`, isolated vertices included. -/
noncomputable def quickDoubleCluster_comps (Vs : Finset V) (ω : Finset (Sym2 V)) :
    Finset (quickDoubleCluster_graph ω).ConnectedComponent :=
  Vs.image (quickDoubleCluster_comp ω)

/-- The antiferromagnetic partition function `Z⁻_{Q_ω}(K) = Σ_ρ exp (-K Σ_{e ∈ E} ρ_{C(x)}
ρ_{C(y)})` of the quotient of `(Vs, E)` by the components of `ω`. A sign assignment `ρ` of the
components is given by its set `T` of minus components; every edge of `E` contributes (loops and
parallel edges of the quotient are kept). -/
noncomputable def quickDoubleCluster_Zminus (Vs : Finset V) (E ω : Finset (Sym2 V)) (K : ℝ) : ℝ :=
  ∑ T ∈ (quickDoubleCluster_comps Vs ω).powerset,
    Real.exp (-K * ∑ e ∈ E, pairSpin T (e.map (quickDoubleCluster_comp ω)))

/-- The weight `W_K(ω) = 2^{k(ω)} (e^{4K} - 1)^{|ω|} e^{-K|E|} Z⁻_{Q_ω}(K)` of a set `ω` of open
bonds. -/
noncomputable def quickDoubleCluster_weight (Vs : Finset V) (E ω : Finset (Sym2 V)) (K : ℝ) : ℝ :=
  2 ^ (quickDoubleCluster_comps Vs ω).card * (Real.exp (4 * K) - 1) ^ ω.card *
    Real.exp (-K * E.card) * quickDoubleCluster_Zminus Vs E ω K

/-- The numerator `Σ_ρ ρ_{C(u)} ρ_{C(v)} exp (-K Σ_{e ∈ E} ρ ρ)` of the antiferromagnetic quotient
correlation of the components of `u` and `v`. -/
noncomputable def quickDoubleCluster_afNum (Vs : Finset V) (E η : Finset (Sym2 V)) (K : ℝ)
    (u v : V) : ℝ :=
  ∑ T ∈ (quickDoubleCluster_comps Vs η).powerset,
    spin T (quickDoubleCluster_comp η u) * spin T (quickDoubleCluster_comp η v) *
      Real.exp (-K * ∑ e ∈ E, pairSpin T (e.map (quickDoubleCluster_comp η)))

/-- The antiferromagnetic quotient correlation `c^{AF}_{C(u),C(v)}(η; K)`. -/
noncomputable def quickDoubleCluster_afCorr (Vs : Finset V) (E η : Finset (Sym2 V)) (K : ℝ)
    (u v : V) : ℝ :=
  quickDoubleCluster_afNum Vs E η K u v / quickDoubleCluster_Zminus Vs E η K

/-- The configuration on `Vs` with minus spins exactly on the components in `T`. -/
noncomputable def quickDoubleCluster_lift (Vs : Finset V) (ω : Finset (Sym2 V))
    (T : Finset (quickDoubleCluster_graph ω).ConnectedComponent) : Finset V :=
  Vs.filter fun x ↦ quickDoubleCluster_comp ω x ∈ T

open Classical in
/-- The configurations on `Vs` whose spins agree across every bond of `ω`, i.e. that are constant
on the components of `ω`. -/
noncomputable def quickDoubleCluster_const (Vs : Finset V) (ω : Finset (Sym2 V)) :
    Finset (Finset V) :=
  Vs.powerset.filter fun S ↦ ∀ e ∈ ω, pairSpin S e = 1

open Classical in
/-- The opening probability of the bond `e` given two replicas with minus sets `S`, `S'`:
`1 - e^{-4K}` when both replicas agree across `e`, and `0` otherwise. -/
noncomputable def quickDoubleCluster_open (K : ℝ) (S S' : Finset V) (e : Sym2 V) : ℝ :=
  if pairSpin S e = 1 ∧ pairSpin S' e = 1 then 1 - Real.exp (-(4 * K)) else 0

/-- The joint weight of two independent Ising replicas `S`, `S'` and a bond set `ω ⊆ E` in the
bond construction: the product of the two Boltzmann weights and of the probability that exactly
the bonds of `ω` are opened. -/
noncomputable def quickDoubleCluster_joint (E : Finset (Sym2 V)) (K : ℝ) (S S' : Finset V)
    (ω : Finset (Sym2 V)) : ℝ :=
  Real.exp (∑ e ∈ E, K * pairSpin S e) * Real.exp (∑ e ∈ E, K * pairSpin S' e) *
    ((∏ e ∈ ω, quickDoubleCluster_open K S S' e) *
      ∏ e ∈ E \ ω, (1 - quickDoubleCluster_open K S S' e))

/-- Membership in `quickDoubleCluster_const`. -/
theorem quickDoubleCluster_mem_const {Vs : Finset V} {ω : Finset (Sym2 V)} {S : Finset V} :
    S ∈ quickDoubleCluster_const Vs ω ↔ S ⊆ Vs ∧ ∀ e ∈ ω, pairSpin S e = 1 := by
  classical
  rw [quickDoubleCluster_const, Finset.mem_filter, Finset.mem_powerset]

/-- The partition function is positive. -/
theorem quickDoubleCluster_Z_pos (Vs : Finset V) (E : Finset (Sym2 V)) (K : ℝ) :
    0 < quickDoubleCluster_Z Vs E K :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset Vs⟩

omit [DecidableEq V] in
/-- The antiferromagnetic quotient partition function is positive. -/
theorem quickDoubleCluster_Zminus_pos (Vs : Finset V) (E ω : Finset (Sym2 V)) (K : ℝ) :
    0 < quickDoubleCluster_Zminus Vs E ω K :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset _⟩

/-- `graphGibbs` with constant coupling `K` in terms of `quickDoubleCluster_Z`. -/
theorem quickDoubleCluster_graphGibbs_eq (Vs : Finset V) (E : Finset (Sym2 V)) (K : ℝ)
    (A : Finset V → ℝ) :
    graphGibbs Vs E (fun _ ↦ K) A =
      (∑ S ∈ Vs.powerset, A S * Real.exp (∑ e ∈ E, K * pairSpin S e)) /
        quickDoubleCluster_Z Vs E K := rfl

/-! ### The local replica expansion -/

/-- The closed term of the local expansion: for signs `s, s'`, with `p = 1 - e^{-4K}` if
`s = s' = 1` and `p = 0` otherwise, `e^{Ks} e^{Ks'} (1 - p) = e^{-K} e^{-K s s'}`. -/
theorem quickDoubleCluster_edge_closed (K : ℝ) {s s' : ℝ} (hs : s = 1 ∨ s = -1)
    (hs' : s' = 1 ∨ s' = -1) :
    Real.exp (K * s) * Real.exp (K * s') *
        (1 - if s = 1 ∧ s' = 1 then 1 - Real.exp (-(4 * K)) else 0) =
      Real.exp (-K) * Real.exp (-K * (s * s')) := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    simp only [hne, and_self, and_false, false_and, ↓reduceIte, sub_sub_cancel, sub_zero,
      mul_one, ← Real.exp_add] <;> congr 1 <;> ring

/-- The open term of the local expansion: for signs `s, s'`, with `p` as above,
`e^{Ks} e^{Ks'} p = e^{-K} e^{-K s s'} (e^{4K} - 1) 1{s = 1} 1{s' = 1}`; the indicators are
written `(1 + s)/2`, `(1 + s')/2`. -/
theorem quickDoubleCluster_edge_open (K : ℝ) {s s' : ℝ} (hs : s = 1 ∨ s = -1)
    (hs' : s' = 1 ∨ s' = -1) :
    Real.exp (K * s) * Real.exp (K * s') *
        (if s = 1 ∧ s' = 1 then 1 - Real.exp (-(4 * K)) else 0) =
      Real.exp (-K) * Real.exp (-K * (s * s')) *
        ((Real.exp (4 * K) - 1) * ((1 + s) / 2 * ((1 + s') / 2))) := by
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    simp only [hne, and_self, and_false, false_and, ↓reduceIte, mul_zero, mul_one]
  · have h1 : Real.exp K * Real.exp K * Real.exp (-(4 * K)) = Real.exp (-K) * Real.exp (-K) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp K * Real.exp K = Real.exp (-K) * Real.exp (-K) * Real.exp (4 * K) := by
      simp only [← Real.exp_add]
      congr 1
      ring
    have h3 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
    rw [h3, mul_one, mul_one, mul_sub, mul_sub, mul_one, mul_one, h1, ← h2]
  all_goals norm_num

end Ising3D
