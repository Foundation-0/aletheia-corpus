import Ising.Shared.Lattice.Currents.DoubleClusterExpansion
import Ising.Shared.Lattice.Currents.DoubleClusterComponents

/-!
# The finite double-cluster quotient (upstream claim DOUBLE-CLUSTER-QUOTIENT-v1)

Let `G = (Vs, E)` be a finite graph (`E : Finset (Sym2 V)` with endpoints in `Vs`; loops are
allowed and harmless), `K` a real coupling and `a = e^{4K} - 1`. With the definitions of
`QuickDoubleClusterDefs.lean` (`Z_G(K)`, the components `C(ω)` of the open bonds, the
antiferromagnetic quotient partition function `Z⁻_{Q_ω}(K)`, the weight
`W_K(ω) = 2^{k(ω)} a^{|ω|} e^{-K|E|} Z⁻_{Q_ω}(K)`):

* **(R2)** `quickDoubleCluster_sq`: `Z_G(K)² = Σ_{ω ⊆ E} W_K(ω)`.
* **Bond law** `quickDoubleCluster_bondLaw`: `W_K(ω)` is the total weight of the bond set `ω` in
  the bond construction (two independent replicas; a bond is opened with probability
  `1 - e^{-4K}` when both replicas agree across it, all other bonds are closed).
* **Conditional laws** `quickDoubleCluster_conditional`: for every test function `F` of the two
  replicas, the `F`-weighted mass of `ω` is `a^{|ω|} e^{-K|E|}` times the sum of
  `F(σ, σ τ) exp (-K Σ_{e ∈ E} τ τ)` over independent sign assignments of the components for `σ`
  and `τ`: conditionally on `ω` the component labels `τ = σ σ'` have the antiferromagnetic
  quotient law (R1) and, given `(ω, τ)`, the component values of `σ` are independent fair signs.
* **(R3)** `quickDoubleCluster_corr`: `⟨∏_{x ∈ A} σ_x⟩ = μ_K(every component of ω contains an even
  number of points of A)`; `quickDoubleCluster_corr_pair`: `⟨σ_u σ_v⟩ = μ_K(u ↔ v)`, where
  `μ_K(ω) = W_K(ω) / Z_G(K)²` (reflexive connectivity for `u = v`).
* **(R4)** `quickDoubleCluster_edge_connected`, `quickDoubleCluster_edge_merge`,
  `quickDoubleCluster_ratio`: for an edge `e = s(u, v) ∈ E` and `η ⊆ E \ {e}`,
  `W_K(η ∪ {e}) = a W_K(η)` if `u ↔ v` in `η`, and
  `W_K(η ∪ {e}) = (a/4) (1 + c^{AF}_{C(u),C(v)}(η; K)) W_K(η)` otherwise.

* **(R5)** `quickDoubleCluster_pivotal`: for `K > 0` and `e = s(u, v) ∈ E`,
  `⟨σ_u σ_v⟩ = E_ν [1{u ↔ v in η} + 1{u ↮ v in η} a (1 + c^{AF}) / (4 + a (1 + c^{AF}))]`, where
  `ν(η) = (W_K(η) + W_K(η ∪ {e})) / Z_G(K)²` is the law of the remaining bonds `η = ω \ {e}`.

(R2), (R3), the bond law, the conditional laws and the product form of (R4) hold for every real
`K` (upstream assumes `K ≥ 0`); the ratio form of (R4) and (R5) are stated for `K > 0`, as
upstream.
-/

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-! ### The conditional laws and the bond law -/

/-- **Conditional laws of the bond construction.** For `ω ⊆ E` and every function `F` of the
two replicas, `Σ_{σ, σ'} F(σ, σ') joint(σ, σ', ω) = (e^{4K} - 1)^{|ω|} e^{-K|E|}
Σ_{A, T ⊆ C(ω)} F(σ_A, σ_A τ_T) exp (-K Σ_{e ∈ E} τ_{C(x)} τ_{C(y)})`, where `σ_A`, `τ_T` are the
configurations with minus spins on the components in `A`, `T`. Thus, conditionally on `ω`, the
labels `τ = σ σ'` are constant on the components with the antiferromagnetic quotient law, and
the component values of `σ` are independent fair signs, independent of `τ`. -/
theorem quickDoubleCluster_conditional (Vs : Finset V) {E ω : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (hω : ω ⊆ E) (K : ℝ) (F : Finset V → Finset V → ℝ) :
    ∑ S ∈ Vs.powerset, ∑ S' ∈ Vs.powerset, F S S' * quickDoubleCluster_joint E K S S' ω =
      (Real.exp (4 * K) - 1) ^ ω.card * Real.exp (-K * E.card) *
        ∑ A ∈ (quickDoubleCluster_comps Vs ω).powerset,
          ∑ T ∈ (quickDoubleCluster_comps Vs ω).powerset,
            F (quickDoubleCluster_lift Vs ω A)
                (symmDiff (quickDoubleCluster_lift Vs ω A) (quickDoubleCluster_lift Vs ω T)) *
              Real.exp (-K * ∑ e ∈ E, pairSpin T (e.map (quickDoubleCluster_comp ω))) := by
  have hω' : ∀ e ∈ ω, ∀ v ∈ e, v ∈ Vs := fun e he ↦ hE e (hω he)
  rw [quickDoubleCluster_sum_joint Vs hω K F, quickDoubleCluster_sum_const Vs ω hω']
  congr 1
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [quickDoubleCluster_sum_const Vs ω hω']
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.sum_congr rfl fun e he ↦ quickDoubleCluster_pairSpin_lift T (hE e he)]

/-- **The bond law.** The total weight of a bond set `ω ⊆ E` in the bond construction (two
independent replicas, each bond opened with probability `1 - e^{-4K}` when both replicas agree
across it) is `W_K(ω) = 2^{k(ω)} (e^{4K} - 1)^{|ω|} e^{-K|E|} Z⁻_{Q_ω}(K)`. -/
theorem quickDoubleCluster_bondLaw (Vs : Finset V) {E ω : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (hω : ω ⊆ E) (K : ℝ) :
    ∑ S ∈ Vs.powerset, ∑ S' ∈ Vs.powerset, quickDoubleCluster_joint E K S S' ω =
      quickDoubleCluster_weight Vs E ω K := by
  have h := quickDoubleCluster_conditional Vs hE hω K (fun _ _ ↦ 1)
  simp only [one_mul] at h
  rw [h, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, quickDoubleCluster_weight,
    quickDoubleCluster_Zminus]
  push_cast
  ring

/-! ### (R2) -/

/-- **DOUBLE-CLUSTER-QUOTIENT-v1 (R2).** For a finite graph `(Vs, E)` with the endpoints of the
edges in `Vs` and every real `K`,
`Z_G(K)² = Σ_{ω ⊆ E} 2^{k(ω)} (e^{4K} - 1)^{|ω|} e^{-K|E|} Z⁻_{Q_ω}(K)`. -/
theorem quickDoubleCluster_sq (Vs : Finset V) {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (K : ℝ) :
    quickDoubleCluster_Z Vs E K ^ 2 =
      ∑ ω ∈ E.powerset, quickDoubleCluster_weight Vs E ω K := by
  rw [Finset.sum_congr rfl fun ω hω ↦
    (quickDoubleCluster_bondLaw Vs hE (Finset.mem_powerset.mp hω) K).symm, Finset.sum_comm,
    sq, quickDoubleCluster_Z, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S' _ ↦ (quickDoubleCluster_sum_joint_bonds E K S S').symm

/-! ### (R3) -/

/-- The `σ_A`-weighted mass of a bond set in which every component contains an even number of
points of `A` is its weight. -/
theorem quickDoubleCluster_sum_spin_joint_of_evenOn (Vs : Finset V) {E ω : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (hω : ω ⊆ E) (K : ℝ) {A : Finset V} (hA : A ⊆ Vs)
    (h : quickDoubleCluster_evenOn A ω) :
    ∑ S ∈ Vs.powerset, ∑ S' ∈ Vs.powerset,
        (∏ x ∈ A, spin S x) * quickDoubleCluster_joint E K S S' ω =
      quickDoubleCluster_weight Vs E ω K := by
  rw [quickDoubleCluster_conditional Vs hE hω K (fun S _ ↦ ∏ x ∈ A, spin S x),
    ← Finset.sum_mul_sum, quickDoubleCluster_sum_prod_spin_lift_of_evenOn Vs hA h,
    quickDoubleCluster_weight, quickDoubleCluster_Zminus]
  ring

/-- The `σ_A`-weighted mass of a bond set with a component containing an odd number of points of
`A` vanishes. -/
theorem quickDoubleCluster_sum_spin_joint_of_not_evenOn (Vs : Finset V)
    {E ω : Finset (Sym2 V)} (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (hω : ω ⊆ E) (K : ℝ)
    {A : Finset V} (hA : A ⊆ Vs) (h : ¬ quickDoubleCluster_evenOn A ω) :
    ∑ S ∈ Vs.powerset, ∑ S' ∈ Vs.powerset,
        (∏ x ∈ A, spin S x) * quickDoubleCluster_joint E K S S' ω = 0 := by
  rw [quickDoubleCluster_conditional Vs hE hω K (fun S _ ↦ ∏ x ∈ A, spin S x),
    ← Finset.sum_mul_sum, quickDoubleCluster_sum_prod_spin_lift_of_not_evenOn Vs hA h,
    zero_mul, mul_zero]

open Classical in
/-- **DOUBLE-CLUSTER-QUOTIENT-v1 (R3).** For `A ⊆ Vs`, the Ising correlation `⟨∏_{x ∈ A} σ_x⟩` of
the graph `(Vs, E)` at coupling `K` is the probability, under the bond law
`μ_K(ω) = W_K(ω) / Z_G(K)²`, that every component of `ω` contains an even number of points of
`A`. -/
theorem quickDoubleCluster_corr (Vs : Finset V) {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (K : ℝ) {A : Finset V} (hA : A ⊆ Vs) :
    graphGibbs Vs E (fun _ ↦ K) (fun S ↦ ∏ x ∈ A, spin S x) =
      (∑ ω ∈ E.powerset.filter (fun ω ↦ quickDoubleCluster_evenOn A ω),
        quickDoubleCluster_weight Vs E ω K) / quickDoubleCluster_Z Vs E K ^ 2 := by
  have hZ := quickDoubleCluster_Z_pos Vs E K
  have key : (∑ S ∈ Vs.powerset, (∏ x ∈ A, spin S x) *
      Real.exp (∑ e ∈ E, K * pairSpin S e)) * quickDoubleCluster_Z Vs E K =
      ∑ ω ∈ E.powerset.filter (fun ω ↦ quickDoubleCluster_evenOn A ω),
        quickDoubleCluster_weight Vs E ω K := by
    rw [Finset.sum_filter]
    have h1 : ∀ ω ∈ E.powerset,
        (if quickDoubleCluster_evenOn A ω then quickDoubleCluster_weight Vs E ω K else 0) =
          ∑ S ∈ Vs.powerset, ∑ S' ∈ Vs.powerset,
            (∏ x ∈ A, spin S x) * quickDoubleCluster_joint E K S S' ω := by
      intro ω hω
      split_ifs with h
      · exact (quickDoubleCluster_sum_spin_joint_of_evenOn Vs hE
          (Finset.mem_powerset.mp hω) K hA h).symm
      · exact (quickDoubleCluster_sum_spin_joint_of_not_evenOn Vs hE
          (Finset.mem_powerset.mp hω) K hA h).symm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, quickDoubleCluster_Z, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    rw [← Finset.mul_sum E.powerset, quickDoubleCluster_sum_joint_bonds, mul_assoc]
  rw [quickDoubleCluster_graphGibbs_eq, ← key, sq, mul_div_mul_right _ _ hZ.ne']

open Classical in
/-- **DOUBLE-CLUSTER-QUOTIENT-v1 (R3), two points.** For `u, v ∈ Vs`,
`⟨σ_u σ_v⟩ = μ_K(u ↔ v)`: the two-point function is the probability, under the bond law
`μ_K(ω) = W_K(ω) / Z_G(K)²`, that `u` and `v` are connected by open bonds (for `u = v` both sides
are `1`, connectivity being reflexive). -/
theorem quickDoubleCluster_corr_pair (Vs : Finset V) {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (K : ℝ) {u v : V} (hu : u ∈ Vs) (hv : v ∈ Vs) :
    graphGibbs Vs E (fun _ ↦ K) (fun S ↦ spin S u * spin S v) =
      (∑ ω ∈ E.powerset.filter (fun ω ↦ (quickDoubleCluster_graph ω).Reachable u v),
        quickDoubleCluster_weight Vs E ω K) / quickDoubleCluster_Z Vs E K ^ 2 := by
  by_cases huv : u = v
  · subst huv
    have h1 : (fun S : Finset V ↦ spin S u * spin S u) =
        fun S ↦ ∏ x ∈ (∅ : Finset V), spin S x := by
      funext S
      rw [Finset.prod_empty, quickDoubleCluster_spin_mul_self]
    have h2 : E.powerset.filter (fun ω ↦ (quickDoubleCluster_graph ω).Reachable u u) =
        E.powerset.filter (fun ω ↦ quickDoubleCluster_evenOn (∅ : Finset V) ω) :=
      Finset.filter_congr fun ω _ ↦
        ⟨fun _ ↦ quickDoubleCluster_evenOn_empty ω, fun _ ↦ SimpleGraph.Reachable.refl u⟩
    rw [h1, h2]
    exact quickDoubleCluster_corr Vs hE K (Finset.empty_subset Vs)
  · have h1 : (fun S : Finset V ↦ spin S u * spin S v) =
        fun S ↦ ∏ x ∈ ({u, v} : Finset V), spin S x := by
      funext S
      rw [Finset.prod_pair huv]
    have h2 : E.powerset.filter (fun ω ↦ (quickDoubleCluster_graph ω).Reachable u v) =
        E.powerset.filter (fun ω ↦ quickDoubleCluster_evenOn ({u, v} : Finset V) ω) :=
      Finset.filter_congr fun ω _ ↦ (quickDoubleCluster_evenOn_pair huv).symm
    have hsub : ({u, v} : Finset V) ⊆ Vs := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · rw [Finset.mem_singleton.mp hx]
        exact hv
    rw [h1, h2]
    exact quickDoubleCluster_corr Vs hE K hsub

/-! ### (R4) -/

/-- The antiferromagnetic quotient partition function as a sum over the component-constant
configurations `τ` on `Vs`: `Z⁻_{Q_ω}(K) = Σ_τ exp (-K Σ_{e ∈ E} τ_x τ_y)`. -/
theorem quickDoubleCluster_Zminus_eq_const (Vs : Finset V) {E ω : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (hω : ω ⊆ E) (K : ℝ) :
    quickDoubleCluster_Zminus Vs E ω K =
      ∑ T ∈ quickDoubleCluster_const Vs ω, Real.exp (-K * ∑ e ∈ E, pairSpin T e) := by
  have hω' : ∀ e ∈ ω, ∀ v ∈ e, v ∈ Vs := fun e he ↦ hE e (hω he)
  rw [quickDoubleCluster_sum_const Vs ω hω', quickDoubleCluster_Zminus]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.sum_congr rfl fun e he ↦ quickDoubleCluster_pairSpin_lift T (hE e he)]

/-- The number of component-constant configurations is `2^{k(ω)}`. -/
theorem quickDoubleCluster_card_const (Vs : Finset V) {ω : Finset (Sym2 V)}
    (hω : ∀ e ∈ ω, ∀ v ∈ e, v ∈ Vs) :
    ((quickDoubleCluster_const Vs ω).card : ℝ) = 2 ^ (quickDoubleCluster_comps Vs ω).card := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
    quickDoubleCluster_sum_const Vs ω hω (fun _ ↦ 1), Finset.sum_const, Finset.card_powerset,
    nsmul_eq_mul, mul_one]
  push_cast
  rfl

/-- The weight in terms of the component-constant configurations:
`W_K(ω) = N(ω) (e^{4K} - 1)^{|ω|} e^{-K|E|} Z⁻_{Q_ω}(K)`, where `N(ω)` is the number of
component-constant configurations. -/
theorem quickDoubleCluster_weight_eq_const (Vs : Finset V) {E ω : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (hω : ω ⊆ E) (K : ℝ) :
    quickDoubleCluster_weight Vs E ω K =
      ((quickDoubleCluster_const Vs ω).card : ℝ) * (Real.exp (4 * K) - 1) ^ ω.card *
        Real.exp (-K * E.card) * quickDoubleCluster_Zminus Vs E ω K := by
  rw [quickDoubleCluster_card_const Vs fun e he ↦ hE e (hω he), quickDoubleCluster_weight]

/-- The numerator of the antiferromagnetic quotient correlation in terms of the
component-constant configurations. -/
theorem quickDoubleCluster_afNum_eq_const (Vs : Finset V) {E η : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (hη : η ⊆ E) (K : ℝ) {u v : V} (hu : u ∈ Vs)
    (hv : v ∈ Vs) :
    quickDoubleCluster_afNum Vs E η K u v =
      ∑ T ∈ quickDoubleCluster_const Vs η,
        spin T u * spin T v * Real.exp (-K * ∑ e ∈ E, pairSpin T e) := by
  have hη' : ∀ e ∈ η, ∀ v ∈ e, v ∈ Vs := fun e he ↦ hE e (hη he)
  rw [quickDoubleCluster_sum_const Vs η hη', quickDoubleCluster_afNum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.sum_congr rfl fun e he ↦ quickDoubleCluster_pairSpin_lift T (hE e he),
    quickDoubleCluster_spin_lift T hu, quickDoubleCluster_spin_lift T hv]

/-- Membership in the component-constant configurations of `η ∪ {e}`. -/
theorem quickDoubleCluster_mem_const_insert {Vs : Finset V} {η : Finset (Sym2 V)} {e : Sym2 V}
    {S : Finset V} :
    S ∈ quickDoubleCluster_const Vs (insert e η) ↔
      S ∈ quickDoubleCluster_const Vs η ∧ pairSpin S e = 1 := by
  rw [quickDoubleCluster_mem_const, quickDoubleCluster_mem_const, Finset.forall_mem_insert]
  tauto

/-- A sum over the component-constant configurations of `η ∪ {e}` is the sum over those of `η`
with the indicator `(1 + σ_x σ_y)/2` of agreement across `e = s(x, y)`. -/
theorem quickDoubleCluster_sum_const_insert (Vs : Finset V) (η : Finset (Sym2 V)) (e : Sym2 V)
    (G : Finset V → ℝ) :
    ∑ S ∈ quickDoubleCluster_const Vs (insert e η), G S =
      ∑ S ∈ quickDoubleCluster_const Vs η, (1 + pairSpin S e) / 2 * G S := by
  have hsub : quickDoubleCluster_const Vs (insert e η) ⊆ quickDoubleCluster_const Vs η :=
    fun S hS ↦ (quickDoubleCluster_mem_const_insert.mp hS).1
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(quickDoubleCluster_mem_const_insert.mp hS).2]
    norm_num
  · intro S hS hnot
    have hne : pairSpin S e ≠ 1 := fun h1 ↦ hnot (quickDoubleCluster_mem_const_insert.mpr ⟨hS, h1⟩)
    rw [(quickDoubleCluster_pairSpin_eq S e).resolve_left hne]
    norm_num

/-- **DOUBLE-CLUSTER-QUOTIENT-v1 (R4), connected case.** Let `e = s(u, v) ∈ E` and
`η ⊆ E \ {e}`. If `u` and `v` are connected by the bonds of `η`, then
`W_K(η ∪ {e}) = (e^{4K} - 1) W_K(η)`. -/
theorem quickDoubleCluster_edge_connected (Vs : Finset V) {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (K : ℝ) {u v : V} (he : s(u, v) ∈ E)
    {η : Finset (Sym2 V)} (hη : η ⊆ E) (heη : s(u, v) ∉ η)
    (hc : (quickDoubleCluster_graph η).Reachable u v) :
    quickDoubleCluster_weight Vs E (insert s(u, v) η) K =
      (Real.exp (4 * K) - 1) * quickDoubleCluster_weight Vs E η K := by
  have hins : insert s(u, v) η ⊆ E := Finset.insert_subset he hη
  have hconst : quickDoubleCluster_const Vs (insert s(u, v) η) = quickDoubleCluster_const Vs η := by
    ext S
    rw [quickDoubleCluster_mem_const_insert, and_iff_left_iff_imp]
    intro hS
    exact (quickDoubleCluster_pairSpin_eq_one_iff S u v).mpr
      (quickDoubleCluster_mem_iff_of_reachable (quickDoubleCluster_mem_const.mp hS).2 hc)
  rw [quickDoubleCluster_weight_eq_const Vs hE hins, quickDoubleCluster_weight_eq_const Vs hE hη,
    quickDoubleCluster_Zminus_eq_const Vs hE hins, quickDoubleCluster_Zminus_eq_const Vs hE hη,
    hconst, Finset.card_insert_of_notMem heη, pow_succ]
  ring

/-- **DOUBLE-CLUSTER-QUOTIENT-v1 (R4), merging case.** Let `e = s(u, v) ∈ E` and
`η ⊆ E \ {e}`. If `u` and `v` are not connected by the bonds of `η`, then
`W_K(η ∪ {e}) = ((e^{4K} - 1)/4) (1 + c^{AF}_{C(u),C(v)}(η; K)) W_K(η)`, where `c^{AF}` is the
correlation of the components of `u` and `v` in the antiferromagnetic quotient model of `η` (in
which the edge `e` is still present). -/
theorem quickDoubleCluster_edge_merge (Vs : Finset V) {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) (K : ℝ) {u v : V} (he : s(u, v) ∈ E)
    {η : Finset (Sym2 V)} (hη : η ⊆ E) (heη : s(u, v) ∉ η)
    (hc : ¬ (quickDoubleCluster_graph η).Reachable u v) :
    quickDoubleCluster_weight Vs E (insert s(u, v) η) K =
      (Real.exp (4 * K) - 1) / 4 * (1 + quickDoubleCluster_afCorr Vs E η K u v) *
        quickDoubleCluster_weight Vs E η K := by
  have hins : insert s(u, v) η ⊆ E := Finset.insert_subset he hη
  have hη' : ∀ e ∈ η, ∀ v ∈ e, v ∈ Vs := fun e he ↦ hE e (hη he)
  have hu : u ∈ Vs := hE _ he u (Sym2.mem_mk_left u v)
  have hv : v ∈ Vs := hE _ he v (Sym2.mem_mk_right u v)
  have huv : u ≠ v := fun h ↦ hc (h ▸ SimpleGraph.Reachable.refl u)
  have hsub : ({u, v} : Finset V) ⊆ Vs := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · rw [Finset.mem_singleton.mp hx]
      exact hv
  -- the spins at `u` and `v` are uncorrelated under fair component signs
  have hzero : ∑ S ∈ quickDoubleCluster_const Vs η, pairSpin S s(u, v) = 0 := by
    rw [quickDoubleCluster_sum_const Vs η hη']
    have h0 := quickDoubleCluster_sum_prod_spin_lift_of_not_evenOn Vs (ω := η) hsub
      (fun h ↦ hc ((quickDoubleCluster_evenOn_pair huv).mp h))
    rw [← h0]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_pair huv, quickDoubleCluster_pairSpin_mk]
  -- the number of component-constant configurations halves
  have hcard : ((quickDoubleCluster_const Vs (insert s(u, v) η)).card : ℝ) =
      ((quickDoubleCluster_const Vs η).card : ℝ) / 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one,
      quickDoubleCluster_sum_const_insert Vs η s(u, v) (fun _ ↦ 1)]
    have h1 : ∑ S ∈ quickDoubleCluster_const Vs η, (1 + pairSpin S s(u, v)) / 2 * 1 =
        (∑ S ∈ quickDoubleCluster_const Vs η, (1 : ℝ) +
          ∑ S ∈ quickDoubleCluster_const Vs η, pairSpin S s(u, v)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ ↦ by ring
    rw [h1, hzero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- the quotient partition function becomes the half sum of `Z⁻` and the numerator of `c^{AF}`
  have hsum : quickDoubleCluster_Zminus Vs E (insert s(u, v) η) K =
      (quickDoubleCluster_Zminus Vs E η K + quickDoubleCluster_afNum Vs E η K u v) / 2 := by
    rw [quickDoubleCluster_Zminus_eq_const Vs hE hins, quickDoubleCluster_sum_const_insert,
      quickDoubleCluster_afNum_eq_const Vs hE hη K hu hv,
      quickDoubleCluster_Zminus_eq_const Vs hE hη, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [quickDoubleCluster_pairSpin_mk]
    ring
  have hZ := (quickDoubleCluster_Zminus_pos Vs E η K).ne'
  rw [quickDoubleCluster_weight_eq_const Vs hE hins, quickDoubleCluster_weight_eq_const Vs hE hη,
    hcard, hsum, Finset.card_insert_of_notMem heη, pow_succ, quickDoubleCluster_afCorr]
  field_simp
  ring

omit [DecidableEq V] in
/-- For `K > 0` every weight `W_K(ω)` is positive. -/
theorem quickDoubleCluster_weight_pos (Vs : Finset V) (E ω : Finset (Sym2 V)) {K : ℝ}
    (hK : 0 < K) : 0 < quickDoubleCluster_weight Vs E ω K := by
  have ha : 0 < Real.exp (4 * K) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  exact mul_pos (mul_pos (mul_pos (pow_pos two_pos _) (pow_pos ha _)) (Real.exp_pos _))
    (quickDoubleCluster_Zminus_pos Vs E ω K)

open Classical in
/-- **DOUBLE-CLUSTER-QUOTIENT-v1 (R4), the edge-addition ratio.** For `K > 0`, an edge
`e = s(u, v) ∈ E` and `η ⊆ E \ {e}`: `W_K(η ∪ {e}) / W_K(η) = e^{4K} - 1` if `u ↔ v` in `η`, and
`((e^{4K} - 1)/4) (1 + c^{AF}_{C(u),C(v)}(η; K))` otherwise. -/
theorem quickDoubleCluster_ratio (Vs : Finset V) {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) {K : ℝ} (hK : 0 < K) {u v : V} (he : s(u, v) ∈ E)
    {η : Finset (Sym2 V)} (hη : η ⊆ E) (heη : s(u, v) ∉ η) :
    quickDoubleCluster_weight Vs E (insert s(u, v) η) K / quickDoubleCluster_weight Vs E η K =
      if (quickDoubleCluster_graph η).Reachable u v then Real.exp (4 * K) - 1
      else (Real.exp (4 * K) - 1) / 4 * (1 + quickDoubleCluster_afCorr Vs E η K u v) := by
  have hW := (quickDoubleCluster_weight_pos Vs E η hK).ne'
  split_ifs with hc
  · rw [quickDoubleCluster_edge_connected Vs hE K he hη heη hc, mul_div_cancel_right₀ _ hW]
  · rw [quickDoubleCluster_edge_merge Vs hE K he hη heη hc, mul_div_cancel_right₀ _ hW]

/-! ### (R5): the pivotal form of the edge correlation -/

/-- Opening more bonds preserves connections. -/
theorem quickDoubleCluster_reachable_insert {η : Finset (Sym2 V)} (e : Sym2 V) {x y : V}
    (h : (quickDoubleCluster_graph η).Reachable x y) :
    (quickDoubleCluster_graph (insert e η)).Reachable x y := by
  refine SimpleGraph.Reachable.mono (SimpleGraph.fromEdgeSet_mono ?_) h
  exact Finset.coe_subset.mpr (Finset.subset_insert e η)

open Classical in
/-- **DOUBLE-CLUSTER-QUOTIENT-v1 (R5).** For `K > 0` and an edge `e = s(u, v) ∈ E`, let
`ν_{K,e}(η) = (W_K(η) + W_K(η ∪ {e})) / Z_G(K)²` be the law of the remaining bonds
`η = ω \ {e}`. Then, with `a = e^{4K} - 1` and `c = c^{AF}_{C(u),C(v)}(η; K)`,
`⟨σ_u σ_v⟩ = E_ν [1{u ↔ v in η} + 1{u ↮ v in η} a (1 + c) / (4 + a (1 + c))]`. -/
theorem quickDoubleCluster_pivotal (Vs : Finset V) {E : Finset (Sym2 V)}
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ Vs) {K : ℝ} (hK : 0 < K) {u v : V} (he : s(u, v) ∈ E) :
    graphGibbs Vs E (fun _ ↦ K) (fun S ↦ spin S u * spin S v) =
      ∑ η ∈ (E.erase s(u, v)).powerset,
        (quickDoubleCluster_weight Vs E η K + quickDoubleCluster_weight Vs E (insert s(u, v) η) K) /
            quickDoubleCluster_Z Vs E K ^ 2 *
          (if (quickDoubleCluster_graph η).Reachable u v then 1
            else (Real.exp (4 * K) - 1) * (1 + quickDoubleCluster_afCorr Vs E η K u v) /
              (4 + (Real.exp (4 * K) - 1) * (1 + quickDoubleCluster_afCorr Vs E η K u v))) := by
  have hu : u ∈ Vs := hE _ he u (Sym2.mem_mk_left u v)
  have hv : v ∈ Vs := hE _ he v (Sym2.mem_mk_right u v)
  have hpow : E.powerset = (insert s(u, v) (E.erase s(u, v))).powerset := by
    rw [Finset.insert_erase he]
  rw [quickDoubleCluster_corr_pair Vs hE K hu hv, Finset.sum_filter, hpow,
    Finset.sum_powerset_insert (Finset.notMem_erase _ _), ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  have hηsub : η ⊆ E := (Finset.mem_powerset.mp hη).trans (Finset.erase_subset _ _)
  have heη : s(u, v) ∉ η := fun h ↦ Finset.notMem_erase _ _ (Finset.mem_powerset.mp hη h)
  by_cases hc : (quickDoubleCluster_graph η).Reachable u v
  · have hc' := quickDoubleCluster_reachable_insert s(u, v) hc
    simp only [hc, hc', ↓reduceIte, mul_one]
  · have huv : u ≠ v := fun h ↦ hc (h ▸ SimpleGraph.Reachable.refl u)
    have hc' : (quickDoubleCluster_graph (insert s(u, v) η)).Reachable u v :=
      SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr
        ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), huv⟩)
    have hW := quickDoubleCluster_weight_pos Vs E η hK
    have hW' := quickDoubleCluster_weight_pos Vs E (insert s(u, v) η) hK
    have hm := quickDoubleCluster_edge_merge Vs hE K he hηsub heη hc
    have hZ := (quickDoubleCluster_Z_pos Vs E K).ne'
    -- `r = (a / 4) (1 + c)` is the positive ratio of the two weights
    set r : ℝ := (Real.exp (4 * K) - 1) * (1 + quickDoubleCluster_afCorr Vs E η K u v) with hr
    have hm' : quickDoubleCluster_weight Vs E (insert s(u, v) η) K =
        r / 4 * quickDoubleCluster_weight Vs E η K := by
      rw [hm, hr]
      ring
    have hrpos : 0 < r := by
      have h1 : 0 < r / 4 * quickDoubleCluster_weight Vs E η K := hm' ▸ hW'
      have h2 : 0 < r / 4 := pos_of_mul_pos_left h1 hW.le
      linarith
    simp only [hc, hc', ↓reduceIte, zero_add]
    rw [hm']
    field_simp

end Ising3D
