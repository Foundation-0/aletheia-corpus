import Ising.Shared.Lattice.Currents.DoubleClusterDefs

/-!
# The double-cluster quotient: configurations constant on the components

For a set `ω` of open bonds with endpoints in `Vs`, the configurations on `Vs` whose spins agree
across every bond of `ω` (`quickDoubleCluster_const Vs ω`) are exactly the lifts
`quickDoubleCluster_lift Vs ω T` of the sign assignments `T` of the components of `(Vs, ω)`:

* `quickDoubleCluster_mem_iff_of_reachable`: a configuration that agrees across the bonds of `ω`
  is constant on the components.
* `quickDoubleCluster_sum_const`: `Σ_{S constant} G S = Σ_{T ⊆ C(ω)} G (lift T)` (the bijection
  between component-constant configurations and quotient spins of the upstream proof).
* `quickDoubleCluster_spin_lift`, `quickDoubleCluster_pairSpin_lift`: spins and bond spins of a
  lift are the quotient spins.
* `quickDoubleCluster_sum_prod_spin_lift_of_evenOn`, `…_of_not_evenOn`: averaging
  `∏_{x ∈ A} σ_x` over the independent fair signs of the components gives `1` if every component
  meets `A` in an even number of points and `0` otherwise.
-/

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- The event that every component of the open bonds `ω` contains an even number of points of
`A`. -/
def quickDoubleCluster_evenOn (A : Finset V) (ω : Finset (Sym2 V)) : Prop :=
  ∀ c : (quickDoubleCluster_graph ω).ConnectedComponent,
    Even (A.filter fun x ↦ quickDoubleCluster_comp ω x = c).card

/-! ### Components -/

/-- A configuration whose spins agree across every bond of `ω` is constant on the components of
`ω`. -/
theorem quickDoubleCluster_mem_iff_of_reachable {ω : Finset (Sym2 V)} {S : Finset V}
    (hS : ∀ e ∈ ω, pairSpin S e = 1) {x y : V}
    (h : (quickDoubleCluster_graph ω).Reachable x y) : x ∈ S ↔ y ∈ S := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hadj ih =>
    rw [ih]
    have h1 := (SimpleGraph.fromEdgeSet_adj _).mp hadj
    exact (quickDoubleCluster_pairSpin_eq_one_iff S _ _).mp (hS _ (Finset.mem_coe.mp h1.1))

omit [DecidableEq V] in
/-- Two vertices have the same component iff they are connected by open bonds. -/
theorem quickDoubleCluster_comp_eq_iff {ω : Finset (Sym2 V)} {x y : V} :
    quickDoubleCluster_comp ω x = quickDoubleCluster_comp ω y ↔
      (quickDoubleCluster_graph ω).Reachable x y :=
  SimpleGraph.ConnectedComponent.eq

omit [DecidableEq V] in
/-- The endpoints of an open bond lie in the same component. -/
theorem quickDoubleCluster_comp_eq_of_mem {ω : Finset (Sym2 V)} {x y : V} (h : s(x, y) ∈ ω) :
    quickDoubleCluster_comp ω x = quickDoubleCluster_comp ω y := by
  by_cases hxy : x = y
  · rw [hxy]
  · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr h, hxy⟩))

/-! ### Lifts of quotient configurations -/

omit [DecidableEq V] in
/-- Membership in a lift. -/
theorem quickDoubleCluster_mem_lift {Vs : Finset V} {ω : Finset (Sym2 V)}
    {T : Finset (quickDoubleCluster_graph ω).ConnectedComponent} {x : V} :
    x ∈ quickDoubleCluster_lift Vs ω T ↔ x ∈ Vs ∧ quickDoubleCluster_comp ω x ∈ T := by
  rw [quickDoubleCluster_lift, Finset.mem_filter]

/-- The spin of a lift at a vertex of `Vs` is the quotient spin of its component. -/
theorem quickDoubleCluster_spin_lift {Vs : Finset V} {ω : Finset (Sym2 V)}
    (T : Finset (quickDoubleCluster_graph ω).ConnectedComponent) {x : V} (hx : x ∈ Vs) :
    spin (quickDoubleCluster_lift Vs ω T) x = spin T (quickDoubleCluster_comp ω x) := by
  unfold spin
  simp only [quickDoubleCluster_mem_lift, hx, true_and]

/-- The bond spin of a lift on a bond inside `Vs` is the bond spin of the quotient
configuration on the image of the bond. -/
theorem quickDoubleCluster_pairSpin_lift {Vs : Finset V} {ω : Finset (Sym2 V)}
    (T : Finset (quickDoubleCluster_graph ω).ConnectedComponent) {e : Sym2 V}
    (he : ∀ v ∈ e, v ∈ Vs) :
    pairSpin (quickDoubleCluster_lift Vs ω T) e =
      pairSpin T (e.map (quickDoubleCluster_comp ω)) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [Sym2.map_mk, quickDoubleCluster_pairSpin_mk, quickDoubleCluster_pairSpin_mk,
      quickDoubleCluster_spin_lift T (he x (Sym2.mem_mk_left x y)),
      quickDoubleCluster_spin_lift T (he y (Sym2.mem_mk_right x y))]

/-- A lift is constant on the components. -/
theorem quickDoubleCluster_lift_mem_const {Vs : Finset V} {ω : Finset (Sym2 V)}
    (hω : ∀ e ∈ ω, ∀ v ∈ e, v ∈ Vs)
    (T : Finset (quickDoubleCluster_graph ω).ConnectedComponent) :
    quickDoubleCluster_lift Vs ω T ∈ quickDoubleCluster_const Vs ω := by
  rw [quickDoubleCluster_mem_const]
  refine ⟨Finset.filter_subset _ _, fun e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hx := hω _ he x (Sym2.mem_mk_left x y)
    have hy := hω _ he y (Sym2.mem_mk_right x y)
    rw [quickDoubleCluster_pairSpin_eq_one_iff, quickDoubleCluster_mem_lift,
      quickDoubleCluster_mem_lift, quickDoubleCluster_comp_eq_of_mem he]
    simp only [hx, hy, true_and]

omit [DecidableEq V] in
/-- The set of components of a lift of `T ⊆ C(ω)` is `T`. -/
theorem quickDoubleCluster_image_lift {Vs : Finset V} {ω : Finset (Sym2 V)}
    {T : Finset (quickDoubleCluster_graph ω).ConnectedComponent}
    (hT : T ⊆ quickDoubleCluster_comps Vs ω) :
    (quickDoubleCluster_lift Vs ω T).image (quickDoubleCluster_comp ω) = T := by
  ext c
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (quickDoubleCluster_mem_lift.mp hx).2
  · intro hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hT hc)
    exact ⟨x, quickDoubleCluster_mem_lift.mpr ⟨hx, hc⟩, rfl⟩

/-- A configuration that is constant on the components is the lift of its set of components. -/
theorem quickDoubleCluster_lift_image {Vs : Finset V} {ω : Finset (Sym2 V)} {S : Finset V}
    (hS : S ∈ quickDoubleCluster_const Vs ω) :
    quickDoubleCluster_lift Vs ω (S.image (quickDoubleCluster_comp ω)) = S := by
  obtain ⟨hsub, hc⟩ := quickDoubleCluster_mem_const.mp hS
  ext x
  rw [quickDoubleCluster_mem_lift, Finset.mem_image]
  constructor
  · rintro ⟨_, y, hy, hxy⟩
    exact (quickDoubleCluster_mem_iff_of_reachable hc
      (quickDoubleCluster_comp_eq_iff.mp hxy)).mp hy
  · intro hx
    exact ⟨hsub hx, x, hx, rfl⟩

/-- **Component-constant configurations are quotient configurations.** For open bonds `ω` with
endpoints in `Vs`, a sum over the configurations on `Vs` that are constant on the components of
`ω` is a sum over the sets `T` of components of `(Vs, ω)`. -/
theorem quickDoubleCluster_sum_const (Vs : Finset V) (ω : Finset (Sym2 V))
    (hω : ∀ e ∈ ω, ∀ v ∈ e, v ∈ Vs) (G : Finset V → ℝ) :
    ∑ S ∈ quickDoubleCluster_const Vs ω, G S =
      ∑ T ∈ (quickDoubleCluster_comps Vs ω).powerset, G (quickDoubleCluster_lift Vs ω T) := by
  symm
  exact Finset.sum_nbij' (fun T ↦ quickDoubleCluster_lift Vs ω T)
    (fun S ↦ S.image (quickDoubleCluster_comp ω))
    (fun T _ ↦ quickDoubleCluster_lift_mem_const hω T)
    (fun S hS ↦ Finset.mem_powerset.mpr
      (Finset.image_subset_image (quickDoubleCluster_mem_const.mp hS).1))
    (fun T hT ↦ quickDoubleCluster_image_lift (Finset.mem_powerset.mp hT))
    (fun S hS ↦ quickDoubleCluster_lift_image hS) (fun _ _ ↦ rfl)

/-! ### Fair signs on the components -/

/-- The product of the spins of a lift over `A ⊆ Vs`, sorted by components. -/
theorem quickDoubleCluster_prod_spin_lift {Vs : Finset V} {ω : Finset (Sym2 V)} {A : Finset V}
    (hA : A ⊆ Vs) (T : Finset (quickDoubleCluster_graph ω).ConnectedComponent) :
    ∏ x ∈ A, spin (quickDoubleCluster_lift Vs ω T) x =
      ∏ c ∈ quickDoubleCluster_comps Vs ω,
        spin T c ^ (A.filter fun x ↦ quickDoubleCluster_comp ω x = c).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := quickDoubleCluster_comp ω)
    (t := quickDoubleCluster_comps Vs ω) fun x hx ↦ Finset.mem_image_of_mem _ (hA hx)]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  obtain ⟨hxA, hxc⟩ := Finset.mem_filter.mp hx
  rw [quickDoubleCluster_spin_lift T (hA hxA), hxc]

/-- If every component of `ω` contains an even number of points of `A ⊆ Vs`, the sum of
`∏_{x ∈ A} σ_x` over the component-constant configurations is `2^{k(ω)}`. -/
theorem quickDoubleCluster_sum_prod_spin_lift_of_evenOn (Vs : Finset V) {ω : Finset (Sym2 V)}
    {A : Finset V} (hA : A ⊆ Vs) (h : quickDoubleCluster_evenOn A ω) :
    ∑ T ∈ (quickDoubleCluster_comps Vs ω).powerset,
        ∏ x ∈ A, spin (quickDoubleCluster_lift Vs ω T) x =
      2 ^ (quickDoubleCluster_comps Vs ω).card := by
  rw [Finset.sum_congr rfl fun T _ ↦ quickDoubleCluster_prod_spin_lift hA T,
    sum_powerset_prod_spin_pow_aux]
  have h' : ∀ c ∈ quickDoubleCluster_comps Vs ω,
      Even (A.filter fun x ↦ quickDoubleCluster_comp ω x = c).card := fun c _ ↦ h c
  exact ite_eq_left h'

/-- If some component of `ω` contains an odd number of points of `A ⊆ Vs`, the sum of
`∏_{x ∈ A} σ_x` over the component-constant configurations vanishes. -/
theorem quickDoubleCluster_sum_prod_spin_lift_of_not_evenOn (Vs : Finset V)
    {ω : Finset (Sym2 V)} {A : Finset V} (hA : A ⊆ Vs) (h : ¬ quickDoubleCluster_evenOn A ω) :
    ∑ T ∈ (quickDoubleCluster_comps Vs ω).powerset,
        ∏ x ∈ A, spin (quickDoubleCluster_lift Vs ω T) x = 0 := by
  rw [Finset.sum_congr rfl fun T _ ↦ quickDoubleCluster_prod_spin_lift hA T,
    sum_powerset_prod_spin_pow_aux]
  have h' : ¬ ∀ c ∈ quickDoubleCluster_comps Vs ω,
      Even (A.filter fun x ↦ quickDoubleCluster_comp ω x = c).card := by
    intro hall
    refine h fun c ↦ ?_
    by_cases hc : c ∈ quickDoubleCluster_comps Vs ω
    · exact hall c hc
    · have hempty : (A.filter fun x ↦ quickDoubleCluster_comp ω x = c) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun x hx hxc ↦ hc ?_
        rw [← hxc]
        exact Finset.mem_image_of_mem _ (hA hx)
      rw [hempty, Finset.card_empty]
      exact Even.zero
  exact ite_eq_right h'

/-- For `u ≠ v`, every component contains an even number of points of `{u, v}` iff `u` and `v`
are connected by open bonds. -/
theorem quickDoubleCluster_evenOn_pair {ω : Finset (Sym2 V)} {u v : V} (huv : u ≠ v) :
    quickDoubleCluster_evenOn {u, v} ω ↔ (quickDoubleCluster_graph ω).Reachable u v := by
  rw [← quickDoubleCluster_comp_eq_iff]
  constructor
  · intro h
    by_contra hne
    have h1 := h (quickDoubleCluster_comp ω u)
    rw [Finset.filter_insert, Finset.filter_singleton] at h1
    simp [Ne.symm hne] at h1
  · intro h c
    rw [Finset.filter_insert, Finset.filter_singleton]
    by_cases hc : quickDoubleCluster_comp ω u = c
    · simp [hc, ← h, huv]
    · simp [hc, ← h]

omit [DecidableEq V] in
/-- Every component contains an even number (zero) of points of the empty set. -/
theorem quickDoubleCluster_evenOn_empty (ω : Finset (Sym2 V)) :
    quickDoubleCluster_evenOn (∅ : Finset V) ω := by
  intro c
  rw [Finset.filter_empty, Finset.card_empty]
  exact Even.zero

end Ising3D
