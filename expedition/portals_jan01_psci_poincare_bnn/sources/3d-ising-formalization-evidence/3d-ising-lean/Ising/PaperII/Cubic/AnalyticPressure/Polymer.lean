import Ising.PaperII.Cubic.AnalyticPressure.Definitions

/-!
# Polymers of a finite graph and the polymer decomposition (stage AF, I33)

`manuscript/cubic_ising_ams.tex`, Section 6 (tex 1083-1196). For a finite graph with edge set
`E : Finset (Sym2 V)` (on an arbitrary vertex type `V` with decidable equality; loops allowed) and
its per-edge even-subgraph polynomial `P_G = cubAA_P E`:

* `cubAF_vertex_recurrence` (eq. `bulk:polymer-vertex-recurrence`, tex 1188-1196): for every
  vertex `v`, `P_G = P_{G-v} + Σ_{γ ∋ v} w(γ) P_{G-V(γ)}`, the sum over the polymers of `G`
  through `v`;
* `cubAF_polymer_decomposition` (eq. `bulk:polymer-decomposition`, tex 1101-1111):
  `P_G = Σ_F Π_{γ ∈ F} w(γ)`, the sum over the finite families of pairwise compatible
  (vertex-disjoint) polymers.

Proofs. The vertex recurrence splits the even sets `A ⊆ E` according to whether `v` is a vertex
of `A`. Those avoiding `v` are the even subsets of `G - v`; an even set through `v` is the
disjoint union of the edges `cubAF_pm_comp A v` of the connected component of `v` (a polymer
through `v`) and of an even edge set avoiding its vertices, and conversely
(`cubAF_pm_sum_fibre`). The decomposition follows by strong induction on the number of vertices
of `G`: the family sum obeys the same recurrence (`cubAF_pm_families_rec`), since a family
either has no polymer through `v` (and is then a family of `G - v`) or a unique one `γ`, the
others forming a family of `G - V(γ)`.
-/

set_option autoImplicit false

namespace Ising3D

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Even edge sets and deletion of vertices -/

/-- The even subsets of `E`: the subsets `A ⊆ E` with empty boundary, the index set of the
sum `P_G = Σ_A x^A`. -/
def cubAF_pm_evens (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  E.powerset.filter fun A ↦ cubAA_bdry A = ∅

/-- The even-subgraph polynomial is the sum of the activities `w(A) = x^A` of the even
subsets. -/
theorem cubAF_pm_P_eq (E : Finset (Sym2 V)) :
    cubAA_P E = ∑ A ∈ cubAF_pm_evens E, cubAF_w A := rfl

/-- The boundary `∂A` is empty iff every vertex has even degree in `A`. -/
theorem cubAF_pm_bdry_eq_empty_iff {A : Finset (Sym2 V)} :
    cubAA_bdry A = ∅ ↔ ∀ x : V, Even (cubAA_deg A x) := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine forall_congr' fun x ↦ ?_
  rw [cubAA_mem_bdry, Nat.not_odd_iff_even]

/-- A set is an even subset of `E` iff it is contained in `E` and all its degrees are even. -/
theorem cubAF_pm_mem_evens {E A : Finset (Sym2 V)} :
    A ∈ cubAF_pm_evens E ↔ A ⊆ E ∧ ∀ x : V, Even (cubAA_deg A x) := by
  rw [cubAF_pm_evens, mem_filter, mem_powerset, cubAF_pm_bdry_eq_empty_iff]

/-- An edge of `G - U` is an edge of `G` meeting no vertex of `U`. -/
theorem cubAF_pm_mem_del {E : Finset (Sym2 V)} {U : Finset V} {e : Sym2 V} :
    e ∈ cubAF_del E U ↔ e ∈ E ∧ ∀ u ∈ U, u ∉ e := by
  rw [cubAF_del, mem_filter]

/-- An edge set lies in `G - U` iff it lies in `G` and its vertex set is disjoint from `U`. -/
theorem cubAF_pm_subset_del_iff {E γ : Finset (Sym2 V)} {U : Finset V} :
    γ ⊆ cubAF_del E U ↔ γ ⊆ E ∧ Disjoint (cubAA_verts γ) U := by
  constructor
  · intro h
    refine ⟨fun e he ↦ (cubAF_pm_mem_del.1 (h he)).1, disjoint_left.2 fun u hu huU ↦ ?_⟩
    obtain ⟨e, he, hue⟩ := cubAA_mem_verts.1 hu
    exact (cubAF_pm_mem_del.1 (h he)).2 u huU hue
  · rintro ⟨h, hd⟩ e he
    refine cubAF_pm_mem_del.2 ⟨h he, fun u huU hue ↦ ?_⟩
    exact disjoint_left.1 hd (cubAA_mem_verts.2 ⟨e, he, hue⟩) huU

/-- Deleting vertices does not create vertices: `V(G - U) ⊆ V(G)`. -/
theorem cubAF_pm_verts_del_subset (E : Finset (Sym2 V)) (U : Finset V) :
    cubAA_verts (cubAF_del E U) ⊆ cubAA_verts E := by
  intro x hx
  obtain ⟨e, he, hxe⟩ := cubAA_mem_verts.1 hx
  exact cubAA_mem_verts.2 ⟨e, (cubAF_pm_mem_del.1 he).1, hxe⟩

/-- Deleting a set `U` containing a vertex `v` of `G` strictly decreases the number of
vertices: `|V(G - U)| < |V(G)|`. -/
theorem cubAF_pm_card_verts_del_lt {E : Finset (Sym2 V)} {U : Finset V} {v : V} (hvU : v ∈ U)
    (hv : v ∈ cubAA_verts E) : (cubAA_verts (cubAF_del E U)).card < (cubAA_verts E).card := by
  refine card_lt_card ((ssubset_iff_of_subset (cubAF_pm_verts_del_subset E U)).2 ⟨v, hv, ?_⟩)
  intro h
  obtain ⟨e, he, hve⟩ := cubAA_mem_verts.1 h
  exact (cubAF_pm_mem_del.1 he).2 v hvU hve

/-! ### Polymers and families of a subgraph -/

/-- Membership in the set of polymers of `E` is the polymer property. -/
theorem cubAF_pm_mem_polymers {E γ : Finset (Sym2 V)} :
    γ ∈ cubAF_polymers E ↔ cubAF_IsPolymer E γ := by
  classical
  rw [cubAF_polymers, mem_filter, mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

/-- The polymers through `v` are the polymers `γ` of `E` with `v ∈ V(γ)`. -/
theorem cubAF_pm_mem_polymersAt {E γ : Finset (Sym2 V)} {v : V} :
    γ ∈ cubAF_polymersAt E v ↔ cubAF_IsPolymer E γ ∧ v ∈ cubAA_verts γ := by
  rw [cubAF_polymersAt, mem_filter, cubAF_pm_mem_polymers]

/-- The polymers of `G - U` are the polymers of `G` whose vertex set avoids `U`. -/
theorem cubAF_pm_isPolymer_del {E γ : Finset (Sym2 V)} {U : Finset V} :
    cubAF_IsPolymer (cubAF_del E U) γ ↔
      cubAF_IsPolymer E γ ∧ Disjoint (cubAA_verts γ) U := by
  unfold cubAF_IsPolymer
  rw [cubAF_pm_subset_del_iff]
  tauto

/-- A family of `E` is a finite set of polymers of `E` which are pairwise compatible. -/
theorem cubAF_pm_mem_families {E : Finset (Sym2 V)} {F : Finset (Finset (Sym2 V))} :
    F ∈ cubAF_families E ↔ (∀ γ ∈ F, cubAF_IsPolymer E γ) ∧
      (F : Set (Finset (Sym2 V))).Pairwise cubAF_Compat := by
  classical
  rw [cubAF_families, mem_filter, mem_powerset]
  refine Iff.and ⟨fun h γ hγ ↦ cubAF_pm_mem_polymers.1 (h hγ),
    fun h γ hγ ↦ cubAF_pm_mem_polymers.2 (h γ hγ)⟩ Iff.rfl

/-- The families of `G - U` are the families of `G` all of whose polymers avoid `U`. -/
theorem cubAF_pm_mem_families_del {E : Finset (Sym2 V)} {U : Finset V}
    {F : Finset (Finset (Sym2 V))} :
    F ∈ cubAF_families (cubAF_del E U) ↔
      F ∈ cubAF_families E ∧ ∀ γ ∈ F, Disjoint (cubAA_verts γ) U := by
  simp only [cubAF_pm_mem_families, cubAF_pm_isPolymer_del]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun γ hγ ↦ (h1 γ hγ).1, h2⟩, fun γ hγ ↦ (h1 γ hγ).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun γ hγ ↦ ⟨h1 γ hγ, h3 γ hγ⟩, h2⟩

/-- The family sum obeys the vertex recurrence: for every vertex `v`,
`Σ_{F ∈ 𝓕(G)} w(F) = Σ_{F ∈ 𝓕(G-v)} w(F) + Σ_{γ ∋ v} w(γ) Σ_{F ∈ 𝓕(G-V(γ))} w(F)`, where
`w(F) = Π_{γ ∈ F} w(γ)`. A family either has no polymer through `v` or exactly one, `γ`, and
then the remaining polymers form a family of `G - V(γ)`. -/
theorem cubAF_pm_families_rec (E : Finset (Sym2 V)) (v : V) :
    ∑ F ∈ cubAF_families E, ∏ γ ∈ F, cubAF_w γ =
      ∑ F ∈ cubAF_families (cubAF_del E {v}), ∏ γ ∈ F, cubAF_w γ +
      ∑ γ ∈ cubAF_polymersAt E v, cubAF_w γ *
        ∑ F ∈ cubAF_families (cubAF_del E (cubAA_verts γ)), ∏ δ ∈ F, cubAF_w δ := by
  rw [← sum_filter_not_add_sum_filter (cubAF_families E)
    (fun F ↦ ∃ γ ∈ F, v ∈ cubAA_verts γ)]
  congr 1
  · refine sum_congr ?_ fun _ _ ↦ rfl
    ext F
    rw [mem_filter, cubAF_pm_mem_families_del]
    simp only [disjoint_singleton_right, not_exists, not_and]
  · simp_rw [mul_sum]
    rw [sum_sigma']
    symm
    refine sum_bij (fun x _ ↦ insert x.1 x.2) ?_ ?_ ?_ ?_
    · rintro ⟨γ, F⟩ hx
      rw [mem_sigma, cubAF_pm_mem_polymersAt, cubAF_pm_mem_families_del] at hx
      obtain ⟨⟨hγ, hvγ⟩, hF, hFd⟩ := hx
      rw [cubAF_pm_mem_families] at hF
      refine mem_filter.2 ⟨cubAF_pm_mem_families.2 ⟨?_, ?_⟩, γ, mem_insert_self _ _, hvγ⟩
      · intro δ hδ
        rcases mem_insert.1 hδ with rfl | hδ
        · exact hγ
        · exact hF.1 δ hδ
      · rw [coe_insert, Set.pairwise_insert]
        exact ⟨hF.2, fun δ hδ _ ↦ ⟨(hFd δ hδ).symm, hFd δ hδ⟩⟩
    · rintro ⟨γ₁, F₁⟩ h₁ ⟨γ₂, F₂⟩ h₂ heq
      simp only at heq
      rw [mem_sigma, cubAF_pm_mem_polymersAt, cubAF_pm_mem_families_del] at h₁ h₂
      obtain ⟨⟨-, hv₁⟩, -, hd₁⟩ := h₁
      obtain ⟨⟨-, hv₂⟩, -, hd₂⟩ := h₂
      have hγ : γ₁ = γ₂ := by
        have hmem : γ₁ ∈ insert γ₂ F₂ := heq ▸ mem_insert_self γ₁ F₁
        rcases mem_insert.1 hmem with h | h
        · exact h
        · exact (disjoint_left.1 (hd₂ γ₁ h) hv₁ hv₂).elim
      subst hγ
      have hn₁ : γ₁ ∉ F₁ := fun h ↦ disjoint_left.1 (hd₁ γ₁ h) hv₁ hv₁
      have hn₂ : γ₁ ∉ F₂ := fun h ↦ disjoint_left.1 (hd₂ γ₁ h) hv₁ hv₁
      have hF : F₁ = F₂ := by
        rw [← erase_insert hn₁, heq, erase_insert hn₂]
      subst hF
      rfl
    · intro F hF
      rw [mem_filter, cubAF_pm_mem_families] at hF
      obtain ⟨⟨hpol, hpw⟩, γ, hγF, hvγ⟩ := hF
      refine ⟨⟨γ, F.erase γ⟩, ?_, insert_erase hγF⟩
      rw [mem_sigma, cubAF_pm_mem_polymersAt, cubAF_pm_mem_families_del,
        cubAF_pm_mem_families]
      refine ⟨⟨hpol γ hγF, hvγ⟩, ⟨fun δ hδ ↦ hpol δ (mem_of_mem_erase hδ),
        hpw.mono (coe_subset.2 (erase_subset γ F))⟩, fun δ hδ ↦ ?_⟩
      exact hpw (mem_of_mem_erase hδ) hγF (ne_of_mem_erase hδ)
    · rintro ⟨γ, F⟩ hx
      rw [mem_sigma, cubAF_pm_mem_polymersAt, cubAF_pm_mem_families_del] at hx
      obtain ⟨⟨-, hvγ⟩, -, hd⟩ := hx
      have hn : γ ∉ F := fun h ↦ disjoint_left.1 (hd γ h) hvγ hvγ
      rw [prod_insert hn]

/-! ### The connected component of a vertex -/

omit [DecidableEq V] in
/-- A property of vertices that holds at `v` and is inherited along every edge `s(x, y)` of
`S` with `x ≠ y` holds at every vertex reachable from `v` in the graph of `S`. -/
theorem cubAF_pm_reach_closed {S : Finset (Sym2 V)} {P : V → Prop}
    (hcl : ∀ x y, P x → s(x, y) ∈ S → x ≠ y → P y) {v z : V} (hv : P v)
    (h : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v z) : P z := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hv
  | cons hadj _ ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact ih (hcl _ _ hv (by exact_mod_cast hadj.1) hadj.2)

open Classical in
/-- The edges of `S` in the connected component of `v`: those with an end reachable from `v`
in the graph of `S`. -/
noncomputable def cubAF_pm_comp (S : Finset (Sym2 V)) (v : V) : Finset (Sym2 V) :=
  S.filter fun e ↦ ∃ x ∈ e, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v x

omit [DecidableEq V] in
/-- An edge belongs to the component of `v` iff it is in `S` and has an end reachable from
`v`. -/
theorem cubAF_pm_mem_comp {S : Finset (Sym2 V)} {v : V} {e : Sym2 V} :
    e ∈ cubAF_pm_comp S v ↔
      e ∈ S ∧ ∃ x ∈ e, (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v x := by
  classical
  rw [cubAF_pm_comp, mem_filter]

/-- Every end of an edge of the component of `v` is reachable from `v`. -/
theorem cubAF_pm_comp_reach {S : Finset (Sym2 V)} {v : V} {e : Sym2 V}
    (he : e ∈ cubAF_pm_comp S v) {y : V} (hy : y ∈ e) :
    (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v y := by
  obtain ⟨heS, x, hx, hr⟩ := cubAF_pm_mem_comp.mp he
  by_cases hxy : x = y
  · exact hxy ▸ hr
  · have hexy : e = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
    subst hexy
    exact hr.trans (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨by exact_mod_cast heS, hxy⟩))

omit [DecidableEq V] in
/-- A vertex reachable from `v` in the graph of `S` is reachable from `v` using only edges of
the component of `v`. -/
theorem cubAF_pm_comp_reach_comp {S : Finset (Sym2 V)} {v z : V}
    (h : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v z) :
    (SimpleGraph.fromEdgeSet (cubAF_pm_comp S v : Set (Sym2 V))).Reachable v z := by
  have key : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v z ∧
      (SimpleGraph.fromEdgeSet (cubAF_pm_comp S v : Set (Sym2 V))).Reachable v z := by
    refine cubAF_pm_reach_closed (S := S)
      (P := fun z ↦ (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v z ∧
        (SimpleGraph.fromEdgeSet (cubAF_pm_comp S v : Set (Sym2 V))).Reachable v z) ?_
      ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩ h
    rintro x y ⟨h1, h2⟩ hxy hne
    have hmem : s(x, y) ∈ cubAF_pm_comp S v :=
      cubAF_pm_mem_comp.mpr ⟨hxy, x, Sym2.mem_mk_left x y, h1⟩
    exact ⟨h1.trans (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨by exact_mod_cast hxy, hne⟩)),
      h2.trans (SimpleGraph.Adj.reachable
        ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨by exact_mod_cast hmem, hne⟩))⟩
  exact key.2

/-- The component of `v` in an even edge set is even. -/
theorem cubAF_pm_comp_even {S : Finset (Sym2 V)} (hS : ∀ x, Even (cubAA_deg S x)) (v : V) :
    ∀ x, Even (cubAA_deg (cubAF_pm_comp S v) x) := by
  intro x
  by_cases hr : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v x
  · have hfil : (cubAF_pm_comp S v).filter (fun e ↦ x ∈ e) = S.filter (fun e ↦ x ∈ e) := by
      ext e
      simp only [mem_filter, cubAF_pm_mem_comp]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, x, h.2, hr⟩, h.2⟩⟩
    rw [cubAA_deg, hfil]
    exact hS x
  · have hfil : (cubAF_pm_comp S v).filter (fun e ↦ x ∈ e) = ∅ :=
      filter_eq_empty_iff.mpr fun e he hx ↦ hr (cubAF_pm_comp_reach he hx)
    rw [cubAA_deg, hfil]
    simp

/-- The complement of the component of `v` in an even edge set is even. -/
theorem cubAF_pm_sdiff_comp_even {S : Finset (Sym2 V)} (hS : ∀ x, Even (cubAA_deg S x))
    (v : V) : ∀ x, Even (cubAA_deg (S \ cubAF_pm_comp S v) x) := by
  intro x
  by_cases hr : (SimpleGraph.fromEdgeSet (S : Set (Sym2 V))).Reachable v x
  · have hfil : (S \ cubAF_pm_comp S v).filter (fun e ↦ x ∈ e) = ∅ :=
      filter_eq_empty_iff.mpr fun e he hx ↦
        (mem_sdiff.mp he).2 (cubAF_pm_mem_comp.mpr ⟨(mem_sdiff.mp he).1, x, hx, hr⟩)
    rw [cubAA_deg, hfil]
    simp
  · have hfil : (S \ cubAF_pm_comp S v).filter (fun e ↦ x ∈ e) =
        S.filter (fun e ↦ x ∈ e) := by
      ext e
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩,
        fun h ↦ ⟨⟨h.1, fun hc ↦ hr (cubAF_pm_comp_reach hc h.2)⟩, h.2⟩⟩
    rw [cubAA_deg, hfil]
    exact hS x

/-- The component of `v` is connected. -/
theorem cubAF_pm_comp_conn (S : Finset (Sym2 V)) (v : V) :
    cubAA_IsConn (cubAF_pm_comp S v) := by
  intro x hx y hy
  obtain ⟨e, he, hxe⟩ := cubAA_mem_verts.mp hx
  obtain ⟨f, hf, hyf⟩ := cubAA_mem_verts.mp hy
  exact (cubAF_pm_comp_reach_comp (cubAF_pm_comp_reach he hxe)).symm.trans
    (cubAF_pm_comp_reach_comp (cubAF_pm_comp_reach hf hyf))

/-- For an even set `S ⊆ E` through `v`, the component of `v` is a polymer of `E` through
`v`. -/
theorem cubAF_pm_comp_mem {E S : Finset (Sym2 V)} {v : V} (hSE : S ⊆ E)
    (hS : ∀ x, Even (cubAA_deg S x)) (hv : v ∈ cubAA_verts S) :
    cubAF_pm_comp S v ∈ cubAF_polymersAt E v := by
  obtain ⟨e, he, hve⟩ := cubAA_mem_verts.mp hv
  have hec : e ∈ cubAF_pm_comp S v :=
    cubAF_pm_mem_comp.mpr ⟨he, v, hve, SimpleGraph.Reachable.refl v⟩
  rw [cubAF_pm_mem_polymersAt]
  exact ⟨⟨⟨e, hec⟩, fun f hf ↦ hSE (cubAF_pm_mem_comp.mp hf).1, cubAF_pm_comp_conn S v,
    cubAF_pm_comp_even hS v⟩, cubAA_mem_verts.mpr ⟨e, hec, hve⟩⟩

/-- No edge of `S` outside the component of `v` meets a vertex of the component. -/
theorem cubAF_pm_sdiff_comp_avoid {S : Finset (Sym2 V)} {v : V} {e : Sym2 V}
    (he : e ∈ S \ cubAF_pm_comp S v) :
    ∀ w ∈ cubAA_verts (cubAF_pm_comp S v), w ∉ e := by
  intro w hw hwe
  obtain ⟨f, hf, hwf⟩ := cubAA_mem_verts.mp hw
  exact (mem_sdiff.mp he).2
    (cubAF_pm_mem_comp.mpr ⟨(mem_sdiff.mp he).1, w, hwe, cubAF_pm_comp_reach hf hwf⟩)

/-- An edge set avoiding all vertices of `A` is disjoint from `A`. -/
theorem cubAF_pm_disjoint {A T : Finset (Sym2 V)}
    (hT : ∀ e ∈ T, ∀ w ∈ cubAA_verts A, w ∉ e) : Disjoint A T := by
  rw [disjoint_left]
  intro e heA heT
  induction e using Sym2.ind with
  | h a b =>
    exact hT _ heT a (cubAA_mem_verts.mpr ⟨_, heA, Sym2.mem_mk_left a b⟩)
      (Sym2.mem_mk_left a b)

/-- The union of two disjoint even edge sets is even. -/
theorem cubAF_pm_union_even {A T : Finset (Sym2 V)} (hA : ∀ x, Even (cubAA_deg A x))
    (hT : ∀ x, Even (cubAA_deg T x)) (hd : Disjoint A T) :
    ∀ x, Even (cubAA_deg (A ∪ T) x) := by
  intro x
  rw [cubAA_deg, filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  exact (hA x).add (hT x)

/-- If `A` is connected through `v` and `T` avoids all vertices of `A`, the component of `v`
in `A ∪ T` is `A`. -/
theorem cubAF_pm_comp_union {A T : Finset (Sym2 V)} {v : V} (hA : cubAA_IsConn A)
    (hv : v ∈ cubAA_verts A) (hT : ∀ e ∈ T, ∀ w ∈ cubAA_verts A, w ∉ e) :
    cubAF_pm_comp (A ∪ T) v = A := by
  ext e
  rw [cubAF_pm_mem_comp]
  constructor
  · rintro ⟨he, x, hxe, hr⟩
    have hx : x ∈ cubAA_verts A := by
      refine cubAF_pm_reach_closed (S := A ∪ T) (P := fun z ↦ z ∈ cubAA_verts A) ?_ hv hr
      intro a b ha hab _
      rcases mem_union.mp hab with h | h
      · exact cubAA_mem_verts.mpr ⟨_, h, Sym2.mem_mk_right a b⟩
      · exact absurd (Sym2.mem_mk_left a b) (hT _ h a ha)
    rcases mem_union.mp he with h | h
    · exact h
    · exact absurd hxe (hT e h x hx)
  · intro he
    refine ⟨mem_union_left _ he, ?_⟩
    induction e using Sym2.ind with
    | h a b =>
      refine ⟨a, Sym2.mem_mk_left a b, ?_⟩
      have hr := hA v hv a (cubAA_mem_verts.mpr ⟨_, he, Sym2.mem_mk_left a b⟩)
      exact hr.mono (SimpleGraph.fromEdgeSet_mono (by exact_mod_cast subset_union_left))

/-! ### The vertex recurrence -/

/-- The even subsets of `E` not through `v` are the even subsets of `G - v`. -/
theorem cubAF_pm_evens_filter_notMem (E : Finset (Sym2 V)) (v : V) :
    (cubAF_pm_evens E).filter (fun S ↦ ¬ v ∈ cubAA_verts S) =
      cubAF_pm_evens (cubAF_del E {v}) := by
  ext S
  rw [mem_filter, cubAF_pm_mem_evens, cubAF_pm_mem_evens, cubAF_pm_subset_del_iff,
    disjoint_singleton_right]
  tauto

/-- The even subsets of `E` whose component of `v` is a given polymer `γ ∋ v`: the sum of their
activities is `w(γ) P_{G - V(γ)}` (the rest of such a set is an even subset of `G - V(γ)`). -/
theorem cubAF_pm_sum_fibre (E : Finset (Sym2 V)) (v : V) {γ : Finset (Sym2 V)}
    (hγ : γ ∈ cubAF_polymersAt E v) :
    ∑ S ∈ ((cubAF_pm_evens E).filter fun S ↦ v ∈ cubAA_verts S).filter
        (fun S ↦ cubAF_pm_comp S v = γ), cubAF_w S =
      cubAF_w γ * cubAA_P (cubAF_del E (cubAA_verts γ)) := by
  rw [cubAF_pm_mem_polymersAt] at hγ
  obtain ⟨⟨-, hγE, hγc, hγev⟩, hvγ⟩ := hγ
  rw [cubAF_pm_P_eq, mul_sum]
  refine sum_nbij' (fun S ↦ S \ γ) (fun T ↦ γ ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, cubAF_pm_mem_evens] at hS
    obtain ⟨⟨⟨hSE, hSev⟩, -⟩, rfl⟩ := hS
    refine cubAF_pm_mem_evens.mpr ⟨fun e he ↦ cubAF_pm_mem_del.mpr
      ⟨hSE (mem_sdiff.mp he).1, cubAF_pm_sdiff_comp_avoid he⟩, cubAF_pm_sdiff_comp_even hSev v⟩
  · intro T hT
    rw [cubAF_pm_mem_evens] at hT
    obtain ⟨hTE, hTev⟩ := hT
    have hav : ∀ e ∈ T, ∀ w ∈ cubAA_verts γ, w ∉ e := fun e he ↦
      (cubAF_pm_mem_del.mp (hTE he)).2
    simp only [mem_filter, cubAF_pm_mem_evens]
    refine ⟨⟨⟨union_subset hγE fun e he ↦ (cubAF_pm_mem_del.mp (hTE he)).1,
      cubAF_pm_union_even hγev hTev (cubAF_pm_disjoint hav)⟩, ?_⟩,
      cubAF_pm_comp_union hγc hvγ hav⟩
    obtain ⟨e, he, hve⟩ := cubAA_mem_verts.mp hvγ
    exact cubAA_mem_verts.mpr ⟨e, mem_union_left _ he, hve⟩
  · intro S hS
    simp only [mem_filter] at hS
    obtain ⟨-, rfl⟩ := hS
    exact union_sdiff_of_subset fun e he ↦ (cubAF_pm_mem_comp.mp he).1
  · intro T hT
    rw [cubAF_pm_mem_evens] at hT
    exact union_sdiff_cancel_left
      (cubAF_pm_disjoint fun e he ↦ (cubAF_pm_mem_del.mp (hT.1 he)).2)
  · intro S hS
    simp only [mem_filter] at hS
    obtain ⟨-, rfl⟩ := hS
    simp only [cubAF_w]
    rw [mul_comm, prod_sdiff fun e he ↦ (cubAF_pm_mem_comp.mp he).1]

/-- The vertex recurrence (eq. `bulk:polymer-vertex-recurrence`): splitting the even sets
`A ⊆ E` by whether `v ∈ V(A)`, and the latter by the component of `v` in `A`,
`P_G = P_{G-v} + Σ_{γ ∋ v} w(γ) P_{G-V(γ)}`. -/
theorem cubAF_pm_vertex_rec (E : Finset (Sym2 V)) (v : V) :
    cubAA_P E = cubAA_P (cubAF_del E {v}) +
      ∑ γ ∈ cubAF_polymersAt E v, cubAF_w γ * cubAA_P (cubAF_del E (cubAA_verts γ)) := by
  have hmaps : ∀ S ∈ (cubAF_pm_evens E).filter (fun S ↦ v ∈ cubAA_verts S),
      cubAF_pm_comp S v ∈ cubAF_polymersAt E v := by
    intro S hS
    rw [mem_filter, cubAF_pm_mem_evens] at hS
    exact cubAF_pm_comp_mem hS.1.1 hS.1.2 hS.2
  rw [cubAF_pm_P_eq E,
    ← sum_filter_not_add_sum_filter (cubAF_pm_evens E) (fun S ↦ v ∈ cubAA_verts S),
    cubAF_pm_evens_filter_notMem, ← cubAF_pm_P_eq, ← sum_fiberwise_of_maps_to hmaps]
  congr 1
  exact sum_congr rfl fun γ hγ ↦ cubAF_pm_sum_fibre E v hγ

/-! ### The polymer decomposition -/

/-- A graph without vertices has no edge, and both sides of the polymer decomposition equal
`1` (only the empty edge set and the empty family contribute). -/
theorem cubAF_pm_decomposition_of_verts_empty {E : Finset (Sym2 V)}
    (h : cubAA_verts E = ∅) :
    cubAA_P E = ∑ F ∈ cubAF_families E, ∏ γ ∈ F, cubAF_w γ := by
  have hE : E = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have ha : a ∈ cubAA_verts E := cubAA_mem_verts.2 ⟨_, he, Sym2.mem_mk_left a b⟩
      rw [h] at ha
      exact notMem_empty a ha
  subst hE
  have hpol : cubAF_polymers (∅ : Finset (Sym2 V)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro γ hγ
    obtain ⟨⟨e, he⟩, hsub, -⟩ := cubAF_pm_mem_polymers.1 hγ
    exact notMem_empty e (hsub he)
  have hfam : cubAF_families (∅ : Finset (Sym2 V)) = {∅} := by
    rw [cubAF_families, hpol, powerset_empty]
    simp
  rw [hfam, sum_singleton, prod_empty, cubAA_P, powerset_empty,
    filter_true_of_mem fun A hA ↦ by rw [mem_singleton.1 hA]; exact cubAA_bdry_empty,
    sum_singleton, prod_empty]

/-- **Polymer decomposition** (tex 1101-1111, eq. `bulk:polymer-decomposition`):
`P_G = Σ_𝓕 ∏_{γ ∈ 𝓕} w(γ)`, the sum over the finite families of pairwise compatible polymers
(the empty family contributes `1`). -/
theorem cubAF_polymer_decomposition (E : Finset (Sym2 V)) :
    cubAA_P E = ∑ F ∈ cubAF_families E, ∏ γ ∈ F, cubAF_w γ := by
  induction hn : (cubAA_verts E).card using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    rcases (cubAA_verts E).eq_empty_or_nonempty with h0 | ⟨v, hv⟩
    · exact cubAF_pm_decomposition_of_verts_empty h0
    · subst hn
      rw [cubAF_pm_vertex_rec E v, cubAF_pm_families_rec E v,
        ih _ (cubAF_pm_card_verts_del_lt (mem_singleton_self v) hv) _ rfl]
      refine congrArg (_ + ·) (sum_congr rfl fun γ hγ ↦ ?_)
      rw [ih _ (cubAF_pm_card_verts_del_lt (cubAF_pm_mem_polymersAt.1 hγ).2 hv) _ rfl]

/-- **Vertex recurrence** (tex 1188-1196, eq. `bulk:polymer-vertex-recurrence`):
`P_G = P_{G-v} + Σ_{γ ∋ v} w(γ) P_{G-V(γ)}`, the sum over the polymers whose vertex set contains
`v`. -/
theorem cubAF_vertex_recurrence (E : Finset (Sym2 V)) (v : V) :
    cubAA_P E = cubAA_P (cubAF_del E {v}) +
      ∑ γ ∈ cubAF_polymersAt E v, cubAF_w γ * cubAA_P (cubAF_del E (cubAA_verts γ)) :=
  cubAF_pm_vertex_rec E v

end Ising3D
