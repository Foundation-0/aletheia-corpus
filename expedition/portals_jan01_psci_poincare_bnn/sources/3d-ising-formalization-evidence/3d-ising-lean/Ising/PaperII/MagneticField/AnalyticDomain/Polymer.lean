import Ising.PaperII.MagneticField.AnalyticDomain.Definitions
import Ising.PaperII.Cubic.AnalyticPressure.Polymer
import Ising.PaperII.Cubic.FiniteGraphs.Graph

/-!
# The vertex recurrence of the field polynomial (stage ExAK, tex l.4007-4009)

Paper: `cubic_ising_onsager.tex`, appendix `field:app-locality`, l.4007-4009: "use nonempty
connected edge sets as polymers, with incompatible polymers sharing vertices. … On an allowed
vertex set `S`, split the polymer partition function according to whether the vertex `u` belongs
to a polymer." For a finite loop-free graph `G` with edge set `E` and
`P_G(v, q) = Σ_{A ⊆ E} v^{|A|} q^{|∂A|/2}` (`exAK_gP E`):

* `exAK_pm_w_union`: the weight `w(A) = v^{|A|} q^{|∂A|/2}` is multiplicative on loop-free edge
  sets without a common vertex (the odd-boundary sizes add and are even);
* `exAK_vertex_recurrence`: `P_G = P_{G-u} + Σ_{γ ∋ u} w(γ) P_{G-V(γ)}`, the sum over the
  polymers (nonempty connected edge sets) through `u`;
* `exAK_ev_recurrence`: the same identity for the values at a complex point `(v, q)`.

Proof. Split the edge sets `A ⊆ E` according to whether `u` is a vertex of `A`. Those avoiding
`u` are the subsets of `G - u`; a set through `u` is the disjoint union of the edges of the
connected component of `u` (`cubAF_pm_comp A u`, a polymer through `u`) and of an edge set
avoiding the vertices of that component, and conversely.
-/

set_option autoImplicit false

namespace Ising3D

open Finset

variable {V : Type*} [DecidableEq V]

/-- The field polynomial is the sum of the weights of all edge subsets. -/
theorem exAK_pm_gP_eq (E : Finset (Sym2 V)) : exAK_gP E = ∑ A ∈ E.powerset, exAK_w A := rfl

/-- Membership in the set of polymers of `E` is the polymer property. -/
theorem exAK_pm_mem_polymers {E γ : Finset (Sym2 V)} :
    γ ∈ exAK_polymers E ↔ exAK_IsPolymer E γ := by
  classical
  rw [exAK_polymers, mem_filter, mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.1, h⟩⟩

/-- The polymers through `u` are the polymers `γ` of `E` with `u ∈ V(γ)`. -/
theorem exAK_pm_mem_polymersAt {E γ : Finset (Sym2 V)} {u : V} :
    γ ∈ exAK_polymersAt E u ↔ exAK_IsPolymer E γ ∧ u ∈ cubAA_verts γ := by
  rw [exAK_polymersAt, mem_filter, exAK_pm_mem_polymers]

/-- **Multiplicativity of the weight** (tex l.4000, l.4007): for loop-free edge sets `A`, `T`
without a common vertex, `w(A ∪ T) = w(A) w(T)`, because `|A ∪ T| = |A| + |T|`, the odd
boundaries are disjoint with union `∂(A ∪ T)`, and both have even cardinality. -/
theorem exAK_pm_w_union {A T : Finset (Sym2 V)} (h : Disjoint (cubAA_verts A) (cubAA_verts T))
    (hA : ∀ e ∈ A, ¬ e.IsDiag) (hT : ∀ e ∈ T, ¬ e.IsDiag) :
    exAK_w (A ∪ T) = exAK_w A * exAK_w T := by
  have hd := cubAA_disjoint_of_disjoint_verts h
  have hb : Disjoint (cubAA_bdry A) (cubAA_bdry T) :=
    (h.mono_left (cubAA_bdry_subset_verts A)).mono_right (cubAA_bdry_subset_verts T)
  obtain ⟨c₁, hc₁⟩ := cubAA_even_card_bdry A hA
  obtain ⟨c₂, hc₂⟩ := cubAA_even_card_bdry T hT
  have hdiv : ((cubAA_bdry A).card + (cubAA_bdry T).card) / 2 =
      (cubAA_bdry A).card / 2 + (cubAA_bdry T).card / 2 := by omega
  unfold exAK_w
  rw [card_union_of_disjoint hd, cubAA_bdry_union h, card_union_of_disjoint hb, hdiv, pow_add,
    pow_add]
  ring

/-- The edge subsets of `E` not through `u` are the edge subsets of `G - u`. -/
theorem exAK_pm_powerset_filter_notMem (E : Finset (Sym2 V)) (u : V) :
    E.powerset.filter (fun S ↦ ¬ u ∈ cubAA_verts S) = (cubAF_del E {u}).powerset := by
  ext S
  rw [mem_filter, mem_powerset, mem_powerset, cubAF_pm_subset_del_iff, disjoint_singleton_right]

/-- For an edge set `S ⊆ E` through `u`, the component of `u` is a polymer of `E` through
`u`. -/
theorem exAK_pm_comp_mem {E S : Finset (Sym2 V)} {u : V} (hSE : S ⊆ E)
    (hu : u ∈ cubAA_verts S) : cubAF_pm_comp S u ∈ exAK_polymersAt E u := by
  obtain ⟨e, he, hue⟩ := cubAA_mem_verts.mp hu
  have hec : e ∈ cubAF_pm_comp S u :=
    cubAF_pm_mem_comp.mpr ⟨he, u, hue, SimpleGraph.Reachable.refl u⟩
  rw [exAK_pm_mem_polymersAt]
  exact ⟨⟨⟨e, hec⟩, fun f hf ↦ hSE (cubAF_pm_mem_comp.mp hf).1, cubAF_pm_comp_conn S u⟩,
    cubAA_mem_verts.mpr ⟨e, hec, hue⟩⟩

/-- The edge subsets of a loop-free `E` whose component of `u` is a given polymer `γ ∋ u`: the
sum of their weights is `w(γ) P_{G - V(γ)}` (the rest of such a set is an arbitrary edge subset
of `G - V(γ)`, and the weight is multiplicative). -/
theorem exAK_pm_sum_fibre (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (u : V)
    {γ : Finset (Sym2 V)} (hγ : γ ∈ exAK_polymersAt E u) :
    ∑ S ∈ (E.powerset.filter fun S ↦ u ∈ cubAA_verts S).filter
        (fun S ↦ cubAF_pm_comp S u = γ), exAK_w S =
      exAK_w γ * exAK_gP (cubAF_del E (cubAA_verts γ)) := by
  rw [exAK_pm_mem_polymersAt] at hγ
  obtain ⟨⟨-, hγE, hγc⟩, huγ⟩ := hγ
  rw [exAK_pm_gP_eq, mul_sum]
  refine sum_nbij' (fun S ↦ S \ γ) (fun T ↦ γ ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS
    obtain ⟨⟨hSE, -⟩, rfl⟩ := hS
    exact mem_powerset.mpr fun e he ↦ cubAF_pm_mem_del.mpr
      ⟨hSE (mem_sdiff.mp he).1, cubAF_pm_sdiff_comp_avoid he⟩
  · intro T hT
    rw [mem_powerset] at hT
    have hav : ∀ e ∈ T, ∀ w ∈ cubAA_verts γ, w ∉ e := fun e he ↦
      (cubAF_pm_mem_del.mp (hT he)).2
    simp only [mem_filter, mem_powerset]
    refine ⟨⟨union_subset hγE fun e he ↦ (cubAF_pm_mem_del.mp (hT he)).1, ?_⟩,
      cubAF_pm_comp_union hγc huγ hav⟩
    obtain ⟨e, he, hue⟩ := cubAA_mem_verts.mp huγ
    exact cubAA_mem_verts.mpr ⟨e, mem_union_left _ he, hue⟩
  · intro S hS
    simp only [mem_filter] at hS
    obtain ⟨-, rfl⟩ := hS
    exact union_sdiff_of_subset fun e he ↦ (cubAF_pm_mem_comp.mp he).1
  · intro T hT
    rw [mem_powerset] at hT
    exact union_sdiff_cancel_left
      (cubAF_pm_disjoint fun e he ↦ (cubAF_pm_mem_del.mp (hT he)).2)
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS
    obtain ⟨⟨hSE, -⟩, rfl⟩ := hS
    have hsub : cubAF_pm_comp S u ⊆ S := fun e he ↦ (cubAF_pm_mem_comp.mp he).1
    have hdv : Disjoint (cubAA_verts (cubAF_pm_comp S u))
        (cubAA_verts (S \ cubAF_pm_comp S u)) := by
      rw [disjoint_left]
      intro w hw hw2
      obtain ⟨e, he, hwe⟩ := cubAA_mem_verts.mp hw2
      exact cubAF_pm_sdiff_comp_avoid he w hw hwe
    rw [← exAK_pm_w_union hdv (fun e he ↦ hE e (hSE (hsub he)))
      (fun e he ↦ hE e (hSE (mem_sdiff.mp he).1)), union_sdiff_of_subset hsub]

/-- **Vertex recurrence** (tex l.4009): for a loop-free graph and every vertex `u`,
`P_G = P_{G-u} + Σ_{γ ∋ u} w(γ) P_{G-V(γ)}`, the sum over the polymers (nonempty connected edge
sets) whose vertex set contains `u`; the edge sets `A ⊆ E` are split by whether `u ∈ V(A)`, and
the latter by the component of `u` in `A`. -/
theorem exAK_vertex_recurrence (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (u : V) :
    exAK_gP E = exAK_gP (cubAF_del E {u}) +
      ∑ γ ∈ exAK_polymersAt E u, exAK_w γ * exAK_gP (cubAF_del E (cubAA_verts γ)) := by
  have hmaps : ∀ S ∈ E.powerset.filter (fun S ↦ u ∈ cubAA_verts S),
      cubAF_pm_comp S u ∈ exAK_polymersAt E u := by
    intro S hS
    rw [mem_filter, mem_powerset] at hS
    exact exAK_pm_comp_mem hS.1 hS.2
  rw [exAK_pm_gP_eq E,
    ← sum_filter_not_add_sum_filter E.powerset (fun S ↦ u ∈ cubAA_verts S),
    exAK_pm_powerset_filter_notMem, ← exAK_pm_gP_eq, ← sum_fiberwise_of_maps_to hmaps]
  congr 1
  exact sum_congr rfl fun γ hγ ↦ exAK_pm_sum_fibre E hE u hγ

/-! ### Values at complex points -/

/-- The value of the weight: `w(γ)(v, q) = v^{|γ|} q^{|∂γ|/2}`. -/
theorem exAK_pm_aeval_w (γ : Finset (Sym2 V)) (v q : ℂ) :
    MvPolynomial.aeval ![v, q] (exAK_w γ) = v ^ γ.card * q ^ ((cubAA_bdry γ).card / 2) := by
  simp [exAK_w]

/-- The value `P_G(v, q) = Σ_{A ⊆ E} v^{|A|} q^{|∂A|/2}`. -/
theorem exAK_ev_eq_sum (E : Finset (Sym2 V)) (v q : ℂ) :
    exAK_ev E v q = ∑ A ∈ E.powerset, v ^ A.card * q ^ ((cubAA_bdry A).card / 2) := by
  rw [exAK_ev, exAK_pm_gP_eq, map_sum]
  exact sum_congr rfl fun A _ ↦ exAK_pm_aeval_w A v q

/-- The field polynomial of the edgeless graph is `1`. -/
theorem exAK_ev_empty (v q : ℂ) : exAK_ev (∅ : Finset (Sym2 V)) v q = 1 := by
  simp [exAK_ev_eq_sum, cubAA_bdry_empty]

/-- `P_G(0, q) = 1` for every `q`: only the empty edge set has thermal degree `0`. -/
theorem exAK_ev_zero_left (E : Finset (Sym2 V)) (q : ℂ) : exAK_ev E 0 q = 1 := by
  rw [exAK_ev_eq_sum, sum_eq_single_of_mem ∅ (empty_mem_powerset E)]
  · simp [cubAA_bdry_empty]
  · intro A _ hA
    rw [zero_pow (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hA)), zero_mul]

/-- **Vertex recurrence at a complex point** (tex l.4009): for a loop-free graph,
`P_G(v, q) = P_{G-u}(v, q) + Σ_{γ ∋ u} v^{|γ|} q^{|∂γ|/2} P_{G-V(γ)}(v, q)`. -/
theorem exAK_ev_recurrence (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (u : V)
    (v q : ℂ) :
    exAK_ev E v q = exAK_ev (cubAF_del E {u}) v q +
      ∑ γ ∈ exAK_polymersAt E u, v ^ γ.card * q ^ ((cubAA_bdry γ).card / 2) *
        exAK_ev (cubAF_del E (cubAA_verts γ)) v q := by
  have h := congrArg (MvPolynomial.aeval ![v, q]) (exAK_vertex_recurrence E hE u)
  rw [map_add, map_sum] at h
  rw [exAK_ev, h]
  refine congrArg (_ + ·) (sum_congr rfl fun γ _ ↦ ?_)
  rw [map_mul, exAK_pm_aeval_w]
  rfl

end Ising3D
