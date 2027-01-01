import Ising.PaperII.Arithmetic.TraceFormula.Order
import Ising.PaperII.Moments.Tori.Partition

set_option autoImplicit false

/-!
# Stage P2A: Theorem `thm:kummer` for the cubic lattice and for simple graphs

The instances of the general statements of this stage that §3.1 of Paper II names:

* simple graphs `G = (Λ, E_G)`: the trace formula (eq:trace), the differential projector
  (eq:vertex-projector) and the explicit formula (eq:explicitQ), written with products over
  the edge set and `d_v = G.degree v` (`p2A_trace_graph`, `p2A_projector_graph`,
  `p2A_explicit_graph`);
* the torus `Λ_L = (ℤ/L)³` with the library's polynomial `exAH_Q L`
  (`p2A_trace_torus`, `p2A_projector_torus`, `p2A_explicit_torus`);
* finite `V ⊆ ℤ³` with plus boundary conditions and the library's polynomial `exAH_QV V`
  (`p2A_trace_site`, `p2A_projector_site`, `p2A_explicit_site`);
* the paper's field `k₀ = ℚ(ζ₇)(t, y)` and order `q = 7` (`p2A_k0_*`), and its algebraic
  closure (`p2A_k0bar_*`).

The right-hand sides are the images `p2A_ev t y (exAH_Q L)`, `p2A_ev t y (exAH_QV V)` of the
integer polynomials of the library; in the field `k₀` the map `p2A_ev p2A_t0 p2A_y0` is
injective (`p2A_ev0_injective`).
-/

open scoped Polynomial

namespace Ising3D

noncomputable section

/-! ### Simple graphs -/

section SimpleGraphs

variable {k : Type*} [Field k] {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
  (G : SimpleGraph Λ) [DecidableRel G.Adj] {q : ℕ} [NeZero q] {ζ : k}

omit [Fintype Λ] [DecidableEq Λ] [DecidableRel G.Adj] in
/-- An edge of `G` is the unordered pair of its two chosen ends. -/
theorem p2A_graph_out (e : G.edgeSet) :
    s(p2A_graphSrc G e, p2A_graphDst G e) = (e : Sym2 Λ) :=
  Quot.out_eq (e : Sym2 Λ)

omit [Fintype Λ] [DecidableEq Λ] [DecidableRel G.Adj] in
/-- The two chosen ends of an edge of `G` are adjacent. -/
theorem p2A_graph_adj (e : G.edgeSet) : G.Adj (p2A_graphSrc G e) (p2A_graphDst G e) := by
  have h : s(p2A_graphSrc G e, p2A_graphDst G e) ∈ G.edgeSet := by
    rw [p2A_graph_out]
    exact e.2
  exact (SimpleGraph.mem_edgeSet G).mp h

omit [Fintype Λ] [DecidableEq Λ] [DecidableRel G.Adj] in
/-- A vertex lies on an edge of `G` iff it is one of its two chosen ends. -/
theorem p2A_graph_mem (e : G.edgeSet) (v : Λ) :
    v ∈ (e : Sym2 Λ) ↔ p2A_graphSrc G e = v ∨ p2A_graphDst G e = v := by
  have h := Sym2.mem_iff (a := v) (b := p2A_graphSrc G e) (c := p2A_graphDst G e)
  rw [p2A_graph_out] at h
  rw [h]
  constructor <;> (intro h1; exact h1.imp Eq.symm Eq.symm)

/-- A bond of the bond family of `G` lies inside `S` iff both vertices of the edge are in `S`.
-/
theorem p2A_graph_inner_iff (S : Finset Λ) (e : G.edgeSet) :
    e ∈ p2A_inner (p2A_graphSrc G) (p2A_graphDst G) S ↔ (e : Sym2 Λ).toFinset ⊆ S := by
  rw [p2A_inner, Finset.mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩ x hx
    rw [Sym2.mem_toFinset, p2A_graph_mem] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  · intro h
    refine ⟨Finset.mem_univ _, h ?_, h ?_⟩
    · rw [Sym2.mem_toFinset, p2A_graph_mem]
      exact Or.inl rfl
    · rw [Sym2.mem_toFinset, p2A_graph_mem]
      exact Or.inr rfl

/-- The degree of a vertex in the bond family of a simple graph is its degree. -/
theorem p2A_graph_deg (v : Λ) :
    p2A_deg (p2A_graphSrc G) (p2A_graphDst G) v = G.degree v := by
  classical
  rw [p2A_deg, ← SimpleGraph.card_incidenceFinset_eq_degree, ← Finset.card_union_of_disjoint,
    ← Finset.filter_or]
  · refine Finset.card_bij (fun e _ => (e : Sym2 Λ)) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter] at he
      rw [SimpleGraph.mem_incidenceFinset]
      exact ⟨e.2, (p2A_graph_mem G e v).mpr he.2⟩
    · intro e _ e' _ h
      exact Subtype.ext h
    · intro x hx
      rw [SimpleGraph.mem_incidenceFinset] at hx
      refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (p2A_graph_mem G ⟨x, hx.1⟩ v).mp hx.2⟩
  · rw [Finset.disjoint_filter]
    intro e _ h1 h2
    exact (p2A_graph_adj G e).ne (h1.trans h2.symm)

/-- The product (eq:incidence-product) of a simple graph, written over its edge set, is the
product of its bond family. -/
theorem p2A_PhiGraph_eq (a : Λ → k) (w : Sym2 Λ → k) :
    p2A_PhiGraph G a w =
      p2A_Phi (p2A_graphSrc G) (p2A_graphDst G) a (fun e => w (e : Sym2 Λ)) := by
  unfold p2A_PhiGraph p2A_Phi
  congr 1
  · apply Finset.prod_congr rfl
    intro v _
    rw [p2A_graph_deg]
  · symm
    refine Finset.prod_bij (fun e _ => (e : Sym2 Λ)) ?_ ?_ ?_ ?_
    · intro e _
      exact SimpleGraph.mem_edgeFinset.mpr e.2
    · intro e _ e' _ h
      exact Subtype.ext h
    · intro x hx
      exact ⟨⟨x, SimpleGraph.mem_edgeFinset.mp hx⟩, Finset.mem_univ _, rfl⟩
    · intro e _
      have h := p2A_graph_out G e
      have h2 : p2A_edgeFactor k (w (e : Sym2 Λ)) (e : Sym2 Λ) =
          p2A_edgeFactor k (w (e : Sym2 Λ)) s(p2A_graphSrc G e, p2A_graphDst G e) := by
        rw [h]
      rw [h2]
      rfl

/-- The partition function (eq:Qdef) of a simple graph, written over its edge set, is the one
of its bond family. -/
theorem p2A_QGraph_eq {R : Type*} [CommRing R] (a : Λ → R) (w : Sym2 Λ → R) :
    p2A_QGraph G a w =
      p2A_QG (p2A_graphSrc G) (p2A_graphDst G) a (fun e => w (e : Sym2 Λ)) := by
  unfold p2A_QGraph p2A_QG
  apply Finset.sum_congr rfl
  intro S _
  congr 1
  symm
  refine Finset.prod_bij (fun e _ => (e : Sym2 Λ)) ?_ ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter]
    exact ⟨SimpleGraph.mem_edgeFinset.mpr e.2, (p2A_graph_inner_iff G S e).mp he⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨⟨x, SimpleGraph.mem_edgeFinset.mp hx.1⟩, (p2A_graph_inner_iff G S _).mpr hx.2, rfl⟩
  · intro e _
    rfl

/-- (Theorem `thm:kummer`), (eq:trace), for a finite simple graph `G` and every order `q`
exceeding its degrees: `Q_G = q^{-V} Tr_{L_G/E_G^*} Φ_G`. -/
theorem p2A_trace_graph (hζ : IsPrimitiveRoot ζ q) (a : Λ → k) (w : Sym2 Λ → k)
    (hq : ∀ v, G.degree v < q) :
    p2A_Tq k Λ q (p2A_PhiGraph G a w) =
      algebraMap k (p2A_Estar k Λ q) (p2A_QGraph G a w) := by
  rw [p2A_PhiGraph_eq, p2A_QGraph_eq]
  exact p2A_trace_formula hζ _ _ a _ (fun v => by rw [p2A_graph_deg]; exact hq v)

/-- (Theorem `thm:kummer`), (eq:vertex-projector), for a finite simple graph `G`:
`Q_G = [∏_v ∏_{j=1}^{d_v} (1 - δ_v²/j²)] Φ_G` (characteristic zero). -/
theorem p2A_projector_graph [CharZero k] (a : Λ → k) (w : Sym2 Λ → k) :
    p2A_projector k (fun v => G.degree v) (p2A_PhiGraph G a w) =
      algebraMap k (p2A_L k Λ) (p2A_QGraph G a w) := by
  have hd : (fun v => G.degree v) = p2A_deg (p2A_graphSrc G) (p2A_graphDst G) :=
    funext fun v => (p2A_graph_deg G v).symm
  rw [hd, p2A_PhiGraph_eq, p2A_QGraph_eq]
  exact p2A_projector_formula _ _ a _

/-- (eq:explicitQ) for a finite simple graph `G` and every order `q` exceeding its degrees. -/
theorem p2A_explicit_graph (hζ : IsPrimitiveRoot ζ q) (a : Λ → k) (w : Sym2 Λ → k)
    (hq : ∀ v, G.degree v < q) :
    p2A_QGraph G a w = ((q : k)⁻¹) ^ Fintype.card Λ * p2A_explicitGraph G q ζ a w := by
  have h : p2A_explicitGraph G q ζ a w =
      p2A_explicit q ζ (p2A_graphSrc G) (p2A_graphDst G) a (fun e => w (e : Sym2 Λ)) := by
    unfold p2A_explicitGraph p2A_explicit
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    · apply Finset.prod_congr rfl
      intro v _
      rw [p2A_graph_deg]
    · symm
      refine Finset.prod_bij (fun e _ => (e : Sym2 Λ)) ?_ ?_ ?_ ?_
      · intro e _
        exact SimpleGraph.mem_edgeFinset.mpr e.2
      · intro e _ e' _ h
        exact Subtype.ext h
      · intro x hx
        exact ⟨⟨x, SimpleGraph.mem_edgeFinset.mp hx⟩, Finset.mem_univ _, rfl⟩
      · intro e _
        have h := p2A_graph_out G e
        beta_reduce
        rw [← h]
        rfl
  rw [h, p2A_QGraph_eq]
  exact p2A_explicit_formula hζ _ _ a _ (fun v => by rw [p2A_graph_deg]; exact hq v)

/-- (eq:Qdef) for a simple graph of maximal degree at most six, with the vertex factor `t y³`
and the edge factor `y⁻¹`: `Q_G = Σ_S t^{|S|} y^{3|S| - e_G(S)}` is the value at `(t, y)` of an
integer polynomial. -/
theorem p2A_QGraph_cubic (hdeg : ∀ v, G.degree v ≤ 6) (t y : k) (hy : y ≠ 0) :
    p2A_QGraph G (fun _ => t * y ^ 3) (fun _ => y⁻¹) =
      p2A_ev t y (p2A_QZ (p2A_graphSrc G) (p2A_graphDst G)) := by
  rw [p2A_QGraph_eq]
  exact p2A_ev_QZ _ _ (p2A_inner_card_le _ _ (fun v => by rw [p2A_graph_deg]; exact hdeg v))
    t y hy

/-- The number of bonds of the bond family of `G` inside `S` is `e_G(S)`, the number of edges
of `G` with both endpoints in `S`. -/
theorem p2A_graph_inner_card (S : Finset Λ) :
    (p2A_inner (p2A_graphSrc G) (p2A_graphDst G) S).card =
      (G.edgeFinset.filter fun e => e.toFinset ⊆ S).card := by
  refine Finset.card_bij (fun e _ => (e : Sym2 Λ)) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter]
    exact ⟨SimpleGraph.mem_edgeFinset.mpr e.2, (p2A_graph_inner_iff G S e).mp he⟩
  · intro e _ e' _ h
    exact Subtype.ext h
  · intro x hx
    rw [Finset.mem_filter] at hx
    exact ⟨⟨x, SimpleGraph.mem_edgeFinset.mp hx.1⟩, (p2A_graph_inner_iff G S _).mpr hx.2, rfl⟩

end SimpleGraphs

/-! ### The torus `(ℤ/L)³` -/

section Torus

variable (L : ℕ) [NeZero L] {k : Type*} [Field k] {q : ℕ} [NeZero q] {ζ : k}

/-- For each direction `i` there is exactly one bond `(x, i)` with `x = g i`. -/
theorem p2A_torus_card_fiber (g : Fin 3 → InfraSite L) :
    (Finset.univ.filter fun b : InfraSite L × Fin 3 => b.1 = g b.2).card = 3 := by
  have h : (Finset.univ.filter fun b : InfraSite L × Fin 3 => b.1 = g b.2).card =
      (Finset.univ : Finset (Fin 3)).card := by
    refine Finset.card_nbij' (fun b => b.2) (fun i => (g i, i)) ?_ ?_ ?_ ?_
    · intro b _
      exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro i _
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl⟩
    · intro b hb
      rw [Finset.mem_coe, Finset.mem_filter] at hb
      exact Prod.ext hb.2.symm rfl
    · intro i _
      rfl
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- Every vertex of the torus has degree six (with the bond convention of `exAH_torusBonds`,
for every `L ≥ 1`). -/
theorem p2A_torus_deg (v : InfraSite L) : p2A_deg (p2A_torusSrc L) (p2A_torusDst L) v = 6 := by
  rw [p2A_deg]
  have h1 : (Finset.univ.filter fun b : InfraSite L × Fin 3 => p2A_torusSrc L b = v) =
      Finset.univ.filter fun b : InfraSite L × Fin 3 => b.1 = (fun _ => v) b.2 := rfl
  have h2 : (Finset.univ.filter fun b : InfraSite L × Fin 3 => p2A_torusDst L b = v) =
      Finset.univ.filter fun b : InfraSite L × Fin 3 =>
        b.1 = (fun i => v - infraUnit L i) b.2 := by
    apply Finset.filter_congr
    intro b _
    exact (eq_sub_iff_add_eq (a := b.1) (b := v) (c := infraUnit L b.2)).symm
  rw [h1, h2, p2A_torus_card_fiber L (fun _ => v),
    p2A_torus_card_fiber L (fun i => v - infraUnit L i)]

/-- The bonds of the torus inside `S` are the library's `exAH_torusBonds L S`. -/
theorem p2A_torus_inner (S : Finset (InfraSite L)) :
    p2A_inner (p2A_torusSrc L) (p2A_torusDst L) S = exAH_torusBonds L S := by
  ext b
  rw [p2A_inner, exAH_torusBonds, Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨⟨h1, Finset.mem_univ _⟩, h2⟩
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨Finset.mem_univ _, h1, h2⟩

/-- The polynomial (eq:Qdef) of the torus is the library's `exAH_Q L`. -/
theorem p2A_torus_QZ : p2A_QZ (p2A_torusSrc L) (p2A_torusDst L) = exAH_Q L := by
  unfold p2A_QZ exAH_Q
  apply Finset.sum_congr rfl
  intro S _
  rw [p2A_torus_inner]

/-- The product (eq:incidence-product) for the torus `Λ_L`:
`Φ = ∏_x (1 + t y³ z_x^{-6}) ∏_{(x,i)} (1 + z_x + z_{x+e_i} + y⁻¹ z_x z_{x+e_i})`, the second
product over the `3L³` bonds `{x, x + e_i}`. -/
def p2A_PhiTorus (t y : k) : p2A_L k (InfraSite L) :=
  (∏ x : InfraSite L, (1 + algebraMap k (p2A_L k (InfraSite L)) (t * y ^ 3) *
      (p2A_z k x ^ 6)⁻¹)) *
    ∏ b : InfraSite L × Fin 3, (1 + p2A_z k b.1 + p2A_z k (b.1 + infraUnit L b.2) +
      algebraMap k (p2A_L k (InfraSite L)) y⁻¹ * p2A_z k b.1 * p2A_z k (b.1 + infraUnit L b.2))

/-- The product for the torus is the general product of its bond family. -/
theorem p2A_PhiTorus_eq (t y : k) :
    p2A_PhiTorus L t y =
      p2A_Phi (p2A_torusSrc L) (p2A_torusDst L) (fun _ => t * y ^ 3) (fun _ => y⁻¹) := by
  unfold p2A_PhiTorus p2A_Phi
  simp only [p2A_torus_deg]
  rfl

/-- (Theorem `thm:kummer`), (eq:trace), on the torus: `Q_V(t, y) = q^{-V} Tr Φ` with `Q_V` the
library's `exAH_Q L`, for every order `q > 6` (the paper: `q = 7`). -/
theorem p2A_trace_torus (hζ : IsPrimitiveRoot ζ q) (hq : 6 < q) (t y : k) (hy : y ≠ 0) :
    p2A_Tq k (InfraSite L) q (p2A_PhiTorus L t y) =
      algebraMap k (p2A_Estar k (InfraSite L) q) (p2A_ev t y (exAH_Q L)) := by
  rw [p2A_PhiTorus_eq, ← p2A_torus_QZ,
    ← p2A_ev_QZ _ _ (p2A_inner_card_le _ _ (fun v => (p2A_torus_deg L v).le)) t y hy]
  exact p2A_trace_formula hζ _ _ _ _ (fun v => by rw [p2A_torus_deg]; exact hq)

/-- (Theorem `thm:kummer`), (eq:vertex-projector), on the torus:
`Q_V = [∏_x ∏_{j=1}^{6} (1 - δ_x²/j²)] Φ` (characteristic zero). -/
theorem p2A_projector_torus [CharZero k] (t y : k) (hy : y ≠ 0) :
    p2A_projector k (fun _ : InfraSite L => 6) (p2A_PhiTorus L t y) =
      algebraMap k (p2A_L k (InfraSite L)) (p2A_ev t y (exAH_Q L)) := by
  have hd : (fun _ : InfraSite L => 6) = p2A_deg (p2A_torusSrc L) (p2A_torusDst L) :=
    funext fun v => (p2A_torus_deg L v).symm
  rw [hd, p2A_PhiTorus_eq, ← p2A_torus_QZ,
    ← p2A_ev_QZ _ _ (p2A_inner_card_le _ _ (fun v => (p2A_torus_deg L v).le)) t y hy]
  exact p2A_projector_formula _ _ _ _

/-- (eq:explicitQ) on the torus, for every order `q > 6`. -/
theorem p2A_explicit_torus (hζ : IsPrimitiveRoot ζ q) (hq : 6 < q) (t y : k) (hy : y ≠ 0) :
    p2A_ev t y (exAH_Q L) = ((q : k)⁻¹) ^ Fintype.card (InfraSite L) *
      ∑ j : InfraSite L → ZMod q,
        (∏ x : InfraSite L, (1 + t * y ^ 3 * (ζ ^ (6 * (j x).val))⁻¹)) *
          ∏ b : InfraSite L × Fin 3, (1 + ζ ^ (j b.1).val + ζ ^ (j (b.1 + infraUnit L b.2)).val +
            y⁻¹ * ζ ^ ((j b.1).val + (j (b.1 + infraUnit L b.2)).val)) := by
  have h := p2A_explicit_formula hζ (p2A_torusSrc L) (p2A_torusDst L) (fun _ => t * y ^ 3)
    (fun _ => y⁻¹) (fun v => by rw [p2A_torus_deg]; exact hq)
  rw [p2A_ev_QZ _ _ (p2A_inner_card_le _ _ (fun v => (p2A_torus_deg L v).le)) t y hy,
    p2A_torus_QZ] at h
  rw [h]
  unfold p2A_explicit
  simp only [p2A_torus_deg]
  rfl

end Torus

/-! ### Finite subsets of `ℤ³` with plus boundary conditions -/

section Sites

variable (V : Finset Site) {k : Type*} [Field k] {q : ℕ} [NeZero q] {ζ : k}

/-- The number of bonds of the bond family of `V` inside `S` is the number of bonds of `S`.
-/
theorem p2A_site_inner_card (S : Finset {x // x ∈ V}) :
    (p2A_inner (p2A_siteSrc V) (p2A_siteDst V) S).card =
      (bonds (S.map (Function.Embedding.subtype _))).card := by
  refine Finset.card_bij (fun b _ => (b : Site × Fin 3)) ?_ ?_ ?_
  · intro b hb
    rw [p2A_inner, Finset.mem_filter] at hb
    rw [bonds, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Finset.mem_map.mpr ⟨_, hb.2.1, rfl⟩, Finset.mem_univ _⟩,
      Finset.mem_map.mpr ⟨_, hb.2.2, rfl⟩⟩
  · intro b _ b' _ h
    exact Subtype.ext h
  · intro c hc
    rw [bonds, Finset.mem_filter, Finset.mem_product] at hc
    obtain ⟨⟨h1, -⟩, h2⟩ := hc
    obtain ⟨y1, hy1, hy1e⟩ := Finset.mem_map.mp h1
    obtain ⟨y2, hy2, hy2e⟩ := Finset.mem_map.mp h2
    have hy1v : (y1 : Site) = c.1 := hy1e
    have hy2v : (y2 : Site) = c.1 + unitVec c.2 := hy2e
    have hcV : c ∈ bonds V := by
      rw [bonds, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hy1v ▸ y1.2, Finset.mem_univ _⟩, hy2v ▸ y2.2⟩
    refine ⟨⟨c, hcV⟩, ?_, rfl⟩
    rw [p2A_inner, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have h3 : p2A_siteSrc V ⟨c, hcV⟩ = y1 := Subtype.ext hy1v.symm
      rw [h3]
      exact hy1
    · have h3 : p2A_siteDst V ⟨c, hcV⟩ = y2 := Subtype.ext hy2v.symm
      rw [h3]
      exact hy2

/-- The degree of `x ∈ V` in the bond family of `V` is the number of bonds of `V` meeting `x`
(the number of neighbours of `x` in `V`). -/
theorem p2A_site_deg (x : {x // x ∈ V}) :
    p2A_deg (p2A_siteSrc V) (p2A_siteDst V) x = bondDegree (bonds V) x := by
  rw [p2A_deg, bondDegree, ← Finset.card_union_of_disjoint, ← Finset.filter_or]
  · refine Finset.card_bij (fun b _ => (b : Site × Fin 3)) ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨b.2, hb.2.imp (fun h => congrArg Subtype.val h) (fun h => congrArg Subtype.val h)⟩
    · intro b _ b' _ h
      exact Subtype.ext h
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨⟨c, hc.1⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hc.2.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)⟩
  · rw [Finset.disjoint_filter]
    intro b _ h1 h2
    have h3 : (b : Site × Fin 3).1 = (b : Site × Fin 3).1 + unitVec (b : Site × Fin 3).2 :=
      (congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm
    have h4 := congrFun h3 (b : Site × Fin 3).2
    simp [unitVec] at h4

/-- The degrees inside `V` are at most six. -/
theorem p2A_site_deg_le (x : {x // x ∈ V}) :
    p2A_deg (p2A_siteSrc V) (p2A_siteDst V) x ≤ 6 := by
  have h1 : ∀ f : {b // b ∈ bonds V} → {x // x ∈ V},
      (∀ b b', f b = f b' → b.1.2 = b'.1.2 → b = b') →
      (Finset.univ.filter fun b => f b = x).card ≤ 3 := by
    intro f hf
    have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun b => f b = x)
      (t := (Finset.univ : Finset (Fin 3))) (fun b => b.1.2) (fun _ _ => Finset.mem_univ _) (by
        intro b hb b' hb' h
        rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
        exact hf b b' (hb.2.trans hb'.2.symm) h)
    simpa using h
  rw [p2A_deg]
  have h2 := h1 (p2A_siteSrc V) (by
    intro b b' h hi
    apply Subtype.ext
    exact Prod.ext (congrArg Subtype.val h) hi)
  have h3 := h1 (p2A_siteDst V) (by
    intro b b' h hi
    apply Subtype.ext
    have h4 : b.1.1 + unitVec b.1.2 = b'.1.1 + unitVec b'.1.2 := congrArg Subtype.val h
    rw [hi] at h4
    exact Prod.ext (add_right_cancel h4) hi)
  omega

/-- The polynomial (eq:Qdef) of `V ⊆ ℤ³` with plus boundary conditions is the library's
`exAH_QV V`. -/
theorem p2A_site_QZ : p2A_QZ (p2A_siteSrc V) (p2A_siteDst V) = exAH_QV V := by
  classical
  unfold p2A_QZ exAH_QV
  refine Finset.sum_bij (fun S _ => S.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_
  · intro S _
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
    exact y.2
  · intro S _ S' _ h
    exact Finset.map_injective _ h
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact ⟨T.subtype (· ∈ V), Finset.mem_univ _, Finset.subtype_map_of_mem hT⟩
  · intro S _
    rw [Finset.card_map, p2A_site_inner_card]

/-- The product (eq:incidence-product) for a finite `V ⊆ ℤ³` with plus boundary conditions:
the vertex factor is `1 + t y³ z_x^{-d_x}` with `d_x` the number of neighbours of `x` in `V`
(the vertex weight `t y³` is unchanged, tex 183), and the edge factors run over the bonds with
both ends in `V`. -/
def p2A_PhiSite (t y : k) : p2A_L k {x // x ∈ V} :=
  p2A_Phi (p2A_siteSrc V) (p2A_siteDst V) (fun _ => t * y ^ 3) (fun _ => y⁻¹)

/-- The product for `V ⊆ ℤ³` written out. -/
theorem p2A_PhiSite_eq (t y : k) :
    p2A_PhiSite V t y =
      (∏ x : {x // x ∈ V}, (1 + algebraMap k (p2A_L k {x // x ∈ V}) (t * y ^ 3) *
        (p2A_z k x ^ bondDegree (bonds V) x)⁻¹)) *
      ∏ b : {b // b ∈ bonds V}, (1 + p2A_z k (p2A_siteSrc V b) + p2A_z k (p2A_siteDst V b) +
        algebraMap k (p2A_L k {x // x ∈ V}) y⁻¹ * p2A_z k (p2A_siteSrc V b) *
          p2A_z k (p2A_siteDst V b)) := by
  unfold p2A_PhiSite p2A_Phi
  simp only [p2A_site_deg]

/-- (Theorem `thm:kummer`), (eq:trace), for a finite `V ⊆ ℤ³` with plus boundary conditions:
`Q_G(t, y) = q^{-V} Tr Φ` with `Q_G` the library's `exAH_QV V`, for every order `q > 6`. -/
theorem p2A_trace_site (hζ : IsPrimitiveRoot ζ q) (hq : 6 < q) (t y : k) (hy : y ≠ 0) :
    p2A_Tq k {x // x ∈ V} q (p2A_PhiSite V t y) =
      algebraMap k (p2A_Estar k {x // x ∈ V} q) (p2A_ev t y (exAH_QV V)) := by
  rw [← p2A_site_QZ, ← p2A_ev_QZ _ _ (p2A_inner_card_le _ _ (p2A_site_deg_le V)) t y hy]
  exact p2A_trace_formula hζ _ _ _ _ (fun v => lt_of_le_of_lt (p2A_site_deg_le V v) hq)

/-- (Theorem `thm:kummer`), (eq:vertex-projector), for a finite `V ⊆ ℤ³` with plus boundary
conditions (characteristic zero). -/
theorem p2A_projector_site [CharZero k] (t y : k) (hy : y ≠ 0) :
    p2A_projector k (fun x : {x // x ∈ V} => bondDegree (bonds V) x) (p2A_PhiSite V t y) =
      algebraMap k (p2A_L k {x // x ∈ V}) (p2A_ev t y (exAH_QV V)) := by
  have hd : (fun x : {x // x ∈ V} => bondDegree (bonds V) x) =
      p2A_deg (p2A_siteSrc V) (p2A_siteDst V) := funext fun v => (p2A_site_deg V v).symm
  rw [hd, ← p2A_site_QZ, ← p2A_ev_QZ _ _ (p2A_inner_card_le _ _ (p2A_site_deg_le V)) t y hy]
  exact p2A_projector_formula _ _ _ _

/-- (eq:explicitQ) for a finite `V ⊆ ℤ³` with plus boundary conditions, for every order
`q > 6`. -/
theorem p2A_explicit_site (hζ : IsPrimitiveRoot ζ q) (hq : 6 < q) (t y : k) (hy : y ≠ 0) :
    p2A_ev t y (exAH_QV V) = ((q : k)⁻¹) ^ V.card *
      ∑ j : {x // x ∈ V} → ZMod q,
        (∏ x : {x // x ∈ V}, (1 + t * y ^ 3 * (ζ ^ (bondDegree (bonds V) x * (j x).val))⁻¹)) *
          ∏ b : {b // b ∈ bonds V}, (1 + ζ ^ (j (p2A_siteSrc V b)).val +
            ζ ^ (j (p2A_siteDst V b)).val +
            y⁻¹ * ζ ^ ((j (p2A_siteSrc V b)).val + (j (p2A_siteDst V b)).val)) := by
  have h := p2A_explicit_formula hζ (p2A_siteSrc V) (p2A_siteDst V) (fun _ => t * y ^ 3)
    (fun _ => y⁻¹) (fun v => lt_of_le_of_lt (p2A_site_deg_le V v) hq)
  rw [p2A_ev_QZ _ _ (p2A_inner_card_le _ _ (p2A_site_deg_le V)) t y hy, p2A_site_QZ,
    Fintype.card_coe] at h
  rw [h]
  unfold p2A_explicit
  simp only [p2A_site_deg]

end Sites

/-! ### The field `k₀ = ℚ(ζ₇)(t, y)` of the paper, `q = 7` -/

section PaperField

/-- `ζ = ζ₇` is a primitive seventh root of unity of `k₀`. -/
theorem p2A_zeta7_primitive : IsPrimitiveRoot p2A_zeta7 7 :=
  (p2A_zetaQ_spec 7).map_of_injective (algebraMap (CyclotomicField 7 ℚ) p2A_k0).injective

/-- `y ≠ 0` in `k₀`. -/
theorem p2A_y0_ne_zero : p2A_y0 ≠ 0 := by
  rw [p2A_y0, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero

/-- The evaluation of integer polynomials at `(t, y)` in `k₀` is the base change to
`ℚ(ζ₇)[y][t]` followed by the embedding in the fraction field. -/
theorem p2A_ev0_eq : p2A_ev p2A_t0 p2A_y0 =
    (algebraMap ((CyclotomicField 7 ℚ)[X][X]) p2A_k0).comp (Polynomial.mapRingHom
      (Polynomial.mapRingHom (Int.castRingHom (CyclotomicField 7 ℚ)))) := by
  apply Polynomial.ringHom_ext
  · intro p
    simp only [p2A_ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, RingHom.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.map_C]
    induction p using Polynomial.induction_on' with
    | add p r hp hr => simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, hp, hr]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, Polynomial.map_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, p2A_y0]
      congr 1
      simp
  · simp [p2A_ev, p2A_t0]

/-- In `k₀ = ℚ(ζ₇)(t, y)` the indeterminates `t, y` are independent: an integer polynomial in
`(t, y)` is determined by its value in `k₀`. -/
theorem p2A_ev0_injective : Function.Injective (p2A_ev p2A_t0 p2A_y0) := by
  rw [p2A_ev0_eq]
  have h1 : Function.Injective (Int.castRingHom (CyclotomicField 7 ℚ)) :=
    RingHom.injective_int _
  have h2 := Polynomial.map_injective _ h1
  have h3 := Polynomial.map_injective
    (Polynomial.mapRingHom (Int.castRingHom (CyclotomicField 7 ℚ)))
    (by rw [Polynomial.coe_mapRingHom]; exact h2)
  intro P Q h
  apply h3
  exact IsFractionRing.injective _ _ h

variable (Λ : Type*) [Fintype Λ] [DecidableEq Λ]

/-- §3.1 for the paper's field: `L_G/E_G^*` with `k₀ = ℚ(ζ₇)(t, y)`, `u_v = z_v^7`, is a
Picard–Vessiot extension for (eq:vertex-system). -/
theorem p2A_k0_picardVessiot :
    p2PV_IsPicardVessiot (p2A_Estar p2A_k0 Λ 7) (fun v : Λ => p2A_delta p2A_k0 v)
      (fun v : Λ => p2A_P Λ (p2A_Estar p2A_k0 Λ 7) v) :=
  p2A_picardVessiot p2A_k0 7

omit [Fintype Λ] [DecidableEq Λ] in
/-- §3.1 for the paper's field: the constants of `L_G` are exactly `k₀`. -/
theorem p2A_k0_constants :
    p2PV_constants (fun v : Λ => p2A_delta p2A_k0 v) =
      (algebraMap p2A_k0 (p2A_L p2A_k0 Λ)).fieldRange :=
  p2A_constants p2A_k0

/-- (Theorem `thm:kummer`) for the paper's field: `Gal(L_G/E_G^*) ≅ (C_7)^V`, as the
differential Galois group of the Picard–Vessiot extension; the isomorphism is `j ↦ σ_j`. -/
def p2A_k0_dGalEquiv :
    Multiplicative (Λ → ZMod 7) ≃*
      p2PV_dGal (p2A_Estar p2A_k0 Λ 7) (fun v : Λ => p2A_delta p2A_k0 v) :=
  p2A_dGalEquiv p2A_zeta7_primitive

omit [DecidableEq Λ] in
/-- (Theorem `thm:kummer`) for the paper's field: `[L_G : E_G^*] = 7^V`. -/
theorem p2A_k0_finrank :
    Module.finrank (p2A_Estar p2A_k0 Λ 7) (p2A_L p2A_k0 Λ) = 7 ^ Fintype.card Λ :=
  p2A_finrank p2A_zeta7_primitive

omit [DecidableEq Λ] in
/-- (Theorem `thm:kummer`) for the paper's field: `L_G/E_G^*` is Galois. -/
theorem p2A_k0_isGalois : IsGalois (p2A_Estar p2A_k0 Λ 7) (p2A_L p2A_k0 Λ) :=
  p2A_isGalois p2A_zeta7_primitive

omit [DecidableEq Λ] in
/-- (eq:projection) for the paper's field: `7^{-V} Tr(z^r) = z^r` if `7 ∣ r_v` for every `v`,
and `0` otherwise. -/
theorem p2A_k0_trace_zmon (r : Λ → ℤ) :
    ((p2A_Tq p2A_k0 Λ 7 (p2A_zmon p2A_k0 r) : p2A_Estar p2A_k0 Λ 7) : p2A_L p2A_k0 Λ) =
      if ∀ v, (7 : ℤ) ∣ r v then p2A_zmon p2A_k0 r else 0 := by
  have h := p2A_trace_zmon (Λ := Λ) p2A_zeta7_primitive r
  exact_mod_cast h

variable (L : ℕ) [NeZero L]

/-- (Theorem `thm:kummer`), (eq:trace), as stated: on the torus `Λ_L`, over `k₀ = ℚ(ζ₇)(t, y)`,
`Q_V(t, y) = 7^{-V} Tr_{L_G/E_G^*} Φ_G(t, y, z)`. -/
theorem p2A_k0_trace_torus :
    p2A_Tq p2A_k0 (InfraSite L) 7 (p2A_PhiTorus L p2A_t0 p2A_y0) =
      algebraMap p2A_k0 (p2A_Estar p2A_k0 (InfraSite L) 7)
        (p2A_ev p2A_t0 p2A_y0 (exAH_Q L)) :=
  p2A_trace_torus L p2A_zeta7_primitive (by norm_num) p2A_t0 p2A_y0 p2A_y0_ne_zero

/-- (Theorem `thm:kummer`), (eq:vertex-projector), as stated: on the torus `Λ_L`, over `k₀`,
`Q_V(t, y) = [∏_v ∏_{j=1}^{6} (1 - δ_v²/j²)] Φ_G(t, y, z)`. -/
theorem p2A_k0_projector_torus :
    p2A_projector p2A_k0 (fun _ : InfraSite L => 6) (p2A_PhiTorus L p2A_t0 p2A_y0) =
      algebraMap p2A_k0 (p2A_L p2A_k0 (InfraSite L)) (p2A_ev p2A_t0 p2A_y0 (exAH_Q L)) :=
  p2A_projector_torus L p2A_t0 p2A_y0 p2A_y0_ne_zero

/-- (eq:explicitQ) as stated: on the torus `Λ_L`, with `ζ = ζ₇`,
`Q_V(t, y) = 7^{-V} Σ_{j ∈ {0,…,6}^Λ} ∏_v (1 + t y³ ζ^{-6 j_v})
  ∏_{{v,w}} (1 + ζ^{j_v} + ζ^{j_w} + y⁻¹ ζ^{j_v + j_w})`. -/
theorem p2A_k0_explicit_torus :
    p2A_ev p2A_t0 p2A_y0 (exAH_Q L) = ((7 : p2A_k0)⁻¹) ^ Fintype.card (InfraSite L) *
      ∑ j : InfraSite L → ZMod 7,
        (∏ x : InfraSite L, (1 + p2A_t0 * p2A_y0 ^ 3 * (p2A_zeta7 ^ (6 * (j x).val))⁻¹)) *
          ∏ b : InfraSite L × Fin 3, (1 + p2A_zeta7 ^ (j b.1).val +
            p2A_zeta7 ^ (j (b.1 + infraUnit L b.2)).val +
            p2A_y0⁻¹ * p2A_zeta7 ^ ((j b.1).val + (j (b.1 + infraUnit L b.2)).val)) := by
  have h := p2A_explicit_torus L p2A_zeta7_primitive (by norm_num) p2A_t0 p2A_y0
    p2A_y0_ne_zero
  rw [Nat.cast_ofNat] at h
  exact h

variable (V : Finset Site)

/-- (Theorem `thm:kummer`), (eq:trace), for a finite `V ⊆ ℤ³` with plus boundary conditions, over
`k₀ = ℚ(ζ₇)(t, y)` with `q = 7`. -/
theorem p2A_k0_trace_site :
    p2A_Tq p2A_k0 {x // x ∈ V} 7 (p2A_PhiSite V p2A_t0 p2A_y0) =
      algebraMap p2A_k0 (p2A_Estar p2A_k0 {x // x ∈ V} 7)
        (p2A_ev p2A_t0 p2A_y0 (exAH_QV V)) :=
  p2A_trace_site V p2A_zeta7_primitive (by norm_num) p2A_t0 p2A_y0 p2A_y0_ne_zero

/-- (Theorem `thm:kummer`), (eq:vertex-projector), for a finite `V ⊆ ℤ³` with plus boundary
conditions, over `k₀`. -/
theorem p2A_k0_projector_site :
    p2A_projector p2A_k0 (fun x : {x // x ∈ V} => bondDegree (bonds V) x)
        (p2A_PhiSite V p2A_t0 p2A_y0) =
      algebraMap p2A_k0 (p2A_L p2A_k0 {x // x ∈ V}) (p2A_ev p2A_t0 p2A_y0 (exAH_QV V)) :=
  p2A_projector_site V p2A_t0 p2A_y0 p2A_y0_ne_zero

/-- (tex 337) `Q_G ∈ ℤ[t, y]` and `Q_G(0, y) = 1` on the torus: the polynomial `exAH_Q L` has
value one at `t = 0`. -/
theorem p2A_Q_torus_eval_zero : (exAH_Q L).eval 0 = 1 := by
  rw [← p2A_torus_QZ]
  exact p2A_QZ_eval_zero _ _

/-- (tex 337) `Q_G(0, y) = 1` for a finite `V ⊆ ℤ³` with plus boundary conditions. -/
theorem p2A_Q_site_eval_zero : (exAH_QV V).eval 0 = 1 := by
  rw [← p2A_site_QZ]
  exact p2A_QZ_eval_zero _ _

/-! ### The algebraic closure of `k₀` (tex 272) -/

/-- `ζ₇` is a primitive seventh root of unity in an algebraic closure of `k₀`. -/
theorem p2A_zeta7_closure_primitive :
    IsPrimitiveRoot (algebraMap p2A_k0 (AlgebraicClosure p2A_k0) p2A_zeta7) 7 :=
  p2A_zeta7_primitive.map_of_injective
    (algebraMap p2A_k0 (AlgebraicClosure p2A_k0)).injective

/-- (tex 272) "The same description holds after extending `k₀` to its algebraic closure": with
`k = \bar k₀`, the differential Galois group of `k(z_v)/k(z_v^7)` is `≅ (C_7)^V`, by
`j ↦ σ_j`. -/
def p2A_k0bar_dGalEquiv :
    Multiplicative (Λ → ZMod 7) ≃*
      p2PV_dGal (p2A_Estar (AlgebraicClosure p2A_k0) Λ 7)
        (fun v : Λ => p2A_delta (AlgebraicClosure p2A_k0) v) :=
  p2A_dGalEquiv p2A_zeta7_closure_primitive

/-- (tex 272) Over the algebraic closure of `k₀` the extension is again a Picard–Vessiot
extension for (eq:vertex-system). -/
theorem p2A_k0bar_picardVessiot :
    p2PV_IsPicardVessiot (p2A_Estar (AlgebraicClosure p2A_k0) Λ 7)
      (fun v : Λ => p2A_delta (AlgebraicClosure p2A_k0) v)
      (fun v : Λ => p2A_P Λ (p2A_Estar (AlgebraicClosure p2A_k0) Λ 7) v) :=
  p2A_picardVessiot (AlgebraicClosure p2A_k0) 7

end PaperField

end

end Ising3D
