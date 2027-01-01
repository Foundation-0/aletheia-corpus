import Ising.PaperII.Cubic.FiniteGraphs.Log

/-!
# Support of the two-point source correlation (stage AA)

`manuscript/cubic_ising_ams.tex`, Lemma 19.3 (`sec:lem:correlation-support`, tex 3878-3902):
for a finite loopless graph `G` with independent edge variables and vertices `u ≠ v`, a monomial
with nonzero coefficient in `C_G({u, v})` has connected edge support containing `u` and `v`, and
its total degree is at least the graph distance from `u` to `v`
(`cubAA_correlation_support`).

The proof follows the paper: setting the variables outside the support `F` of the monomial to
zero replaces `G` by `F` (`cubAA_trunc_C`); if `u` and `v` are in different components of `F`,
the source polynomial vanishes by the handshake lemma; otherwise a component avoiding both
sources factors out of `N_F` and `P_F`, so `C_F = C_{F₁}` does not involve its variables.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

variable {V : Type*} [DecidableEq V]

/-- `N_F(S) = 0` when some source is not incident with `F`. -/
theorem cubAA_N_eq_zero_of_not_mem_verts {F : Finset (Sym2 V)} {S : Finset V} {u : V}
    (hu : u ∈ S) (hu' : u ∉ cubAA_verts F) : cubAA_N F S = 0 := by
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  obtain ⟨hAF, hAS⟩ := Finset.mem_filter.1 hA
  exfalso
  rw [← hAS] at hu
  exact hu' (cubAA_verts_mono (Finset.mem_powerset.1 hAF) (cubAA_bdry_subset_verts A hu))

/-- `C_F(S) = 0` when `N_F(S) = 0`. -/
theorem cubAA_C_eq_zero_of_N_eq_zero {F : Finset (Sym2 V)} {S : Finset V}
    (h : cubAA_N F S = 0) : cubAA_C F S = 0 := by
  rw [cubAA_C, h]
  simp

/-- The coefficient of a monomial `x^m` in `C_E(S)` equals its coefficient in `C_F(S)` for the
support graph `F = supp m ⊆ E`. -/
theorem cubAA_coeff_C_eq_coeff_C_support {E : Finset (Sym2 V)} {S : Finset V}
    {m : Sym2 V →₀ ℕ} (hm : m.support ⊆ E) :
    MvPowerSeries.coeff m (cubAA_C E S) = MvPowerSeries.coeff m (cubAA_C m.support S) := by
  have h := congrArg (MvPowerSeries.coeff m) (cubAA_trunc_C m.support E S)
  rw [cubAA_coeff_trunc] at h
  simp only [subset_refl, ↓reduceIte] at h
  rw [h]
  congr 3
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hm h', h'⟩⟩

/-- A path in the graph with edge set `F` has at most `|F|` edges. -/
theorem cubAA_length_le_card_of_isPath {F : Finset (Sym2 V)} {u v : V}
    {p : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Walk u v} (hp : p.IsPath) :
    p.length ≤ F.card := by
  rw [← SimpleGraph.Walk.length_edges, ← List.toFinset_card_of_nodup hp.isTrail.edges_nodup]
  refine Finset.card_le_card fun e he ↦ ?_
  have h := p.edges_subset_edgeSet (List.mem_toFinset.1 he)
  rw [SimpleGraph.edgeSet_fromEdgeSet] at h
  exact_mod_cast h.1

omit [DecidableEq V] in
/-- The number of edges in the support of a multiplicity is at most its total degree. -/
theorem cubAA_card_support_le_degree (m : Sym2 V →₀ ℕ) : m.support.card ≤ m.degree := by
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun e he ↦ Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 he)

/-- Lemma 19.3 (`sec:lem:correlation-support`, tex 3878-3902): let `G` be a finite graph
without loops whose edge variables are independent and let `u, v` be vertices. A monomial
`x^m` with nonzero coefficient in `C_G({u, v})` has its edge support `supp m ⊆ E` connected and
containing `u` and `v`; consequently its total degree `|m|` is at least the graph distance from
`u` to `v` in `G`. The paper assumes `u ≠ v`; for `u = v` the source set `{u}` is odd and
`C_G({u}) = 0`, so the hypothesis is not needed. -/
theorem cubAA_correlation_support (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) {u v : V}
    {m : Sym2 V →₀ ℕ} (hm : MvPowerSeries.coeff m (cubAA_C E {u, v}) ≠ 0) :
    m.support ⊆ E ∧ cubAA_IsConn m.support ∧ u ∈ cubAA_verts m.support ∧
      v ∈ cubAA_verts m.support ∧
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edist u v ≤ m.degree := by
  classical
  have hmE : m.support ⊆ E := cubAA_support_subset_of_coeff_C_ne_zero hm
  set F := m.support with hFdef
  have hmF : MvPowerSeries.coeff m (cubAA_C F {u, v}) ≠ 0 := by
    rwa [← cubAA_coeff_C_eq_coeff_C_support hmE]
  have hFl : ∀ e ∈ F, ¬ e.IsDiag := fun e he ↦ hE e (hmE he)
  have hN : cubAA_N F {u, v} ≠ 0 := fun h ↦ hmF (by rw [cubAA_C_eq_zero_of_N_eq_zero h]; simp)
  have huF : u ∈ cubAA_verts F := by
    by_contra h
    exact hN (cubAA_N_eq_zero_of_not_mem_verts (by simp) h)
  have hvF : v ∈ cubAA_verts F := by
    by_contra h
    exact hN (cubAA_N_eq_zero_of_not_mem_verts (by simp) h)
  set G := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  set F₁ := F.filter fun e ↦ ∃ w ∈ e, G.Reachable u w
  set F₂ := F.filter fun e ↦ ¬ ∃ w ∈ e, G.Reachable u w
  have hdisj : Disjoint (cubAA_verts F₁) (cubAA_verts F₂) := cubAA_disjoint_verts_split F u
  have hunion : F₁ ∪ F₂ = F := Finset.filter_union_filter_not_eq _ _
  -- every vertex reachable from `u` and incident with `F` lies in `V(F₁)`
  have hreach₁ : ∀ x ∈ cubAA_verts F, G.Reachable u x → x ∈ cubAA_verts F₁ := by
    intro x hx hux
    obtain ⟨e, he, hxe⟩ := cubAA_mem_verts.1 hx
    exact cubAA_mem_verts.2 ⟨e, Finset.mem_filter.2 ⟨he, x, hxe, hux⟩, hxe⟩
  have hu₁ : u ∈ cubAA_verts F₁ := hreach₁ u huF (SimpleGraph.Reachable.refl u)
  have hu₂ : u ∉ cubAA_verts F₂ := Finset.disjoint_left.1 hdisj hu₁
  -- the factorisation of `N_F({u, v})`
  have hfac := cubAA_N_union hdisj {u, v}
  rw [hunion] at hfac
  -- `v` is reachable from `u`
  have huv : G.Reachable u v := by
    by_contra hnr
    have hv₁ : v ∉ cubAA_verts F₁ := by
      intro hv₁
      obtain ⟨e, he, hve⟩ := cubAA_mem_verts.1 hv₁
      obtain ⟨heF, w, hw, hreach⟩ := Finset.mem_filter.1 he
      exact hnr (hreach.trans (cubAA_reachable_of_mem_edge heF hw hve))
    have hv₂ : v ∈ cubAA_verts F₂ := by
      rw [← hunion, cubAA_verts_union] at hvF
      exact (Finset.mem_union.1 hvF).resolve_left hv₁
    have hS : ({u, v} : Finset V).filter (fun x ↦ x ∉ cubAA_verts F₂) = {u} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact absurd hv₂ hx
      · rintro rfl
        exact ⟨Or.inl rfl, hu₂⟩
    rw [hS, cubAA_N_eq_zero_of_odd F₁ (fun e he ↦ hFl e (Finset.mem_filter.1 he).1) {u}
      (by simp), zero_mul] at hfac
    exact hN hfac
  have hv₁ : v ∈ cubAA_verts F₁ := hreach₁ v hvF huv
  have hv₂ : v ∉ cubAA_verts F₂ := Finset.disjoint_left.1 hdisj hv₁
  -- the second part `F₂` is empty
  have hF₂ : F₂ = ∅ := by
    by_contra hne
    obtain ⟨e₂, he₂⟩ := Finset.ne_empty_iff_nonempty.1 hne
    have hS₁ : ({u, v} : Finset V).filter (fun x ↦ x ∉ cubAA_verts F₂) = {u, v} :=
      Finset.filter_true_of_mem fun x hx ↦ by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hu₂
        · rw [Finset.mem_singleton.1 hx]
          exact hv₂
    have hS₂ : ({u, v} : Finset V).filter (fun x ↦ x ∈ cubAA_verts F₂) = ∅ :=
      Finset.filter_false_of_mem fun x hx ↦ by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hu₂
        · rw [Finset.mem_singleton.1 hx]
          exact hv₂
    rw [hS₁, hS₂, cubAA_N_empty] at hfac
    have hP : cubAA_P F = cubAA_P F₁ * cubAA_P F₂ := by
      rw [← hunion, cubAA_P_union hdisj]
    have hC : cubAA_C F {u, v} = cubAA_C F₁ {u, v} := by
      symm
      refine cubAA_eq_C_of_mul_P ?_
      rw [hP, hfac, MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← mul_assoc, cubAA_C_mul_P]
    rw [hC] at hmF
    have hsub := cubAA_support_subset_of_coeff_C_ne_zero hmF
    have he₂F : e₂ ∈ F := (Finset.mem_filter.1 he₂).1
    exact (Finset.mem_filter.1 he₂).2 (Finset.mem_filter.1 (hsub he₂F)).2
  -- every vertex of `F` is reachable from `u`
  have hall : ∀ x ∈ cubAA_verts F, G.Reachable u x := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := cubAA_mem_verts.1 hx
    have he₁ : e ∈ F₁ := by
      rw [← hunion, hF₂, Finset.union_empty] at he
      exact he
    obtain ⟨heF, w, hw, hreach⟩ := Finset.mem_filter.1 he₁
    exact hreach.trans (cubAA_reachable_of_mem_edge heF hw hxe)
  refine ⟨hmE, fun x hx y hy ↦ (hall x hx).symm.trans (hall y hy), huF, hvF, ?_⟩
  obtain ⟨p, hp⟩ := huv.exists_isPath
  have hle : G ≤ SimpleGraph.fromEdgeSet (E : Set (Sym2 V)) :=
    SimpleGraph.fromEdgeSet_mono (by exact_mod_cast hmE)
  calc (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).edist u v ≤ (p.mapLe hle).length :=
        SimpleGraph.edist_le _
    _ = p.length := by rw [SimpleGraph.Walk.length_mapLe]
    _ ≤ m.degree := by
        exact_mod_cast (cubAA_length_le_card_of_isPath hp).trans (cubAA_card_support_le_degree m)

end

end Ising3D
