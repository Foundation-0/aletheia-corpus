import Ising.PaperII.Arithmetic.Supports.Main
import Ising.PaperII.Pressure.TreeExpansion.Penrose
import Ising.PaperII.Supplements.Appendices.AdditionalClauses
import Ising.PaperII.Supplements.Appendices.Extract

set_option autoImplicit false

/-!
# Paper II, appendices A-C: second reading (graphs, trees, cumulants)

Statements and proofs by the second independent reader of 2026-12-17, who read every sentence of the
appendices again. Each docstring names the passage.
-/

open Filter Topology Polynomial

namespace Ising3D

/-- (Appendix A, l.90-91, A.11) "If `A = A_1 ⊔ A_2` with no edge joining its two nonempty parts,
then `Q_A = Q_{A_1} Q_{A_2}`", for the polynomials `Q_D(𝐭, y)` with independent vertex
fugacities, on any graph with at most `3|S|` edges inside every `S`. -/
theorem p2X_disjoint_product {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hG : ∀ S : Finset W, p2B_edgesIn G S ≤ 3 * S.card) (A₁ A₂ : Finset W) (hd : Disjoint A₁ A₂)
    (hsep : ∀ a ∈ A₁, ∀ b ∈ A₂, ¬G.Adj a b) :
    p2B_QD G (A₁ ∪ A₂) = p2B_QD G A₁ * p2B_QD G A₂ := by
  rw [p2J_QD_eq, p2J_QD_eq, p2J_QD_eq, sum_powerset_union_eq_sum_product A₁ A₂ hd,
    Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
  rw [Finset.mem_powerset] at hS₁ hS₂
  have hS : Disjoint S₁ S₂ := (hd.mono_left hS₁).mono_right hS₂
  have hw : p2J_wt G (S₁ ∪ S₂) = p2J_wt G S₁ * p2J_wt G S₂ :=
    p2J_gwt_mul 3 G hG S₁ S₂ hS fun a ha b hb ↦ hsep a (hS₁ ha) b (hS₂ hb)
  rw [p2J_mvWt, p2J_mvWt, p2J_mvWt]
  dsimp only
  rw [hw, map_mul, Finset.prod_union hS]
  ring

/-- (Appendix B, l.84-91, B.10, B.11; strengthens p2X_U_expansion) "Only sets with at least `j`
edges contribute to `[s^j] U_V`, and at `p = 0` all the `D_e` vanish. Consequently `U_V(p, v) =
1 + Σ_{j ≥ 1} U_{V,j}(v) s^j`": with `P_J(p) = R_J(p (1 - p))`, `deg R_J ≤ |J|`, the coefficient
is `U_{V,j}(v) = Σ_{|J| ≥ j} (v - 1)^{|J|} [s^j] R_J`. -/
theorem p2X_edges_contribute (L : ℕ) [NeZero L] :
    ∃ R : Finset (InfraSite L × Fin 3) → ℤ[X],
      (∀ J, (R J).natDegree ≤ J.card ∧
        p2K_PJ (fun b : InfraSite L × Fin 3 ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2) J =
          (R J).comp (X * (1 - X)) ∧ (R J).coeff 0 = if J = ∅ then 1 else 0) ∧
      ∀ {F : Type*} [Field F] (t v : F), 1 + t ≠ 0 →
        (p2E_QF L (v ^ 2)).eval t / (1 + t) ^ (L ^ 3) = 1 + ∑ j ∈ Finset.Icc 1 (3 * L ^ 3),
          (∑ J ∈ Finset.univ.filter (fun J : Finset (InfraSite L × Fin 3) ↦ j ≤ J.card),
            (v - 1) ^ J.card * ((R J).coeff j : F)) * (t / (1 + t) ^ 2) ^ j := by
  classical
  have h1 := fun J ↦ (p2K_PJ_s (fun b : InfraSite L × Fin 3 ↦ b.1)
    (fun b ↦ b.1 + infraUnit L b.2) J).2.2.2
  choose R hR1 hR2 using h1
  have h0 : ∀ J, (R J).coeff 0 = if J = ∅ then 1 else 0 := by
    intro J
    have h2 := ((p2X_U_expansion.{0} L).2.1 J).2
    rw [hR2, eval_comp] at h2
    rw [coeff_zero_eq_eval_zero]
    simpa using h2
  refine ⟨R, fun J ↦ ⟨hR1 J, hR2 J, h0 J⟩, fun {F} _ t v ht ↦ ?_⟩
  obtain ⟨h3, h4⟩ := p2K_edgeexpand L t v ht
  rw [h3, h4]
  have hs := (p2K_bernoulli_weight t ht).1
  set s := t / (1 + t) ^ 2 with hsdef
  have hcard : ∀ J : Finset (InfraSite L × Fin 3), J.card ≤ 3 * L ^ 3 := by
    intro J
    refine (Finset.card_le_univ J).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]
  have h5 : ∀ J, aeval (t / (1 + t)) (p2K_PJ (fun b : InfraSite L × Fin 3 ↦ b.1)
      (fun b ↦ b.1 + infraUnit L b.2) J) =
      ∑ j ∈ Finset.range (3 * L ^ 3 + 1), ((R J).coeff j : F) * s ^ j := by
    intro J
    rw [hR2, aeval_comp, map_mul, map_sub, map_one, aeval_X, hs,
      aeval_eq_sum_range' (Nat.lt_succ_of_le ((hR1 J).trans (hcard J)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_eq_mul]
  simp only [h5, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _)]
  have h6 : Finset.Ico 1 (3 * L ^ 3 + 1) = Finset.Icc 1 (3 * L ^ 3) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [h6]
  congr 1
  · rw [Finset.sum_eq_single ∅]
    · simp [h0]
    · intro J _ hJ
      rw [h0, ite_eq_right hJ]
      simp
    · simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs with h
    · ring
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hR1 J) (not_le.1 h))]
      simp

section graphs

open SimpleGraph

/-- The edges of a graph that lie in one connected component are the edges of the graph induced
on it. -/
theorem p2X_aux_edges_component {ι : Type*} [Fintype ι] [DecidableEq ι] (A : SimpleGraph ι)
    (C : A.ConnectedComponent) [Fintype C.supp] {M : Type*} [CommMonoid M] (F : Sym2 ι → M)
    (p : Sym2 ι → A.ConnectedComponent)
    (hp : ∀ a b, A.Adj a b → p s(a, b) = A.connectedComponentMk a) [DecidablePred fun e ↦ p e = C] :
    ∏ e ∈ (blockEq_expf_edges A).filter (fun e ↦ p e = C), F e =
      ∏ e ∈ blockEq_expf_edges (A.induce C.supp), F (e.map Subtype.val) := by
  symm
  refine Finset.prod_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [blockEq_expf_mk_mem_edges] at he
      have h1 : A.Adj (a : ι) b := he
      rw [Sym2.map_mk, Finset.mem_filter, blockEq_expf_mk_mem_edges]
      exact ⟨h1, (hp _ _ h1).trans a.2⟩
  · intro e _ e' _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_filter, blockEq_expf_mk_mem_edges] at he
      have ha : a ∈ C.supp := (hp _ _ he.1).symm.trans he.2
      have hb : b ∈ C.supp := by
        have h2 := hp _ _ he.1.symm
        rw [Sym2.eq_swap] at h2
        exact h2.symm.trans he.2
      refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
      rw [blockEq_expf_mk_mem_edges]
      exact he.1
  · intro e _
    rfl

/-- (Appendix B, l.182-184, B.21) "The sum over lattice vertices factors over the connected
components, since the labels in distinct components can be assigned to lattice vertices
independently": for one graph `A` on a finite set of labels and an arbitrary pair weight `g`. -/
theorem p2X_components_factor {V R ι : Type*} [Fintype V] [CommRing R] [Fintype ι] [DecidableEq ι]
    (g : Sym2 V → R) (A : SimpleGraph ι) [Fintype A.ConnectedComponent]
    [∀ C : A.ConnectedComponent, Fintype C.supp] :
    ∑ x : ι → V, ∏ e ∈ blockEq_expf_edges A, g (e.map x) =
      ∏ C : A.ConnectedComponent, ∑ x : C.supp → V,
        ∏ e ∈ blockEq_expf_edges (A.induce C.supp), g (e.map x) := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  let φ : (ι → V) ≃ (∀ C : A.ConnectedComponent, C.supp → V) :=
    { toFun := fun x C v ↦ x v
      invFun := fun y i ↦ y (A.connectedComponentMk i) ⟨i, rfl⟩
      left_inv := fun x ↦ rfl
      right_inv := fun y ↦ by
        funext C v
        obtain ⟨v, hv⟩ := v
        have hv' : A.connectedComponentMk v = C := hv
        subst hv'
        rfl }
  refine Fintype.sum_equiv φ _ _ fun x ↦ ?_
  let p : Sym2 ι → A.ConnectedComponent := fun e ↦ A.connectedComponentMk e.out.1
  have hp : ∀ a b, A.Adj a b → p s(a, b) = A.connectedComponentMk a := by
    intro a b hab
    have h1 : (s(a, b) : Sym2 ι).out.1 ∈ s(a, b) := Sym2.out_fst_mem _
    rcases Sym2.mem_iff.1 h1 with h | h
    · exact congrArg _ h
    · exact (congrArg _ h).trans (ConnectedComponent.sound hab.symm.reachable)
  rw [← Finset.prod_fiberwise (blockEq_expf_edges A) p]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  rw [p2X_aux_edges_component A C (fun e ↦ g (e.map x)) p hp]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Sym2.map_map]
  rfl

/-- A spanning tree of least weight of a connected graph is the graph selected by Kruskal's
rule: the exchange of an edge of the tree for a lighter edge outside it. -/
theorem p2X_aux_mst_of_minimal {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Sym2 ι → ℝ)
    (hw : ∀ e e' : Sym2 ι, ¬ e.IsDiag → ¬ e'.IsDiag → w e = w e' → e = e') (A T : SimpleGraph ι)
    (hT : T.IsTree) (hTA : T ≤ A)
    (hmin : ∀ T' : SimpleGraph ι, T'.IsTree → T' ≤ A →
      ∑ e ∈ blockEq_expf_edges T, w e ≤ ∑ e ∈ blockEq_expf_edges T', w e) :
    p2K_mst w A = T := by
  classical
  refine ((p2K_mst_eq_iff w T hT A).mpr ⟨?_, ?_⟩).2
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [blockEq_expf_mk_mem_edges] at he ⊢
      exact hTA he
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
  rw [blockEq_expf_mk_mem_edges] at he
  rw [Finset.mem_union, blockEq_expf_mk_mem_edges]
  by_cases hab : T.Adj a b
  · exact Or.inl hab
  refine Or.inr ((p2K_mem_heavy w T hT a b).mpr ⟨he.ne, hab, ?_⟩)
  refine (p2K_tree_path_iff w T hT _ a b).mp fun p hp e' he' ↦ ?_
  by_contra hlt
  rw [not_lt] at hlt
  have he'T : e' ∈ T.edgeSet := p.edges_subset_edgeSet he'
  have hne : e' ≠ s(a, b) := by
    rintro rfl
    exact hab he'T
  have hlt' : w s(a, b) < w e' := by
    refine lt_of_le_of_ne hlt fun h ↦ hne ?_
    exact (hw _ _ (by simpa using he.ne) (T.not_isDiag_of_mem_edgeSet he'T) h).symm
  -- the graph with the edge `ab` added
  set H : SimpleGraph ι := fromEdgeSet (T.edgeSet ∪ {s(a, b)}) with hH
  have hTH : T ≤ H := by
    intro x y hxy
    rw [hH, fromEdgeSet_adj]
    exact ⟨Or.inl hxy, hxy.ne⟩
  have habH : H.Adj a b := by
    rw [hH, fromEdgeSet_adj]
    exact ⟨Or.inr rfl, he.ne⟩
  -- the exchanged tree
  set T' : SimpleGraph ι := fromEdgeSet ((T.edgeSet ∪ {s(a, b)}) \ {e'}) with hT'
  have hcyc : (Walk.cons habH.symm (p.mapLe hTH)).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp.mapLe hTH, ?_⟩
    rw [Walk.edges_mapLe_eq_edges]
    intro h
    exact hab (T.mem_edgeSet.1 (by rw [Sym2.eq_swap]; exact p.edges_subset_edgeSet h))
  have hnb : ¬ H.IsBridge e' := by
    rw [isBridge_iff_forall_cycle_notMem (edgeSet_mono hTH he'T)]
    push Not
    refine ⟨_, _, hcyc, ?_⟩
    rw [Walk.edges_cons, Walk.edges_mapLe_eq_edges]
    exact List.mem_cons_of_mem _ he'
  have hreach : ∀ x y, T.Adj x y → T'.Reachable x y := by
    intro x y hxy
    by_cases h : s(x, y) = e'
    · subst h
      rw [isBridge_iff, not_not] at hnb
      refine hnb.mono ?_
      intro u v huv
      simp only [deleteEdges_adj, Set.mem_singleton_iff] at huv
      rw [hT', fromEdgeSet_adj]
      have h2 := huv.1
      rw [hH, fromEdgeSet_adj] at h2
      exact ⟨⟨h2.1, huv.2⟩, h2.2⟩
    · refine Adj.reachable ?_
      rw [hT', fromEdgeSet_adj]
      exact ⟨⟨Or.inl hxy, h⟩, hxy.ne⟩
  have hconn : T'.Connected := by
    have := hT.connected.nonempty
    exact ⟨fun u v ↦ p2K_reachable_of_adj hreach (hT.connected.preconnected u v)⟩
  have hedges : blockEq_expf_edges T' = (insert s(a, b) (blockEq_expf_edges T)).erase e' := by
    ext f
    induction f using Sym2.ind with
    | _ x y =>
      rw [blockEq_expf_mk_mem_edges, hT', fromEdgeSet_adj, Finset.mem_erase, Finset.mem_insert,
        blockEq_expf_mk_mem_edges]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h2, ?_⟩
        rcases h1 with h1 | h1
        · exact Or.inr h1
        · exact Or.inl h1
      · rintro ⟨h2, h1⟩
        rcases h1 with h1 | h1
        · refine ⟨⟨Or.inr h1, h2⟩, ?_⟩
          rintro rfl
          have h5 : (s(x, x) : Sym2 ι).IsDiag := rfl
          rw [h1] at h5
          exact he.ne h5
        · exact ⟨⟨Or.inl h1, h2⟩, h1.ne⟩
  have hmemab : s(a, b) ∉ blockEq_expf_edges T := by rwa [blockEq_expf_mk_mem_edges]
  have hmem' : e' ∈ blockEq_expf_edges T := by
    induction e' using Sym2.ind with
    | _ x y => rw [blockEq_expf_mk_mem_edges]; exact he'T
  have hcardE : ∀ G : SimpleGraph ι, Nat.card G.edgeSet = (blockEq_expf_edges G).card := by
    intro G
    have h : G.edgeSet = ((blockEq_expf_edges G : Finset (Sym2 ι)) : Set (Sym2 ι)) := by
      ext f
      induction f using Sym2.ind with
      | _ x y => rw [Finset.mem_coe, blockEq_expf_mk_mem_edges, SimpleGraph.mem_edgeSet]
    rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have htree : T'.IsTree := by
    rw [isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have h1 := (isTree_iff_connected_and_card.mp hT).2
    rw [hcardE] at h1 ⊢
    rw [hedges, Finset.card_erase_of_mem (Finset.mem_insert_of_mem hmem'),
      Finset.card_insert_of_notMem hmemab]
    simpa using h1
  have hT'A : T' ≤ A := by
    intro x y hxy
    rw [hT', fromEdgeSet_adj] at hxy
    rcases hxy.1.1 with h | h
    · exact hTA h
    · have h5 : s(x, y) ∈ A.edgeSet := by rw [h]; exact he
      exact h5
  have h1 := hmin T' htree hT'A
  have h2 := Finset.add_sum_erase (insert s(a, b) (blockEq_expf_edges T)) w
    (Finset.mem_insert_of_mem hmem')
  rw [Finset.sum_insert hmemab, ← hedges] at h2
  linarith

/-- (Appendix B, l.219-221, B.23) "A connected graph `A` has minimum spanning tree `T` exactly when
`E(T) ⊆ E(A) ⊆ E(T) ∪ R(T)`", with the minimum spanning tree defined by its weight: the
library's `p2K_mst w A` (Kruskal's rule) is the unique spanning tree of least total weight, and
a tree `T` has least weight among the spanning trees of `A`, strictly, if and only if the two
inclusions hold. -/
theorem p2X_least_weight_tree {ι : Type*} [Fintype ι] [DecidableEq ι] (w : Sym2 ι → ℝ)
    (hw : ∀ e e' : Sym2 ι, ¬ e.IsDiag → ¬ e'.IsDiag → w e = w e' → e = e') (A : SimpleGraph ι) :
    (A.Connected → (p2K_mst w A).IsTree ∧ p2K_mst w A ≤ A ∧
      ∀ T : SimpleGraph ι, T.IsTree → T ≤ A → T ≠ p2K_mst w A →
        ∑ e ∈ blockEq_expf_edges (p2K_mst w A), w e < ∑ e ∈ blockEq_expf_edges T, w e) ∧
    ∀ T : SimpleGraph ι, T.IsTree →
      ((T ≤ A ∧ ∀ T' : SimpleGraph ι, T'.IsTree → T' ≤ A → T' ≠ T →
          ∑ e ∈ blockEq_expf_edges T, w e < ∑ e ∈ blockEq_expf_edges T', w e) ↔
        blockEq_expf_edges T ⊆ blockEq_expf_edges A ∧
          blockEq_expf_edges A ⊆ blockEq_expf_edges T ∪ p2K_heavy w T) := by
  classical
  have key : A.Connected → (p2K_mst w A).IsTree ∧ p2K_mst w A ≤ A ∧
      ∀ T : SimpleGraph ι, T.IsTree → T ≤ A → T ≠ p2K_mst w A →
        ∑ e ∈ blockEq_expf_edges (p2K_mst w A), w e < ∑ e ∈ blockEq_expf_edges T, w e := by
    intro hA
    have h0 := p2K_mst_isTree w hw A hA
    refine ⟨h0, p2K_mst_le w A, fun T hT hTA hne ↦ ?_⟩
    obtain ⟨T₀, hT₀, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun T : SimpleGraph ι ↦ T.IsTree ∧ T ≤ A)
      (fun T ↦ ∑ e ∈ blockEq_expf_edges T, w e)
      ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, h0, p2K_mst_le w A⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₀ hmin
    have h1 : p2K_mst w A = T₀ :=
      p2X_aux_mst_of_minimal w hw A T₀ hT₀.1 hT₀.2 fun T' h h' ↦ hmin T' ⟨h, h'⟩
    rw [h1]
    refine lt_of_le_of_ne (hmin T ⟨hT, hTA⟩) fun h ↦ hne ?_
    refine (p2X_aux_mst_of_minimal w hw A T hT hTA fun T' h2 h' ↦ ?_).symm
    rw [← h]
    exact hmin T' ⟨h2, h'⟩
  refine ⟨key, fun T hT ↦ ?_⟩
  rw [← p2K_mst_eq_iff w T hT A]
  constructor
  · rintro ⟨hTA, hlt⟩
    refine ⟨hT.connected.mono hTA, p2X_aux_mst_of_minimal w hw A T hT hTA fun T' h h' ↦ ?_⟩
    by_cases hne : T' = T
    · rw [hne]
    · exact (hlt T' h h' hne).le
  · rintro ⟨hA, rfl⟩
    exact ⟨p2K_mst_le w A, (key hA).2.2⟩

end graphs

/-- (Appendix C, l.33-34, C.07) "Dividing the `j`th cumulant of the total spin by `V` and taking the
thermodynamic limit gives `χ_j`": the cumulant is the `j`th derivative at `s = 0` of `log ⟨exp(s
Σ_x σ_x)⟩`, the average being the one at zero field on the periodic cube; `j ≥ 1`. -/
theorem p2X_cumulant_limit (j : ℕ) (hj : 1 ≤ j) (K : ℝ) (hK : 0 ≤ K) (hξ : 227 * exAE_d K < 1) :
    (∀ (L : ℕ) [NeZero L],
      iteratedDeriv j (fun s : ℝ ↦ Real.log ((∑ S : Finset (InfraSite L),
        Real.exp (s * ∑ x, spin S x) * p2E_weight L K 0 S) / ∑ S, p2E_weight L K 0 S)) 0 /
          (L : ℝ) ^ 3 = iteratedDeriv j (fun h : ℝ ↦ p2E_psi L K h) 0) ∧
    Tendsto (fun L : ℕ ↦ iteratedDeriv j (fun s : ℝ ↦ Real.log
        ((∑ S : Finset (InfraSite (L + 1)), Real.exp (s * ∑ x, spin S x) *
          p2E_weight (L + 1) K 0 S) / ∑ S, p2E_weight (L + 1) K 0 S)) 0 /
            ((L + 1 : ℕ) : ℝ) ^ 3) atTop (𝓝 (p2M_chi j K)) := by
  have h1 : ∀ (L : ℕ) [NeZero L],
      iteratedDeriv j (fun s : ℝ ↦ Real.log ((∑ S : Finset (InfraSite L),
        Real.exp (s * ∑ x, spin S x) * p2E_weight L K 0 S) / ∑ S, p2E_weight L K 0 S)) 0 /
          (L : ℝ) ^ 3 = iteratedDeriv j (fun h : ℝ ↦ p2E_psi L K h) 0 := by
    intro L _
    have hL : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
    have hZ : ∀ h : ℝ, 0 < exAH_Z L K h := fun h ↦
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have h2 : (fun s : ℝ ↦ Real.log ((∑ S : Finset (InfraSite L),
        Real.exp (s * ∑ x, spin S x) * p2E_weight L K 0 S) / ∑ S, p2E_weight L K 0 S)) =
        fun s ↦ (L : ℝ) ^ 3 * p2E_psi L K s - Real.log (exAH_Z L K 0) := by
      funext s
      rw [← p2T_generating_function, Real.log_div (hZ s).ne' (hZ 0).ne', p2E_psi,
        mul_div_cancel₀ _ hL]
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have h3 : deriv (fun s ↦ (L : ℝ) ^ 3 * p2E_psi L K s - Real.log (exAH_Z L K 0)) =
        fun s ↦ (L : ℝ) ^ 3 * deriv (fun h ↦ p2E_psi L K h) s := by
      funext s
      rw [deriv_sub_const, deriv_const_mul_field]
    rw [h2, iteratedDeriv_succ', h3, iteratedDeriv_const_mul_field, ← iteratedDeriv_succ',
      mul_div_cancel_left₀ _ hL]
  refine ⟨h1, (p2T_chi_limit j K hK hξ).congr fun L ↦ ?_⟩
  exact (h1 (L + 1)).symm

end Ising3D
