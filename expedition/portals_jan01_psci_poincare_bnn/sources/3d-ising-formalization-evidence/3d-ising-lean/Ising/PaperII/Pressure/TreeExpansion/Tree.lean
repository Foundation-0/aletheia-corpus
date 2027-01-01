import Ising.PaperII.Pressure.TreeExpansion.Penrose
import Ising.PaperII.Pressure.TreeExpansion.Cayley
import Ising.PaperII.Pressure.TreeExpansion.Height

/-!
# Paper II, stage P2K: the tree-graph bound and the second proof of `lem:ratioheight`

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.2
(`appendices/B-integer-reconstruction.tex`, l.199-256): Lemma `lem:tree`, (eq:treebound) (audit
B.22), the steps of its proof (audit B.24), and the second proof of (eq:ratioheight) (audit B.27).

* `p2K_tree_sum_le`: for a tree `T` on the labels and a nonnegative pair function `F` with
  `Σ_j F(i, j) ≤ D` for every `i`, `Σ_x ∏_{ab ∈ E(T)} F(x_a, x_b) ≤ |V| D^{m-1}` (successive
  removal of the leaves);
* `p2K_connSum_norm_le`: **the tree-graph bound for a general pair function** `g` with
  `|1 + g| ≤ 1` and `Σ_j |g(i, j)| ≤ D`: the connected sum is at most `|V| m^{m-2} D^{m-1}`. It
  covers directional couplings and every dimension;
* `p2K_treebound`: (eq:treebound) on a finite simple graph of maximum degree `Δ`,
  `|H_m^occ(q)| ≤ (m^{m-2}/(m-1)!) (1 + Δ|q - 1|)^{m-1}` for `|q| ≤ 1`; `p2K_treebound_torus`: the
  paper's statement on the periodic cube, `Δ = 6`;
* `p2K_tree_steps` (B.24), `p2K_tree_constants`, `p2K_ratioheight_tree` (B.27).
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

/-! ### Sums over the positions of a tree product -/

section trees

/-- The edges of a tree with a leaf `l` attached to `p`: the edge `{l, p}` and the edges of the tree
with `l` removed. -/
theorem p2K_edges_leaf {ι : Type} [Fintype ι] [DecidableEq ι] (T : SimpleGraph ι) (l p : ι)
    (hlp : T.Adj l p) (huniq : ∀ a, T.Adj l a → a = p) {R : Type*} [CommMonoid R]
    (F : Sym2 ι → R) :
    ∏ e ∈ blockEq_expf_edges T, F e =
      F s(l, p) * ∏ e ∈ blockEq_expf_edges (T.comap (Subtype.val : {j // j ≠ l} → ι)),
        F (e.map Subtype.val) := by
  have h : blockEq_expf_edges T = insert s(l, p)
      ((blockEq_expf_edges (T.comap (Subtype.val : {j // j ≠ l} → ι))).image
        (Sym2.map Subtype.val)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [blockEq_expf_mk_mem_edges, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hab
        by_cases ha : a = l
        · subst ha
          exact Or.inl (by rw [huniq b hab])
        · by_cases hb : b = l
          · subst hb
            exact Or.inl (by rw [huniq a hab.symm, Sym2.eq_swap])
          · refine Or.inr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
            exact blockEq_expf_mk_mem_edges.mpr hab
      · rintro (h | ⟨e, he, heq⟩)
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hlp
          · exact hlp.symm
        · induction e using Sym2.ind with
          | _ c d =>
            have hcd := blockEq_expf_mk_mem_edges.mp he
            rw [Sym2.map_mk] at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hcd
            · exact SimpleGraph.Adj.symm hcd
  rw [h, Finset.prod_insert, Finset.prod_image]
  · exact fun a _ b _ hab ↦ Sym2.map.injective Subtype.val_injective hab
  · rw [Finset.mem_image]
    rintro ⟨e, -, heq⟩
    have h1 : l ∈ Sym2.map (Subtype.val : {j // j ≠ l} → ι) e := by
      rw [heq]
      exact Sym2.mem_mk_left l p
    obtain ⟨x, -, hx⟩ := Sym2.mem_map.mp h1
    exact x.2 hx

/-- **"Successive removal of the leaves"** (App. B l.232-239, audit B.24). Let `F ≥ 0` be a function
of the unordered pairs of elements of a finite set `V` with `Σ_j F(i, j) ≤ D` for every `i`. For
every tree `T` on a label set with `n + 1` elements,
`Σ_{(i_a)} ∏_{{a,b} ∈ E(T)} F(i_a, i_b) ≤ |V| D^n`, where `|V|` counts the possible positions of the
root. -/
theorem p2K_tree_sum_le {V : Type*} [Fintype V] (F : Sym2 V → ℝ) (hF : ∀ e, 0 ≤ F e) (D : ℝ)
    (hD0 : 0 ≤ D) (hD : ∀ i, ∑ j, F s(i, j) ≤ D) :
    ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (T : SimpleGraph ι), T.IsTree →
      Fintype.card ι = n + 1 →
      ∑ x : ι → V, ∏ e ∈ blockEq_expf_edges T, F (e.map x) ≤ (Fintype.card V : ℝ) * D ^ n := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ T hT hcard
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    have hE : blockEq_expf_edges T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | _ a b => exact (blockEq_expf_mk_mem_edges.mp he).ne (Subsingleton.elim a b)
    rw [hE]
    simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      pow_zero]
    rw [Fintype.card_fun, hcard, zero_add, pow_one]
  | succ n ih =>
    intro ι _ _ T hT hcard
    classical
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hlp, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
    have hpl : p ≠ l := hlp.ne'
    set T' : SimpleGraph {j // j ≠ l} := T.comap (Subtype.val : {j // j ≠ l} → ι) with hT'
    have hT't : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl,
        hT.isAcyclic.comap ⟨Subtype.val, fun h ↦ h⟩ Subtype.val_injective⟩
    have hcard' : Fintype.card {j // j ≠ l} = n + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      omega
    have h1 : ∀ x : ι → V, ∏ e ∈ blockEq_expf_edges T, F (e.map x) =
        F s(x p, x l) * ∏ e ∈ blockEq_expf_edges T', F (e.map fun j ↦ x j.1) := by
      intro x
      rw [p2K_edges_leaf T l p hlp huniq fun e ↦ F (e.map x), Sym2.map_mk, Sym2.eq_swap]
      congr 1
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      rw [Sym2.map_map]
      rfl
    calc ∑ x : ι → V, ∏ e ∈ blockEq_expf_edges T, F (e.map x)
        = ∑ q : V × ({j // j ≠ l} → V), F s(q.2 ⟨p, hpl⟩, q.1) *
            ∏ e ∈ blockEq_expf_edges T', F (e.map q.2) := by
          refine Fintype.sum_equiv (Equiv.funSplitAt l V) _ _ fun x ↦ ?_
          rw [h1 x]
          rfl
      _ = ∑ x' : {j // j ≠ l} → V, (∑ v, F s(x' ⟨p, hpl⟩, v)) *
            ∏ e ∈ blockEq_expf_edges T', F (e.map x') := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          exact Finset.sum_congr rfl fun x' _ ↦ by rw [Finset.sum_mul]
      _ ≤ ∑ x' : {j // j ≠ l} → V, D * ∏ e ∈ blockEq_expf_edges T', F (e.map x') :=
          Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_right (hD _)
            (Finset.prod_nonneg fun e _ ↦ hF _)
      _ = D * ∑ x' : {j // j ≠ l} → V, ∏ e ∈ blockEq_expf_edges T', F (e.map x') := by
          rw [Finset.mul_sum]
      _ ≤ D * ((Fintype.card V : ℝ) * D ^ n) :=
          mul_le_mul_of_nonneg_left (ih _ T' hT't hcard') hD0
      _ = (Fintype.card V : ℝ) * D ^ (n + 1) := by rw [pow_succ]; ring

end trees

/-! ### The tree-graph bound -/

/-- There are distinct real weights on the pairs of labels. -/
theorem p2K_exists_weights (m : ℕ) : ∃ w : Sym2 (Fin m) → ℝ, Function.Injective w :=
  ⟨fun e ↦ ((Fintype.equivFin (Sym2 (Fin m)) e : Fin _) : ℕ), fun e e' h ↦ by
    simp only at h
    have h1 : ((Fintype.equivFin (Sym2 (Fin m)) e : Fin _) : ℕ) =
        (Fintype.equivFin (Sym2 (Fin m)) e' : Fin _) := by exact_mod_cast h
    exact (Fintype.equivFin _).injective (Fin.ext h1)⟩

open Classical in
/-- **The tree-graph bound for a general pair function** (App. B l.206-245, audit B.22). Let `g` be
a complex function of the unordered pairs of elements of a finite set `V` (including the diagonal
pairs) with `|1 + g(i, j)| ≤ 1` for all `i`, `j`, and `Σ_j |g(i, j)| ≤ D` for all `i`. Then for `m
≥ 1` `|Σ_{i_1,…,i_m} Σ_{A ∈ 𝒢_m^c} ∏_{{a,b} ∈ E(A)} g(i_a, i_b)| ≤ |V| m^{m-2} D^{m-1}`: the Penrose
identity, the leaf sums and Cayley's count. -/
theorem p2K_connSum_norm_le {V : Type*} [Fintype V] (g : Sym2 V → ℂ) (hg : ∀ e, ‖1 + g e‖ ≤ 1)
    (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ i, ∑ j, ‖g s(i, j)‖ ≤ D) (m : ℕ) (hm : 1 ≤ m) :
    ‖p2K_connSum g Finset.univ m‖ ≤
      (Fintype.card V : ℝ) * (m : ℝ) ^ (m - 2) * D ^ (m - 1) := by
  obtain ⟨w, hw⟩ := p2K_exists_weights m
  have h1 : ∀ x : Fin m → V, ∑ A ∈ blockRed_connGraphs m, ∏ e ∈ p2K_edges A, g (e.map x) =
      ∑ T : SimpleGraph (Fin m) with T.IsTree, (∏ e ∈ blockEq_expf_edges T, g (e.map x)) *
        ∏ e ∈ p2K_heavy w T, (1 + g (e.map x)) := fun x ↦
    p2K_treesum w (fun e e' _ _ h ↦ hw h) fun e ↦ g (e.map x)
  rw [p2K_connSum, Fintype.piFinset_univ, Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ T ∈ Finset.univ.filter (fun T : SimpleGraph (Fin m) ↦ T.IsTree),
      ‖∑ x : Fin m → V, (∏ e ∈ blockEq_expf_edges T, g (e.map x)) *
        ∏ e ∈ p2K_heavy w T, (1 + g (e.map x))‖ ≤ (Fintype.card V : ℝ) * D ^ (m - 1) := by
    intro T hT
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun x _ ↦ ?_)
      (p2K_tree_sum_le (fun e ↦ ‖g e‖) (fun e ↦ norm_nonneg _) D hD0 hD (m - 1) (Fin m) T
        (Finset.mem_filter.mp hT).2 (by rw [Fintype.card_fin]; omega)))
    rw [norm_mul, norm_prod, norm_prod]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun e _ ↦ norm_nonneg _)
      (Finset.prod_le_one₀ (fun e _ ↦ norm_nonneg _) fun e _ ↦ hg _)
  refine (Finset.sum_le_sum h2).trans_eq ?_
  rw [Finset.sum_const, p2K_cayley m hm, nsmul_eq_mul]
  push_cast
  ring

/-! ### The lattice gas -/

section gas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The factors and the leaf sum** (App. B l.230-236, audit B.24). For the Mayer function `F_q`
of a finite simple graph: the factors `1 + F_q` belong to `{0, q, 1}` and have modulus at most one
if `|q| ≤ 1`; for every vertex `i`, `Σ_j |F_q(i, j)| = 1 + d_i |q - 1|`, with `d_i` the degree of
`i`, "the unit term comes from `j = i`". -/
theorem p2K_tree_steps (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (q : ℂ) :
    (∀ e : Sym2 V, 1 + p2K_Fq E q e ∈ ({0, q, 1} : Set ℂ)) ∧
      (‖q‖ ≤ 1 → ∀ e : Sym2 V, ‖1 + p2K_Fq E q e‖ ≤ 1) ∧
      ∀ i : V, ∑ j, ‖p2K_Fq E q s(i, j)‖ =
        1 + ((E.filter fun e ↦ i ∈ e).card : ℝ) * ‖q - 1‖ := by
  refine ⟨fun e ↦ ?_, fun hq e ↦ ?_, fun i ↦ ?_⟩
  · rw [p2K_one_add_Fq]
    split_ifs <;> simp
  · rw [p2K_one_add_Fq]
    split_ifs
    · simp
    · exact hq
    · simp
  · have h1 : ∀ j, ‖p2K_Fq E q s(i, j)‖ =
        (if j = i then 1 else 0) + (if s(i, j) ∈ E then ‖q - 1‖ else 0) := by
      intro j
      by_cases hij : j = i
      · subst hij
        have h2 : s(j, j) ∉ E := fun h ↦ hE _ h (Sym2.mk_isDiag_iff.mpr rfl)
        simp [p2K_Fq, h2]
      · have h3 : ¬ i = j := fun h ↦ hij h.symm
        by_cases h4 : s(i, j) ∈ E <;> simp [p2K_Fq, hij, h3, h4]
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib, Finset.sum_ite_eq' , ←
      Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 3
    refine Finset.card_bij (fun j _ ↦ s(i, j)) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, Sym2.mem_mk_left i j⟩
    · intro a _ b _ h
      exact Sym2.congr_right.mp h
    · intro e he
      obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
      obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp he2
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1⟩, rfl⟩

/-- `H_1^occ = 1` (App. B l.244): for `m = 1` the graph has no edges. The vertex set is nonempty. -/
theorem p2K_Hocc_one [Nonempty V] (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    p2K_Hocc E 1 = 1 := by
  have h1 : (p2K_Qocc E).coeff 1 = (Fintype.card V : ℤ[X]) := by
    rw [p2K_Qocc, finsetSum_coeff]
    have h2 : ∀ S : Finset V, (monomial S.card ((X : ℤ[X]) ^ exAF_edgesIn E S)).coeff 1 =
        if S.card = 1 then 1 else 0 := by
      intro S
      split_ifs with h
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
        have h3 : exAF_edgesIn E {v} = 0 := by
          rw [exAF_edgesIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h4
          induction e using Sym2.ind with
          | _ a b =>
            have ha := Finset.mem_singleton.mp (h4 a (Sym2.mem_mk_left a b))
            have hb := Finset.mem_singleton.mp (h4 b (Sym2.mem_mk_right a b))
            exact hE _ he (Sym2.mk_isDiag_iff.mpr (ha.trans hb.symm))
        rw [h3, Finset.card_singleton, coeff_monomial_same, pow_zero]
      · exact coeff_monomial_of_ne _ fun h3 ↦ h h3.symm
    rw [Finset.sum_congr rfl fun S _ ↦ h2 S, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    congr 1
    have h5 : Finset.univ.filter (fun S : Finset V ↦ S.card = 1) =
        Finset.powersetCard 1 Finset.univ := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [h5, Finset.card_powersetCard, Nat.choose_one_right, Finset.card_univ]
  have hV : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [p2K_Hocc, p2B_H_rec _ (p2K_Qocc_coeff_zero E), h1]
  simp only [Nat.cast_one, one_mul, Finset.Ico_self, Finset.sum_empty, sub_zero,
    Polynomial.map_natCast]
  rw [← C_eq_natCast, smul_C, smul_eq_mul, inv_mul_cancel₀ hV, C_1]

/-- **Lemma `lem:tree`, tree-graph bound (eq:treebound), on a finite simple graph of maximum degree
at most `Δ`** (App. B l.206-245, audit B.22): for `|q| ≤ 1` and `m ≥ 1`,
`|H_m^occ(q)| ≤ (m^{m-2}/(m-1)!) (1 + Δ |q - 1|)^{m-1}`. -/
theorem p2K_treebound (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (Δ : ℕ)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) (q : ℂ) (hq : ‖q‖ ≤ 1) (m : ℕ)
    (hm : 1 ≤ m) :
    ‖aeval q (p2K_Hocc E m)‖ ≤
      (m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ) * (1 + Δ * ‖q - 1‖) ^ (m - 1) := by
  have hsteps := p2K_tree_steps E hE q
  have hD : ∀ i, ∑ j, ‖p2K_Fq E q s(i, j)‖ ≤ 1 + Δ * ‖q - 1‖ := by
    intro i
    rw [hsteps.2.2 i]
    have h1 : ((E.filter fun e ↦ i ∈ e).card : ℝ) ≤ Δ := by exact_mod_cast hdeg i
    gcongr
  have h := p2K_connSum_norm_le (p2K_Fq E q) (hsteps.2.1 hq) (1 + Δ * ‖q - 1‖) (by positivity) hD
    m hm
  have hfac : (0 : ℝ) < ((m - 1).factorial : ℝ) := by exact_mod_cast (m - 1).factorial_pos
  rw [p2K_Hocc_aeval, ← p2K_Qpair_Fq E hE, p2K_H_connected _ (p2K_Fq_diag E q) m hm, norm_mul,
    norm_inv, Complex.norm_natCast, Algebra.smul_def, norm_mul]
  have h2 : ‖algebraMap ℚ ℂ ((m - 1).factorial : ℚ)⁻¹‖ = ((m - 1).factorial : ℝ)⁻¹ := by
    rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
  rw [h2]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · rw [h0, Nat.cast_zero, inv_zero, zero_mul]
    positivity
  · have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hpos
    calc (Fintype.card V : ℝ)⁻¹ * (((m - 1).factorial : ℝ)⁻¹ *
          ‖p2K_connSum (p2K_Fq E q) Finset.univ m‖)
        ≤ (Fintype.card V : ℝ)⁻¹ * (((m - 1).factorial : ℝ)⁻¹ *
          ((Fintype.card V : ℝ) * (m : ℝ) ^ (m - 2) * (1 + Δ * ‖q - 1‖) ^ (m - 1))) := by gcongr
      _ = _ := by field_simp

end gas

/-! ### The periodic cube -/

/-- For `L ≥ 3` every vertex of the torus meets exactly six bonds. -/
theorem p2K_torus_deg_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) (v : InfraSite L) :
    ((infraEdges L).filter fun e ↦ v ∈ e).card = 6 :=
  bulkModTwo_degree L hL v

/-- **The steps of the proof of `lem:tree` on the periodic cube** (App. B l.230-241, audit B.24):
for `L ≥ 3`, the leaf sum is `Σ_j |F_q(i, j)| = 1 + 6|q - 1|`, and for every tree `T` on `m ≥ 1`
labels `Σ_{i_1,…,i_m} ∏_{{a,b} ∈ E(T)} |F_q(i_a, i_b)| ≤ V (1 + 6|q - 1|)^{m-1}`, `V = L³`. -/
theorem p2K_tree_steps_torus (L : ℕ) [NeZero L] (hL : 3 ≤ L) (q : ℂ) :
    (∀ i : InfraSite L, ∑ j, ‖p2K_Fq (infraEdges L) q s(i, j)‖ = 1 + 6 * ‖q - 1‖) ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ T : SimpleGraph (Fin m), T.IsTree →
        ∑ x : Fin m → InfraSite L, ∏ e ∈ p2K_edges T, ‖p2K_Fq (infraEdges L) q (e.map x)‖ ≤
          (L : ℝ) ^ 3 * (1 + 6 * ‖q - 1‖) ^ (m - 1) := by
  have h1 : ∀ i : InfraSite L, ∑ j, ‖p2K_Fq (infraEdges L) q s(i, j)‖ = 1 + 6 * ‖q - 1‖ := by
    intro i
    rw [(p2K_tree_steps _ (p2K_torus_loopless L hL) q).2.2 i, p2K_torus_deg_eq L hL]
    norm_num
  refine ⟨h1, fun m hm T hT ↦ ?_⟩
  have h2 := p2K_tree_sum_le (fun e ↦ ‖p2K_Fq (infraEdges L) q e‖) (fun e ↦ norm_nonneg _)
    (1 + 6 * ‖q - 1‖) (by positivity) (fun i ↦ (h1 i).le) (m - 1) (Fin m) T hT
    (by rw [Fintype.card_fin]; omega)
  have hcard : (Fintype.card (InfraSite L) : ℝ) = (L : ℝ) ^ 3 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
  rwa [hcard] at h2

/-- **Lemma `lem:tree`** (App. B l.206-214, audit B.22). Let
`H_m^occ(q) = V⁻¹ m [z^m] log Q_V^occ(z, q)` on the periodic cube of side `L ≥ 3`, `V = L³`
(`p2K_Hocc_eq_log`). For `|q| ≤ 1` and `m ≥ 1`,
`|H_m^occ(q)| ≤ (m^{m-2}/(m-1)!) (1 + 6|q - 1|)^{m-1}`; and `H_1^occ = 1`. -/
theorem p2K_treebound_torus (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (∀ q : ℂ, ‖q‖ ≤ 1 → ∀ m : ℕ, 1 ≤ m → ‖aeval q (p2K_Hocc (infraEdges L) m)‖ ≤
      (m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ) * (1 + 6 * ‖q - 1‖) ^ (m - 1)) ∧
      p2K_Hocc (infraEdges L) 1 = 1 := by
  refine ⟨fun q hq m hm ↦ ?_, p2K_Hocc_one _ (p2K_torus_loopless L hL)⟩
  have h := p2K_treebound (infraEdges L) (p2K_torus_loopless L hL) 6 (p2K_torus_deg L) q hq m hm
  exact_mod_cast h

/-! ### The second proof of (eq:ratioheight) -/

/-- **The numerical facts of App. B l.248-251 (audit B.27).** The successive ratio of the factors
`m^{m-2}/(m-1)!` is `(1 + 1/m)^{m-1} < e < 11/4`, hence `m^{m-2}/(m-1)! ≤ (11/4)^{m-1}`. (`m ≥ 1`;
for `m = 1` the exponent `m - 2` is read as `0`.) -/
theorem p2K_tree_constants (m : ℕ) (hm : 1 ≤ m) :
    ((m + 1 : ℕ) : ℝ) ^ (m + 1 - 2) / ((m + 1 - 1).factorial : ℝ) =
        (m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ) * (1 + 1 / (m : ℝ)) ^ (m - 1) ∧
      (1 + 1 / (m : ℝ)) ^ (m - 1) < Real.exp 1 ∧ Real.exp 1 < 11 / 4 ∧
      (m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ) ≤ (11 / 4) ^ (m - 1) := by
  have he : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hratio : ∀ m : ℕ, 1 ≤ m → ((m + 1 : ℕ) : ℝ) ^ (m + 1 - 2) / ((m + 1 - 1).factorial : ℝ) =
      (m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ) * (1 + 1 / (m : ℝ)) ^ (m - 1) := by
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hf : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
    have h1 : (m.factorial : ℝ) = m * ((m - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (show m ≠ 0 by omega)).symm
    have h2 : (1 + 1 / (m : ℝ)) = ((m + 1 : ℕ) : ℝ) / m := by
      push_cast
      field_simp
    rw [show m + 1 - 2 = m - 1 by omega, Nat.add_sub_cancel, h1, h2, div_pow]
    rcases Nat.lt_or_ge m 2 with h3 | h3
    · have : m = 1 := by omega
      subst this
      norm_num
    · have h4 : (m : ℝ) ^ (m - 1) = m * (m : ℝ) ^ (m - 2) := by
        rw [← pow_succ']
        congr 1
        omega
      have h5 : (m : ℝ) ^ (m - 2) ≠ 0 := pow_ne_zero _ hm0
      rw [h4]
      field_simp
  have hlt : ∀ m : ℕ, 1 ≤ m → (1 + 1 / (m : ℝ)) ^ (m - 1) < Real.exp 1 := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : 1 + 1 / (m : ℝ) < Real.exp (1 / m) := by
      rw [add_comm]
      exact Real.add_one_lt_exp (by positivity)
    have h2 : (1 : ℝ) ≤ 1 + 1 / (m : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
      linarith
    calc (1 + 1 / (m : ℝ)) ^ (m - 1) ≤ (1 + 1 / (m : ℝ)) ^ m :=
          pow_le_pow_right₀ h2 (Nat.sub_le m 1)
      _ < Real.exp (1 / m) ^ m := pow_lt_pow_left₀ h1 (by positivity) (by omega)
      _ = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]
          congr 1
          field_simp
  refine ⟨hratio m hm, hlt m hm, he, ?_⟩
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [hratio m hm, show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
    have h3 : 0 ≤ (1 + 1 / (m : ℝ)) ^ (m - 1) := by positivity
    exact mul_le_mul ih ((hlt m hm).trans he).le h3 (by positivity)

/-- **The second proof of (eq:ratioheight), through the tree-graph bound** (App. B l.247-256, audit
B.27). On `|y| = 3/2`, `q = y⁻¹`: `1 + 6|q - 1| ≤ 11`, and for every `m ≥ 1`
`|G_m(y)| ≤ (27/8)^m (121/4)^{m-1} = (4/121) (3267/32)^m < 108^m/15`. -/
theorem p2K_ratioheight_tree (m : ℕ) (hm : 1 ≤ m) (y : ℂ) (hy : ‖y‖ = 3 / 2) :
    1 + 6 * ‖y⁻¹ - 1‖ ≤ 11 ∧
      ‖aeval y (exAE_q m)‖ ≤ (27 / 8) ^ m * (121 / 4) ^ (m - 1) ∧
      ((27 / 8 : ℝ)) ^ m * (121 / 4) ^ (m - 1) = 4 / 121 * (3267 / 32) ^ m ∧
      (4 / 121 * (3267 / 32) ^ m : ℝ) < 108 ^ m / 15 := by
  have hy0 : y ≠ 0 := fun h ↦ by norm_num [h] at hy
  have hq : ‖y⁻¹‖ = 2 / 3 := by rw [norm_inv, hy]; norm_num
  have h11 : 1 + 6 * ‖y⁻¹ - 1‖ ≤ 11 := by
    have h := norm_sub_le y⁻¹ 1
    rw [hq, norm_one] at h
    linarith
  have hL : NeZero (2 * m + 1) := ⟨by omega⟩
  refine ⟨h11, ?_, ?_, ?_⟩
  · have h1 := p2K_G_eq_Hocc (2 * m + 1) (by omega) m hm (by omega) y hy0
    have h2 := (p2K_treebound_torus (2 * m + 1) (by omega)).1 y⁻¹ (by rw [hq]; norm_num) m hm
    have h3 := (p2K_tree_constants m hm).2.2.2
    rw [← norm_neg, h1, norm_mul, norm_pow, hy, pow_mul]
    have h4 : (1 + 6 * ‖y⁻¹ - 1‖) ^ (m - 1) ≤ 11 ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) h11 _
    calc ((3 / 2 : ℝ) ^ 3) ^ m * ‖aeval y⁻¹ (p2K_Hocc (infraEdges (2 * m + 1)) m)‖
        ≤ ((3 / 2 : ℝ) ^ 3) ^ m * ((11 / 4) ^ (m - 1) * 11 ^ (m - 1)) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
          exact mul_le_mul h3 h4 (by positivity) (by positivity)
      _ = (27 / 8) ^ m * (121 / 4) ^ (m - 1) := by
          rw [← mul_pow]
          norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.add_sub_cancel, pow_succ, pow_succ, mul_right_comm, ← mul_pow]
    norm_num
    ring
  · have h1 : (3267 / 32 : ℝ) ^ m ≤ 108 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h2 : (0 : ℝ) < 108 ^ m := by positivity
    linarith

end Ising3D
