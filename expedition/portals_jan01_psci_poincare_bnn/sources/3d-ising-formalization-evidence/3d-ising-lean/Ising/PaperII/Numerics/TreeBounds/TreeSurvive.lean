import Ising.PaperII.Numerics.TreeBounds.TreeWeights

/-!
# Order-34 speed-up S4, step II.4b: the surviving trees are locally admissible

Design of 17 December 2026 (`IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bounds/`,
`PLAN.md` section 3.2), second part of the proof of `bnd_treebound_parity` (`BndTree.lean`).

A tree `T` with positions `x` that survives Penrose's identity for the parity-ordered weights
(`bnd_surv`, no coincident pair in `R(T)`) and whose edges are stays or bonds satisfies the local
conditions of the design:

* (A1) two distinct bond neighbours of one label sit on distinct sites (non-backtracking,
  distinct sibling sites): the path `c - u - c'` consists of two bonds, lighter than the
  coincident pair `{c, c'}`;
* (A2) two distinct bond neighbours of members of one stay cluster at an **odd** site sit on
  distinct sites: their common site is even, so the pair is heavier than the stays at the odd
  site and the bonds on the path;
* (A3) no pair of one stay cluster lies in `R(T)`, so the tree restricts to a Penrose tree on
  every stay cluster (`bnd_clu_penrose`, `bnd_penrose_count`: `(r - 1)!` of them).

`bnd_adm` collects (A0) (stays or bonds), (A1)-(A3) and, for the recursion of `BndTreeDecomp`,
a condition (P) on a *phantom parent site*: in a branch hanging from a larger tree the parent of
the root is not part of the branch, but it still excludes one neighbouring site.
`bnd_cnt` is the weighted count of the admissible trees with a fixed root site;
`bnd_connSum_le_cnt` bounds the connected sum of the torus by these counts.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

section adm

variable {ι : Type*}

/-- The stay subgraph: the edges of `T` joining two labels at the same site. Its connected
components are the *stay clusters*. -/
def bnd_stay (L : ℕ) (x : ι → InfraSite L) (T : SimpleGraph ι) : SimpleGraph ι where
  Adj a b := T.Adj a b ∧ x a = x b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- The stay subgraph is a subgraph. -/
theorem bnd_stay_le (L : ℕ) (x : ι → InfraSite L) (T : SimpleGraph ι) : bnd_stay L x T ≤ T :=
  fun _ _ h ↦ h.1

/-- The labels of a stay cluster sit on one site. -/
theorem bnd_stay_reach_eq (L : ℕ) {x : ι → InfraSite L} {T : SimpleGraph ι} {a b : ι}
    (h : (bnd_stay L x T).Reachable a b) : x a = x b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hab _ ih => exact hab.2.trans ih

variable [Fintype ι] [DecidableEq ι]

/-- **Local admissibility** of a tree `T` with positions `x`, root `ρ` and optional phantom parent
site `par`:
* (A0) every edge of `T` is a stay (`x_a = x_b`) or a bond of the torus;
* (A1) two distinct bond neighbours `c ≠ c'` of a label `u` sit on distinct sites;
* (A2) if `u`, `u'` lie in one stay cluster at an odd site, distinct bond neighbours `c` of `u`
  and `c'` of `u'` sit on distinct sites;
* (A3) no pair of labels of one stay cluster lies in `R(T)` for the weights `w_x`;
* (P) if `par = some p`: no bond neighbour of `ρ` sits at `p`, and if `ρ` sits on an odd site,
  no bond neighbour of any member of the stay cluster of `ρ` sits at `p`. -/
def bnd_adm (L : ℕ) [NeZero L] (τ : Sym2 ι → ℝ) (x : ι → InfraSite L) (T : SimpleGraph ι) (ρ : ι)
    (par : Option (InfraSite L)) : Prop :=
  (∀ a b, T.Adj a b → x a = x b ∨ s(x a, x b) ∈ infraEdges L) ∧
  (∀ u c c', T.Adj u c → T.Adj u c' → c ≠ c' → x c ≠ x u → x c' ≠ x u → x c ≠ x c') ∧
  (∀ u u' c c', (bnd_stay L x T).Reachable u u' → ¬ bnd_even L (x u) → T.Adj u c →
    T.Adj u' c' → c ≠ c' → x c ≠ x u → x c' ≠ x u' → x c ≠ x c') ∧
  (∀ a b, (bnd_stay L x T).Reachable a b → s(a, b) ∉ p2K_heavy (bnd_w L τ x) T) ∧
  (∀ p, par = some p → ∀ u c, (bnd_stay L x T).Reachable ρ u →
    (u = ρ ∨ ¬ bnd_even L (x ρ)) → T.Adj u c → x c ≠ x u → x c ≠ p)

/-- In a tree, a pair of distinct labels joined by edges of `T` lighter than the pair itself lies
in `R(T)`: it is not an edge of `T`, since the one-edge path would be lighter than itself. -/
theorem bnd_aux_ts_heavy {w : Sym2 ι → ℝ} {T : SimpleGraph ι} (hT : T.IsTree) {c c' : ι}
    (hne : c ≠ c') (hr : (p2K_light w T (w s(c, c'))).Reachable c c') :
    s(c, c') ∈ p2K_heavy w T := by
  refine (p2K_mem_heavy w T hT c c').mpr ⟨hne, fun hadj ↦ ?_, hr⟩
  have h := (p2K_tree_path_iff w T hT _ c c').mpr hr (SimpleGraph.Walk.cons hadj .nil)
    (by simp [hne]) s(c, c') (by simp)
  exact lt_irrefl _ h

/-- A surviving tree has no coincident pair `{c, c'}` joined by edges of `T` lighter than it. -/
theorem bnd_aux_ts_false (L : ℕ) {τ : Sym2 ι → ℝ} {x : ι → InfraSite L} {T : SimpleGraph ι}
    (hT : T.IsTree) (hs : bnd_surv L τ x T) {c c' : ι} (hne : c ≠ c') (hx : x c = x c')
    (hr : (p2K_light (bnd_w L τ x) T (bnd_w L τ x s(c, c'))).Reachable c c') : False :=
  hs _ (bnd_aux_ts_heavy hT hne hr) (by rw [Sym2.map_mk]; exact Sym2.mk_isDiag_iff.mpr hx)

omit [Fintype ι] [DecidableEq ι] in
/-- An edge of `T` between two distinct sites (class `0`) is lighter than a coincident pair. -/
theorem bnd_aux_ts_bond (L : ℕ) {τ : Sym2 ι → ℝ} (hτ : bnd_IsTie τ) {x : ι → InfraSite L}
    {T : SimpleGraph ι} {a b c c' : ι} (hab : T.Adj a b) (hx : x a ≠ x b) (hc : x c = x c') :
    (p2K_light (bnd_w L τ x) T (bnd_w L τ x s(c, c'))).Adj a b := by
  refine ⟨hab, bnd_w_lt_of_cls_lt L hτ x ?_⟩
  simp only [bnd_cls_mk, hx, hc, ↓reduceIte]
  split_ifs <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
/-- The labels of a stay cluster at an odd site are joined by stays lighter (class `1`) than a
coincident pair at an even site (class `2`). -/
theorem bnd_aux_ts_stay (L : ℕ) {τ : Sym2 ι → ℝ} (hτ : bnd_IsTie τ) {x : ι → InfraSite L}
    {T : SimpleGraph ι} {c c' : ι} (hc : x c = x c') (he : bnd_even L (x c)) {a b : ι}
    (hab : (bnd_stay L x T).Reachable a b) (ha : ¬ bnd_even L (x a)) :
    (p2K_light (bnd_w L τ x) T (bnd_w L τ x s(c, c'))).Reachable a b := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => rfl
  | @cons a₁ a₂ _ hst _ ih =>
    have hl : (p2K_light (bnd_w L τ x) T (bnd_w L τ x s(c, c'))).Adj a₁ a₂ := by
      refine ⟨hst.1, bnd_w_lt_of_cls_lt L hτ x ?_⟩
      have ha' : ¬ bnd_even L (x a₂) := hst.2 ▸ ha
      have he' : bnd_even L (x c') := hc ▸ he
      simp only [bnd_cls_mk, hst.2, ha', hc, he', ↓reduceIte]
      norm_num
    exact hl.reachable.trans (ih (hst.2 ▸ ha))

/-- (A1) for surviving trees: if two distinct bond neighbours `c`, `c'` of `u` sat on one site,
the pair `{c, c'}` (class `≥ 1`) would be heavier than the two bonds of the path `c - u - c'`
(class `0`), hence in `R(T)` (`p2K_mem_heavy`; `T` has no triangle). -/
theorem bnd_surv_A1 (L : ℕ) [NeZero L] {τ : Sym2 ι → ℝ} (hτ : bnd_IsTie τ)
    {x : ι → InfraSite L} {T : SimpleGraph ι} (hT : T.IsTree) (hs : bnd_surv L τ x T) :
    ∀ u c c', T.Adj u c → T.Adj u c' → c ≠ c' → x c ≠ x u → x c' ≠ x u → x c ≠ x c' := by
  intro u c c' hc hc' hne hcu hc'u hx
  exact bnd_aux_ts_false L hT hs hne hx ((bnd_aux_ts_bond L hτ hc.symm hcu hx).reachable.trans
    (bnd_aux_ts_bond L hτ hc' (Ne.symm hc'u) hx).reachable)

/-- (A2) for surviving trees on the torus of even side: the bond neighbours `c` of `u` and `c'`
of `u'` (members of one stay cluster at an odd site `s`) sit on even sites (`bnd_even_nbr`); if
they coincided, `{c, c'}` (class `2`) would be heavier than every edge of the path
`c - u ~ u' - c'` (two bonds of class `0`, stays at `s` of class `1`), hence in `R(T)`. -/
theorem bnd_surv_A2 (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) {τ : Sym2 ι → ℝ}
    (hτ : bnd_IsTie τ) {x : ι → InfraSite L} {T : SimpleGraph ι} (hT : T.IsTree)
    (hs : bnd_surv L τ x T) (h0 : ∀ a b, T.Adj a b → x a = x b ∨ s(x a, x b) ∈ infraEdges L) :
    ∀ u u' c c', (bnd_stay L x T).Reachable u u' → ¬ bnd_even L (x u) → T.Adj u c →
      T.Adj u' c' → c ≠ c' → x c ≠ x u → x c' ≠ x u' → x c ≠ x c' := by
  intro u u' c c' hu hodd hc hc' hne hcu hc'u hx
  have hb : x c ∈ bnd_nbr L (x u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h0 u c hc).resolve_left (Ne.symm hcu)⟩
  have he : bnd_even L (x c) := (bnd_even_nbr L hL hLe hb).mpr hodd
  refine bnd_aux_ts_false L hT hs hne hx ?_
  exact ((bnd_aux_ts_bond L hτ hc.symm hcu hx).reachable.trans
    (bnd_aux_ts_stay L hτ hx he hu hodd)).trans
      (bnd_aux_ts_bond L hτ hc' (Ne.symm hc'u) hx).reachable

/-- (A3) for surviving trees: the pairs of a stay cluster are coincident. -/
theorem bnd_surv_A3 (L : ℕ) [NeZero L] {τ : Sym2 ι → ℝ} {x : ι → InfraSite L}
    {T : SimpleGraph ι} (hs : bnd_surv L τ x T) :
    ∀ a b, (bnd_stay L x T).Reachable a b → s(a, b) ∉ p2K_heavy (bnd_w L τ x) T := by
  intro a b hab hR
  exact hs _ hR (by rw [Sym2.map_mk]; exact Sym2.mk_isDiag_iff.mpr (bnd_stay_reach_eq L hab))

/-- **Surviving trees are admissible** (without phantom parent), if their edges are stays or
bonds. -/
theorem bnd_adm_of_surv (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) {τ : Sym2 ι → ℝ}
    (hτ : bnd_IsTie τ) {x : ι → InfraSite L} {T : SimpleGraph ι} (hT : T.IsTree)
    (hs : bnd_surv L τ x T) (h0 : ∀ a b, T.Adj a b → x a = x b ∨ s(x a, x b) ∈ infraEdges L)
    (ρ : ι) : bnd_adm L τ x T ρ none :=
  ⟨h0, bnd_surv_A1 L hτ hT hs, bnd_surv_A2 L hL hLe hτ hT hs h0, bnd_surv_A3 L hs,
    fun _ h ↦ by simp at h⟩

open Classical in
/-- The term of a surviving tree is at most the term of an admissible tree: if an edge of `T` is
neither a stay nor a bond its edge weight vanishes. -/
theorem bnd_surv_term_le (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) {z : ℝ} (hz : 0 ≤ z)
    {τ : Sym2 ι → ℝ} (hτ : bnd_IsTie τ) (x : ι → InfraSite L) {T : SimpleGraph ι}
    (hT : T.IsTree) (ρ : ι) :
    (if bnd_surv L τ x T then ∏ e ∈ blockEq_expf_edges T, bnd_ew L z (e.map x) else 0) ≤
      if bnd_adm L τ x T ρ none then ∏ e ∈ blockEq_expf_edges T, bnd_ew L z (e.map x) else 0 := by
  have hP : 0 ≤ ∏ e ∈ blockEq_expf_edges T, bnd_ew L z (e.map x) :=
    Finset.prod_nonneg fun e _ ↦ bnd_ew_nonneg L hz _
  by_cases hs : bnd_surv L τ x T
  · by_cases h0 : ∀ a b, T.Adj a b → x a = x b ∨ s(x a, x b) ∈ infraEdges L
    · simp only [hs, bnd_adm_of_surv L hL hLe hτ hT hs h0 ρ, ↓reduceIte, le_refl]
    · push Not at h0
      obtain ⟨a, b, hab, hne, hnb⟩ := h0
      have hz0 : ∏ e ∈ blockEq_expf_edges T, bnd_ew L z (e.map x) = 0 := by
        refine Finset.prod_eq_zero (i := s(a, b)) (blockEq_expf_mk_mem_edges.mpr hab) ?_
        have hd : ¬ (s(x a, x b)).IsDiag := fun h ↦ hne (Sym2.mk_isDiag_iff.mp h)
        simp only [Sym2.map_mk, bnd_ew, hd, hnb, ↓reduceIte]
      simp only [hs, hz0, ↓reduceIte]
      split_ifs <;> exact le_rfl
  · simp only [hs, ↓reduceIte]
    split_ifs
    · exact hP
    · exact le_rfl

end adm

open Classical in
/-- **The weighted count of admissible trees**: the sum over the trees `T` on the labels `ι` and
the positions `x` with the root `ρ` at the site `s` of `Π_{ab ∈ T} |F_q(x_a, x_b)|` (as a function
of `z = |q - 1|`), restricted to the admissible pairs `(T, x)` (tie-break `τ`, phantom parent
`par`). -/
def bnd_cnt (L : ℕ) [NeZero L] (z : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (τ : Sym2 ι → ℝ) (ρ : ι) (s : InfraSite L) (par : Option (InfraSite L)) : ℝ :=
  ∑ T : SimpleGraph ι with T.IsTree, ∑ x : ι → InfraSite L with x ρ = s,
    if bnd_adm L τ x T ρ par then ∏ e ∈ blockEq_expf_edges T, bnd_ew L z (e.map x) else 0

/-- The count is nonnegative for `z ≥ 0`. -/
theorem bnd_cnt_nonneg (L : ℕ) [NeZero L] {z : ℝ} (hz : 0 ≤ z) (ι : Type) [Fintype ι]
    [DecidableEq ι] (τ : Sym2 ι → ℝ) (ρ : ι) (s : InfraSite L) (par : Option (InfraSite L)) :
    0 ≤ bnd_cnt L z ι τ ρ s par := by
  unfold bnd_cnt
  refine Finset.sum_nonneg fun T _ ↦ Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs
  · exact Finset.prod_nonneg fun e _ ↦ bnd_ew_nonneg L hz _
  · exact le_rfl

/-- **The connected sum of the even torus is bounded by the counts of admissible trees**, one
count for each site of the root label `0` (`bnd_connSum_le`, `bnd_surv_term_le`, regrouping the
positions by the site of the root). -/
theorem bnd_connSum_le_cnt (L : ℕ) [NeZero L] (hL : 4 ≤ L) (hLe : Even L) (q : ℂ) (hq : ‖q‖ ≤ 1)
    (m : ℕ) (hm : 1 ≤ m) :
    ‖p2K_connSum (p2K_Fq (infraEdges L) q) Finset.univ m‖ ≤
      ∑ s : InfraSite L, bnd_cnt L ‖q - 1‖ (Fin m) (bnd_tau0 (Fin m)) ⟨0, hm⟩ s none := by
  classical
  refine (bnd_connSum_le L q hq m).trans ?_
  have h1 : ∀ x : Fin m → InfraSite L, ∀ T ∈ Finset.univ.filter (fun T : SimpleGraph (Fin m) ↦
      T.IsTree), (if bnd_surv L (bnd_tau0 (Fin m)) x T then
        ∏ e ∈ blockEq_expf_edges T, bnd_ew L ‖q - 1‖ (e.map x) else 0) ≤
      if bnd_adm L (bnd_tau0 (Fin m)) x T ⟨0, hm⟩ none then
        ∏ e ∈ blockEq_expf_edges T, bnd_ew L ‖q - 1‖ (e.map x) else 0 := fun x T hT ↦
    bnd_surv_term_le L hL hLe (norm_nonneg _) (bnd_tau0_isTie (Fin m)) x
      (Finset.mem_filter.mp hT).2 ⟨0, hm⟩
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum (h1 x)).trans_eq ?_
  set f : (Fin m → InfraSite L) → SimpleGraph (Fin m) → ℝ := fun x T ↦
    if bnd_adm L (bnd_tau0 (Fin m)) x T ⟨0, hm⟩ none then
      ∏ e ∈ blockEq_expf_edges T, bnd_ew L ‖q - 1‖ (e.map x) else 0 with hf
  have e2 : ∀ T : SimpleGraph (Fin m), ∑ x : Fin m → InfraSite L, f x T =
      ∑ s : InfraSite L, ∑ x : Fin m → InfraSite L with x ⟨0, hm⟩ = s, f x T := fun T ↦
    (Finset.sum_fiberwise Finset.univ (fun x : Fin m → InfraSite L ↦ x ⟨0, hm⟩)
      (fun x ↦ f x T)).symm
  calc ∑ x : Fin m → InfraSite L, ∑ T : SimpleGraph (Fin m) with T.IsTree, f x T
      = ∑ T : SimpleGraph (Fin m) with T.IsTree, ∑ x : Fin m → InfraSite L, f x T :=
        Finset.sum_comm
    _ = ∑ T : SimpleGraph (Fin m) with T.IsTree, ∑ s : InfraSite L,
          ∑ x : Fin m → InfraSite L with x ⟨0, hm⟩ = s, f x T :=
        Finset.sum_congr rfl fun T _ ↦ e2 T
    _ = ∑ s : InfraSite L, ∑ T : SimpleGraph (Fin m) with T.IsTree,
          ∑ x : Fin m → InfraSite L with x ⟨0, hm⟩ = s, f x T := Finset.sum_comm
    _ = _ := by
        unfold bnd_cnt
        rfl

end

end Ising3D
