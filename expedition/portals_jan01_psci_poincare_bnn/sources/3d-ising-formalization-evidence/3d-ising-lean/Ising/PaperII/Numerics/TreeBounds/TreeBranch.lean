import Ising.PaperII.Pressure.TreeExpansion.Penrose

/-!
# Order-34 speed-up S4, step II.5b: tree surgery at a cluster

Generic lemmas for the root-cluster decomposition of `BndTreeDecomp.lean` (design of 17 December
2026, `IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bndTree/PLAN.md`, section 2, step 1).
No positions, no torus.

Let `T` be a tree on a finite label set and `C` a set of labels on which `T` restricts to a
connected graph. For a label `i ∉ C`:

* `bnd_aux_td_exists_attach`, `bnd_aux_td_attach_unique`: exactly one edge `u - c` of `T` joins
  the component of `i` in `T` minus `C` to `C` (`u ∈ C`, `c ∉ C`); otherwise the edge `u - c`
  would not be a bridge;
* `bnd_aux_td_rt`: this **attaching pair** `(u, c)`; it is constant on the components of `T` minus
  `C` (`bnd_aux_td_rt_eq_of_reach`);
* `bnd_aux_td_comap_conn`: a set of labels closed under a subgraph `H ≤ T` and `H`-connected
  carries a connected restriction of `T`;
* `bnd_aux_td_prod_branch`, `bnd_aux_td_prod_edges`: a product over the edges of `T` splits into
  the edges inside `C`, and for every branch its attaching edge and its own edges;
* `bnd_aux_td_heavy_sub`: Penrose's set `R` of a restriction of `T` lies in `R(T)` if the weights
  are compatible;
* `bnd_aux_td_inj_le`: a sum over a finite set that injects into a product of finite sets is at
  most the product of the sums (nonnegative weights).
-/

set_option autoImplicit false

namespace Ising3D

open SimpleGraph

noncomputable section

section branch

variable {ι : Type*}

/-- The edges of `T` with both ends outside `C`. -/
def bnd_aux_td_out (T : SimpleGraph ι) (C : Finset ι) : SimpleGraph ι where
  Adj a b := T.Adj a b ∧ a ∉ C ∧ b ∉ C
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- The edges of `T` with both ends in `C`. -/
def bnd_aux_td_inn (T : SimpleGraph ι) (C : Finset ι) : SimpleGraph ι where
  Adj a b := T.Adj a b ∧ a ∈ C ∧ b ∈ C
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- Labels joined to a label outside `C` by edges outside `C` are outside `C`. -/
theorem bnd_aux_td_out_reach_notMem {T : SimpleGraph ι} {C : Finset ι} {a b : ι}
    (h : (bnd_aux_td_out T C).Reachable a b) (ha : a ∉ C) : b ∉ C := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons hab _ ih => exact ih hab.2.2

/-- **Existence of the attaching edge**: in a connected graph, a label `i ∉ C` is joined by edges
outside `C` to a label `c ∉ C` adjacent to some `u ∈ C` (`C` nonempty). -/
theorem bnd_aux_td_exists_attach {T : SimpleGraph ι} (hT : T.Connected) {C : Finset ι}
    {v : ι} (hv : v ∈ C) {i : ι} (hi : i ∉ C) :
    ∃ u c, u ∈ C ∧ c ∉ C ∧ T.Adj u c ∧ (bnd_aux_td_out T C).Reachable i c := by
  obtain ⟨p⟩ := hT.preconnected i v
  induction p with
  | nil => exact absurd hv hi
  | @cons a b _ hab p ih =>
    by_cases hb : b ∈ C
    · exact ⟨b, a, hb, hi, hab.symm, Reachable.refl _⟩
    · obtain ⟨u, c, hu, hc, huc, hr⟩ := ih hv hb
      have h1 : (bnd_aux_td_out T C).Adj a b := ⟨hab, hi, hb⟩
      exact ⟨u, c, hu, hc, huc, h1.reachable.trans hr⟩

/-- **Uniqueness of the attaching edge**: in an acyclic graph whose restriction to `C` is
connected, two edges `u - c`, `u' - c'` from `C` to labels `c`, `c'` joined outside `C` coincide;
otherwise `c ~ c' - u' ~ u` avoids the edge `u - c`, which is a bridge. -/
theorem bnd_aux_td_attach_unique {T : SimpleGraph ι} (hT : T.IsAcyclic) {C : Finset ι}
    (hC : ∀ a ∈ C, ∀ b ∈ C, (bnd_aux_td_inn T C).Reachable a b) {u c u' c' : ι}
    (hu : u ∈ C) (hc : c ∉ C) (huc : T.Adj u c) (hu' : u' ∈ C) (huc' : T.Adj u' c')
    (hr : (bnd_aux_td_out T C).Reachable c c') : u = u' ∧ c = c' := by
  by_contra hne
  have hb := isAcyclic_iff_forall_adj_isBridge.mp hT huc
  rw [isBridge_iff] at hb
  apply hb
  have h1 : bnd_aux_td_out T C ≤ T.deleteEdges {s(u, c)} := by
    intro a b hab
    refine deleteEdges_adj.mpr ⟨hab.1, fun h ↦ ?_⟩
    rw [Set.mem_singleton_iff] at h
    rcases Sym2.eq_iff.mp h with ⟨h4, -⟩ | ⟨-, h4⟩
    · exact hab.2.1 (h4 ▸ hu)
    · exact hab.2.2 (h4 ▸ hu)
  have h2 : bnd_aux_td_inn T C ≤ T.deleteEdges {s(u, c)} := by
    intro a b hab
    refine deleteEdges_adj.mpr ⟨hab.1, fun h ↦ ?_⟩
    rw [Set.mem_singleton_iff] at h
    rcases Sym2.eq_iff.mp h with ⟨-, h4⟩ | ⟨h4, -⟩
    · exact hc (h4 ▸ hab.2.2)
    · exact hc (h4 ▸ hab.2.1)
  have h3 : (T.deleteEdges {s(u, c)}).Adj u' c' := by
    refine deleteEdges_adj.mpr ⟨huc', fun h ↦ ?_⟩
    rw [Set.mem_singleton_iff] at h
    rcases Sym2.eq_iff.mp h with ⟨h4, h5⟩ | ⟨h4, -⟩
    · exact hne ⟨h4.symm, h5.symm⟩
    · exact hc (h4 ▸ hu')
  exact ((hC u hu u' hu').mono h2).trans (h3.reachable.trans (hr.symm.mono h1))

open Classical in
/-- The **attaching pair** `(u, c)` of a label `i` outside `C`: `c ∉ C` is joined to `i` by edges
outside `C`, and `u ∈ C` is adjacent to `c` (`(i, i)` if there is none). -/
def bnd_aux_td_rt (T : SimpleGraph ι) (C : Finset ι) (i : ι) : ι × ι :=
  if h : ∃ p : ι × ι, p.1 ∈ C ∧ p.2 ∉ C ∧ T.Adj p.1 p.2 ∧ (bnd_aux_td_out T C).Reachable i p.2
  then h.choose else (i, i)

/-- The attaching pair of `i ∉ C` is an attaching pair of the component of `i`. -/
theorem bnd_aux_td_rt_spec {T : SimpleGraph ι} (hT : T.Connected) {C : Finset ι} {v : ι}
    (hv : v ∈ C) {i : ι} (hi : i ∉ C) :
    (bnd_aux_td_rt T C i).1 ∈ C ∧ (bnd_aux_td_rt T C i).2 ∉ C ∧
      T.Adj (bnd_aux_td_rt T C i).1 (bnd_aux_td_rt T C i).2 ∧
      (bnd_aux_td_out T C).Reachable i (bnd_aux_td_rt T C i).2 := by
  have h : ∃ p : ι × ι, p.1 ∈ C ∧ p.2 ∉ C ∧ T.Adj p.1 p.2 ∧
      (bnd_aux_td_out T C).Reachable i p.2 := by
    obtain ⟨u, c, h⟩ := bnd_aux_td_exists_attach hT hv hi
    exact ⟨(u, c), h⟩
  rw [bnd_aux_td_rt]
  split_ifs
  exact h.choose_spec

/-- Any attaching pair of the component of `i ∉ C` is the attaching pair of `i`. -/
theorem bnd_aux_td_rt_eq {T : SimpleGraph ι} (hT : T.IsTree) {C : Finset ι}
    (hC : ∀ a ∈ C, ∀ b ∈ C, (bnd_aux_td_inn T C).Reachable a b) {i u c : ι} (hi : i ∉ C)
    (hu : u ∈ C) (huc : T.Adj u c) (hr : (bnd_aux_td_out T C).Reachable i c) :
    bnd_aux_td_rt T C i = (u, c) := by
  obtain ⟨h1, h2, h3, h4⟩ := bnd_aux_td_rt_spec hT.connected hu hi
  obtain ⟨e1, e2⟩ := bnd_aux_td_attach_unique hT.isAcyclic hC h1 h2 h3 hu huc
    (h4.symm.trans hr)
  exact Prod.ext e1 e2

/-- The attaching pair is constant on the components of `T` minus `C`. -/
theorem bnd_aux_td_rt_eq_of_reach {T : SimpleGraph ι} (hT : T.IsTree) {C : Finset ι}
    (hC : ∀ a ∈ C, ∀ b ∈ C, (bnd_aux_td_inn T C).Reachable a b) {v : ι} (hv : v ∈ C)
    {i j : ι} (hi : i ∉ C) (hij : (bnd_aux_td_out T C).Reachable i j) :
    bnd_aux_td_rt T C i = bnd_aux_td_rt T C j := by
  have hj := bnd_aux_td_out_reach_notMem hij hi
  obtain ⟨h1, h2, h3, h4⟩ := bnd_aux_td_rt_spec hT.connected hv hj
  exact bnd_aux_td_rt_eq hT hC hi h1 h3 (hij.trans h4)

/-- A set `B ∋ c` of labels, closed under the edges of a subgraph `H ≤ T` and joined to `c` by
edges of `H`, carries a connected restriction of `T`. -/
theorem bnd_aux_td_comap_conn {T H : SimpleGraph ι} (hHT : H ≤ T) (B : Finset ι) {c : ι}
    (hc : c ∈ B) (hreach : ∀ j ∈ B, H.Reachable c j)
    (hcl : ∀ a b, H.Adj a b → a ∈ B → b ∈ B) :
    (T.comap (Subtype.val : B → ι)).Connected := by
  have key : ∀ a j (p : H.Walk a j) (ha : a ∈ B) (hj : j ∈ B),
      (T.comap (Subtype.val : B → ι)).Reachable ⟨a, ha⟩ ⟨j, hj⟩ := by
    intro a j p
    induction p with
    | nil => intro ha hj; exact Reachable.refl _
    | @cons a b _ hab _ ih =>
      intro ha hj
      have hadj : (T.comap (Subtype.val : B → ι)).Adj ⟨a, ha⟩ ⟨b, hcl _ _ hab ha⟩ := hHT hab
      exact hadj.reachable.trans (ih _ hj)
  rw [connected_iff]
  refine ⟨fun a b ↦ ?_, ⟨⟨c, hc⟩⟩⟩
  obtain ⟨p⟩ := hreach a.1 a.2
  obtain ⟨q⟩ := hreach b.1 b.2
  exact (key _ _ p hc a.2).symm.trans (key _ _ q hc b.2)

/-- **Penrose's set of a restriction.** If `T` and its restriction to `B` are trees and the
weights `w'` of the pairs of `B` are ordered like the weights `w` of the image pairs, a pair of
`R(T|_B)` gives a pair of `R(T)`. -/
theorem bnd_aux_td_heavy_sub [Fintype ι] [DecidableEq ι] {T : SimpleGraph ι} (hT : T.IsTree)
    (B : Finset ι) (hTB : (T.comap (Subtype.val : B → ι)).IsTree) (w : Sym2 ι → ℝ)
    (w' : Sym2 B → ℝ)
    (hw : ∀ e f : Sym2 B, w' e < w' f → w (e.map Subtype.val) < w (f.map Subtype.val))
    {a b : B} (h : s(a, b) ∈ p2K_heavy w' (T.comap (Subtype.val : B → ι))) :
    s(a.1, b.1) ∈ p2K_heavy w T := by
  obtain ⟨hne, hadj, hr⟩ := (p2K_mem_heavy _ _ hTB a b).mp h
  refine (p2K_mem_heavy w T hT _ _).mpr ⟨fun h' ↦ hne (Subtype.ext h'), hadj, ?_⟩
  exact hr.map (⟨Subtype.val, fun {c d} hcd ↦ ⟨hcd.1, by
    simpa only [Sym2.map_mk] using hw _ _ hcd.2⟩⟩ :
    p2K_light w' (T.comap (Subtype.val : B → ι)) (w' s(a, b)) →g p2K_light w T (w s(a.1, b.1)))

open Classical in
/-- **The edges at a branch.** If the only edge of `T` leaving `B` is `c - u` (`c ∈ B`,
`u ∉ B`), the edges of `T` meeting `B` are `u - c` and the edges of `T|_B`. -/
theorem bnd_aux_td_prod_branch [Fintype ι] [DecidableEq ι] {M : Type*} [CommMonoid M]
    (T : SimpleGraph ι) (B : Finset ι) {u c : ι} (hu : u ∉ B) (hc : c ∈ B) (huc : T.Adj u c)
    (hexit : ∀ a b, T.Adj a b → a ∈ B → b ∉ B → a = c ∧ b = u) (f : Sym2 ι → M) :
    ∏ e ∈ (blockEq_expf_edges T).filter (fun e ↦ ∃ a ∈ e, a ∈ B), f e =
      f s(u, c) * ∏ e ∈ blockEq_expf_edges (T.comap (Subtype.val : B → ι)),
        f (e.map Subtype.val) := by
  have h : (blockEq_expf_edges T).filter (fun e ↦ ∃ a ∈ e, a ∈ B) = insert s(u, c)
      ((blockEq_expf_edges (T.comap (Subtype.val : B → ι))).image (Sym2.map Subtype.val)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [Finset.mem_filter, blockEq_expf_mk_mem_edges, Finset.mem_insert, Finset.mem_image]
      constructor
      · rintro ⟨hab, y, hy, hyB⟩
        by_cases ha : a ∈ B
        · by_cases hb : b ∈ B
          · exact Or.inr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), blockEq_expf_mk_mem_edges.mpr hab, rfl⟩
          · obtain ⟨h1, h2⟩ := hexit a b hab ha hb
            subst h1 h2
            exact Or.inl Sym2.eq_swap
        · have hb : b ∈ B := by
            rcases Sym2.mem_iff.mp hy with h1 | h1
            · exact absurd (h1 ▸ hyB) ha
            · exact h1 ▸ hyB
          obtain ⟨h1, h2⟩ := hexit b a hab.symm hb ha
          subst h1 h2
          exact Or.inl rfl
      · rintro (h | ⟨e', he', heq⟩)
        · refine ⟨?_, c, ?_, hc⟩
          · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; exact huc
            · rw [h1, h2]; exact huc.symm
          · rw [h]; exact Sym2.mem_mk_right u c
        · induction e' using Sym2.ind with
          | _ a' b' =>
            have hab' := blockEq_expf_mk_mem_edges.mp he'
            rw [Sym2.map_mk] at heq
            refine ⟨?_, a'.1, ?_, a'.2⟩
            · rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [← h1, ← h2]; exact hab'
              · rw [← h1, ← h2]; exact hab'.symm
            · rw [← heq]; exact Sym2.mem_mk_left _ _
  rw [h, Finset.prod_insert, Finset.prod_image]
  · intro x _ y _ hxy
    exact Sym2.map.injective Subtype.val_injective hxy
  · rw [Finset.mem_image]
    rintro ⟨e, -, heq⟩
    have h1 : u ∈ Sym2.map (Subtype.val : B → ι) e := by
      rw [heq]; exact Sym2.mem_mk_left u c
    obtain ⟨y, -, hy⟩ := Sym2.mem_map.mp h1
    exact hu (hy ▸ y.2)

open Classical in
/-- **A product over the edges of `T`, branch by branch.** Let the labels outside `C` be
partitioned into the sets `B σ`, with no edge of `T` between two of them and `f = 1` on the edges
inside `C`. If `F σ = 1` for an empty `B σ`, and otherwise `F σ` is the factor of the only edge
`u - c` leaving `B σ` times the factors of the edges of `T|_{B σ}`, then the product of `f` over
the edges of `T` is `Π_σ F σ`. -/
theorem bnd_aux_td_prod_edges [Fintype ι] [DecidableEq ι] {S : Type*} [Fintype S]
    {M : Type*} [CommMonoid M] (T : SimpleGraph ι) (C : Finset ι) (B : S → Finset ι)
    (f : Sym2 ι → M) (F : S → M) (hB : ∀ i, i ∉ C → ∃ σ, i ∈ B σ)
    (hBC : ∀ σ i, i ∈ B σ → i ∉ C) (hdisj : ∀ σ σ' i, i ∈ B σ → i ∈ B σ' → σ = σ')
    (hcross : ∀ σ σ' a b, T.Adj a b → a ∈ B σ → b ∈ B σ' → σ = σ')
    (hint : ∀ a b, T.Adj a b → a ∈ C → b ∈ C → f s(a, b) = 1)
    (hF : ∀ σ, (B σ = ∅ ∧ F σ = 1) ∨ ∃ u c, u ∉ B σ ∧ c ∈ B σ ∧ T.Adj u c ∧
      (∀ a b, T.Adj a b → a ∈ B σ → b ∉ B σ → a = c ∧ b = u) ∧
      F σ = f s(u, c) * ∏ e ∈ blockEq_expf_edges (T.comap (Subtype.val : B σ → ι)),
        f (e.map Subtype.val)) :
    ∏ e ∈ blockEq_expf_edges T, f e = ∏ σ, F σ := by
  set E : S → Finset (Sym2 ι) := fun σ ↦
    (blockEq_expf_edges T).filter (fun e ↦ ∃ a ∈ e, a ∈ B σ) with hE
  have hFE : ∀ σ, F σ = ∏ e ∈ E σ, f e := by
    intro σ
    rcases hF σ with ⟨h1, h2⟩ | ⟨u, c, hu, hc, huc, hexit, h2⟩
    · rw [h2]
      symm
      refine Finset.prod_eq_one fun e he ↦ ?_
      obtain ⟨-, a, -, ha⟩ := Finset.mem_filter.mp he
      rw [h1] at ha
      exact absurd ha (Finset.notMem_empty a)
    · rw [h2, hE]
      exact (bnd_aux_td_prod_branch T (B σ) hu hc huc hexit f).symm
  rw [Finset.prod_congr rfl fun σ _ ↦ hFE σ, ← Finset.prod_filter_mul_prod_filter_not
    (blockEq_expf_edges T) (fun e ↦ ∀ a ∈ e, a ∈ C)]
  have h1 : ∏ e ∈ (blockEq_expf_edges T).filter (fun e ↦ ∀ a ∈ e, a ∈ C), f e = 1 := by
    refine Finset.prod_eq_one fun e he ↦ ?_
    obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      exact hint a b (blockEq_expf_mk_mem_edges.mp he1) (he2 a (Sym2.mem_mk_left a b))
        (he2 b (Sym2.mem_mk_right a b))
  have h2 : (blockEq_expf_edges T).filter (fun e ↦ ¬ ∀ a ∈ e, a ∈ C) =
      Finset.univ.biUnion E := by
    ext e
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨he, hn⟩
      push Not at hn
      obtain ⟨a, ha, haC⟩ := hn
      obtain ⟨σ, hσ⟩ := hB a haC
      exact ⟨σ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, a, ha, hσ⟩⟩
    · rintro ⟨σ, -, he⟩
      obtain ⟨he, a, ha, haB⟩ := Finset.mem_filter.mp he
      exact ⟨he, fun h ↦ hBC σ a haB (h a ha)⟩
  have h3 : (↑(Finset.univ : Finset S) : Set S).PairwiseDisjoint E := by
    intro σ _ σ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    obtain ⟨he1, a, ha, haB⟩ := Finset.mem_filter.mp he
    obtain ⟨-, a', ha', haB'⟩ := Finset.mem_filter.mp he'
    by_cases haa : a = a'
    · exact hne (hdisj σ σ' a haB (haa ▸ haB'))
    · rw [(Sym2.mem_and_mem_iff haa).mp ⟨ha, ha'⟩] at he1
      exact hne (hcross σ σ' a a' (blockEq_expf_mk_mem_edges.mp he1) haB haB')
  rw [h1, one_mul, h2, Finset.prod_biUnion h3]

/-- **Sums along an injection into a product.** If `a ↦ (e₀ a, (e σ a)_σ)` is injective on `A`,
maps `A` into `Q × Π_σ D σ`, and `W a = Π_σ g σ (e σ a)` with `g ≥ 0`, then
`Σ_{a ∈ A} W a ≤ |Q| Π_σ Σ_{d ∈ D σ} g σ d`. -/
theorem bnd_aux_td_inj_le {α P S : Type*} [Fintype S] [DecidableEq S] {κ : S → Type*}
    (A : Finset α) (W : α → ℝ) (Q : Finset P) (D : ∀ σ, Finset (κ σ)) (g : ∀ σ, κ σ → ℝ)
    (hg : ∀ σ d, 0 ≤ g σ d) (e₀ : α → P) (e : ∀ σ, α → κ σ)
    (he₀ : ∀ a ∈ A, e₀ a ∈ Q) (he : ∀ a ∈ A, ∀ σ, e σ a ∈ D σ)
    (hinj : ∀ a ∈ A, ∀ a' ∈ A, e₀ a = e₀ a' → (∀ σ, e σ a = e σ a') → a = a')
    (hW : ∀ a ∈ A, W a = ∏ σ, g σ (e σ a)) :
    ∑ a ∈ A, W a ≤ (Q.card : ℝ) * ∏ σ, ∑ d ∈ D σ, g σ d := by
  classical
  set F : α → P × (∀ σ, κ σ) := fun a ↦ (e₀ a, fun σ ↦ e σ a) with hF
  have hinjF : Set.InjOn F A := fun a ha a' ha' h ↦
    hinj a ha a' ha' (congrArg Prod.fst h) fun σ ↦ congrFun (congrArg Prod.snd h) σ
  have hR : (Q.card : ℝ) * ∏ σ, ∑ d ∈ D σ, g σ d =
      ∑ y ∈ Q ×ˢ Fintype.piFinset D, ∏ σ, g σ (y.2 σ) := by
    rw [Finset.prod_univ_sum, Finset.sum_product]
    simp only [Finset.sum_const, nsmul_eq_mul]
  rw [hR]
  calc ∑ a ∈ A, W a = ∑ y ∈ A.image F, ∏ σ, g σ (y.2 σ) := by
        rw [Finset.sum_image hinjF]
        exact Finset.sum_congr rfl fun a ha ↦ hW a ha
    _ ≤ ∑ y ∈ Q ×ˢ Fintype.piFinset D, ∏ σ, g σ (y.2 σ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ ↦
          Finset.prod_nonneg fun σ _ ↦ hg σ _
        intro y hy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_product.mpr ⟨he₀ a ha, Fintype.mem_piFinset.mpr (he a ha)⟩

end branch

end

end Ising3D
