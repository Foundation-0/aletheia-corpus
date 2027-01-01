import Ising.PaperII.Cubic.Correlations.Definitions
import Ising.PaperII.Cubic.FiniteGraphs.Corr

/-!
# Locality of formal correlations (stage AC, Lemma 2.7)

`manuscript/cubic_ising_ams.tex`, Lemma 2.7 (`lem:correlation-locality`, tex 373-408). Fix a finite
source set `S ⊂ ℤ^d`.

* `cubAC_coeff_C_stable`: the coefficients of total edge degree at most `N` of the per-edge
  correlation `C_G(S; x)` do not change when the finite induced subgraph `G ⊆ 𝕃_d` is enlarged,
  once `G` contains the lattice distance-`N` neighbourhood of `S`;
* `cubAC_coeff_corrE_stable`, `cubAC_coeff_corrE_eq_corr`: the same for the directional
  correlations `C_G(S; t)`; their stable values are the coefficients of the integer series
  `C_d(S; t)` (`cubAC_corr`);
* `cubAC_order_corr_pair`: `ord_t C_d({u, v}; t) ≥ ‖u - v‖₁`.

The proof follows the paper. If `[x^m] C_G(S) ≠ 0`, every vertex of the support of `m` is joined
inside the support to a source (`cubAC_reachable_of_coeff_C_ne_zero`): the edges that do not meet
the components of the sources form a vertex-disjoint part whose polynomials factor out of `N_G(S)`
and `P_G`, so its variables do not occur. A path of at most `|m|` lattice edges moves a vertex by
at most `|m|` in the `ℓ¹` norm (`cubAC_l1_le_length`), so the support lies in the distance-`|m|`
neighbourhood of `S`.

Also: the coefficient formula of a directional specialisation over any coefficient ring
(`cubAC_coeff_dirSpec`) and the quotient form `C_G(S; t) · P_G(t) = N_G(S; t)`
(`cubAC_corrE_mul_P`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### Restricted substitutions over a general coefficient ring -/

section Subst

variable {V : Type*} [DecidableEq V]

/-- The product `∏_{e} a_e^{m_e}` for the restricted substitution `a_e = X (w e)` on `E` and `0`
off `E` is the monomial `x^{w_* m}` if `supp m ⊆ E`, and `0` otherwise. -/
theorem cubAC_prod_restrict {τ R : Type*} [DecidableEq τ] [CommRing R] (E : Finset (Sym2 V))
    (w : Sym2 V → τ) (m : Sym2 V →₀ ℕ) :
    (m.prod fun s n ↦ (if s ∈ E then (MvPowerSeries.X (w s) : MvPowerSeries τ R) else 0) ^ n) =
      if m.support ⊆ E then
        ((MvPolynomial.monomial (m.mapDomain w) (1 : R) : MvPolynomial τ R) :
          MvPowerSeries τ R)
      else 0 := by
  split_ifs with hd
  · rw [← MvPolynomial.rename_monomial, ← MvPolynomial.prod_X_pow_eq_monomial, map_prod,
      Finsupp.prod, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    simp [hd hs, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  · obtain ⟨s, hs, hsE⟩ := Finset.not_subset.1 hd
    rw [Finsupp.prod]
    refine Finset.prod_eq_zero hs ?_
    simp only [hsE, ↓reduceIte]
    exact zero_pow (Finsupp.mem_support_iff.1 hs)

/-- Coefficients of the restricted substitution `x_e ↦ t_{w e}` on `E` (`0` off `E`), over any
commutative ring: `[t^α] f(t) = Σ [x^m] f` over the multiplicities `m` supported on `E` with
`w_* m = α`. -/
theorem cubAC_coeff_subst_restrict {τ R : Type*} [DecidableEq τ] [CommRing R]
    (E : Finset (Sym2 V)) (w : Sym2 V → τ) (f : MvPowerSeries (Sym2 V) R) (α : τ →₀ ℕ) :
    MvPowerSeries.coeff α (MvPowerSeries.subst
        (fun e ↦ if e ∈ E then (MvPowerSeries.X (w e) : MvPowerSeries τ R) else 0) f) =
      ∑ m ∈ (E.finsuppAntidiag α.degree).filter (fun m ↦ m.mapDomain w = α),
        MvPowerSeries.coeff m f := by
  have ha := cubAA_hasSubst_restrict E (fun e ↦ (MvPowerSeries.X (w e) : MvPowerSeries τ R))
    fun _ ↦ MvPowerSeries.constantCoeff_X _
  rw [MvPowerSeries.coeff_subst ha]
  have hterm : ∀ m : Sym2 V →₀ ℕ, MvPowerSeries.coeff m f •
      MvPowerSeries.coeff α (m.prod fun s n ↦
        (if s ∈ E then (MvPowerSeries.X (w s) : MvPowerSeries τ R) else 0) ^ n) =
      if m ∈ (E.finsuppAntidiag α.degree).filter (fun m ↦ m.mapDomain w = α) then
        MvPowerSeries.coeff m f else 0 := by
    intro m
    rw [cubAC_prod_restrict]
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    by_cases hd : m.support ⊆ E
    · simp only [hd, ↓reduceIte, MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial,
        smul_eq_mul, mul_ite, mul_one, mul_zero, and_true]
      by_cases hα : m.mapDomain w = α
      · have hdeg : E.sum m = α.degree := by
          rw [← hα, Finsupp.degree_mapDomain, Finsupp.degree_apply]
          exact (Finset.sum_subset hd fun e _ he ↦ Finsupp.notMem_support_iff.1 he).symm
        simp [hα, hdeg]
      · simp [hα]
    · simp [hd]
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset _ (s := (E.finsuppAntidiag α.degree).filter
    (fun m ↦ m.mapDomain w = α)) fun m hm ↦ by
      by_contra h
      exact hm (by simp only [Finset.mem_coe] at h; simp only [h, ↓reduceIte])]
  exact Finset.sum_congr rfl fun m hm ↦ by simp only [hm, ↓reduceIte]

/-- Membership in `E.finsuppAntidiag n`: support in `E` and total degree `n`. -/
theorem cubAC_mem_finsuppAntidiag {E : Finset (Sym2 V)} {n : ℕ} {m : Sym2 V →₀ ℕ} :
    m ∈ E.finsuppAntidiag n ↔ m.support ⊆ E ∧ m.degree = n := by
  rw [Finset.mem_finsuppAntidiag]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    rw [← h1, Finsupp.degree_apply]
    exact Finset.sum_subset h2 fun e _ he ↦ Finsupp.notMem_support_iff.1 he
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    rw [← h1, Finsupp.degree_apply]
    exact (Finset.sum_subset h2 fun e _ he ↦ Finsupp.notMem_support_iff.1 he).symm

end Subst

variable {d : ℕ}

/-- The coefficients of `C_d(S; t)`: the coefficient of `t^α` is that of `C_G(S; t)`, `G` the
subgraph induced on the lattice distance-`|α|` neighbourhood of `S`. -/
theorem cubAC_coeff_corr [NeZero d] (S : Finset (Fin d → ℤ)) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (cubAC_corr d S) =
      MvPowerSeries.coeff α (cubAC_corrE d (cubAC_indEdges d (cubAC_ball d α.degree S)) S) := by
  rw [MvPowerSeries.coeff_apply (cubAC_corr d S), cubAC_corr]

/-- Coefficients of the directional specialisation: `[t^α] f(t) = Σ [x^m] f` over the
multiplicities `m` supported on `E` with directional degrees `α`. -/
theorem cubAC_coeff_dirSpec [NeZero d] (E : Finset (Sym2 (Fin d → ℤ)))
    (f : MvPowerSeries (Sym2 (Fin d → ℤ)) ℤ) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (cubAC_dirSpec d E f) =
      ∑ m ∈ (E.finsuppAntidiag α.degree).filter (fun m ↦ m.mapDomain cubAB_dir = α),
        MvPowerSeries.coeff m f :=
  cubAC_coeff_subst_restrict E cubAB_dir f α

/-! ### Sources reach every vertex of a contributing support -/

section Reach

variable {V : Type*} [DecidableEq V]

open Classical in
/-- Splitting an edge set by a vertex property `R` that propagates along edges: the edges meeting
`R` and the others have disjoint vertex sets. -/
theorem cubAC_disjoint_verts_split (F : Finset (Sym2 V)) (R : V → Prop)
    (hR : ∀ e ∈ F, ∀ x ∈ e, ∀ y ∈ e, R x → R y) :
    Disjoint (cubAA_verts (F.filter fun e ↦ ∃ w ∈ e, R w))
      (cubAA_verts (F.filter fun e ↦ ¬ ∃ w ∈ e, R w)) := by
  rw [Finset.disjoint_left]
  intro x h₁ h₂
  obtain ⟨e₁, he₁, hx₁⟩ := cubAA_mem_verts.1 h₁
  obtain ⟨e₂, he₂, hx₂⟩ := cubAA_mem_verts.1 h₂
  obtain ⟨he₁F, w, hw, hRw⟩ := Finset.mem_filter.1 he₁
  obtain ⟨_, hnot⟩ := Finset.mem_filter.1 he₂
  exact hnot ⟨x, hx₂, hR e₁ he₁F w hw x hx₁ hRw⟩

/-- **Components without sources do not contribute** (proof of Lemma 2.7, tex 384-394): if
`[x^m] C_G(S) ≠ 0`, every vertex of the support graph of `m` is joined, inside that graph, to a
source. -/
theorem cubAC_reachable_of_coeff_C_ne_zero {E : Finset (Sym2 V)} {S : Finset V}
    {m : Sym2 V →₀ ℕ} (hm : MvPowerSeries.coeff m (cubAA_C E S) ≠ 0) :
    ∀ x ∈ cubAA_verts m.support, ∃ s ∈ S,
      (SimpleGraph.fromEdgeSet (m.support : Set (Sym2 V))).Reachable s x := by
  classical
  have hmE := cubAA_support_subset_of_coeff_C_ne_zero hm
  set F := m.support with hFdef
  have hmF : MvPowerSeries.coeff m (cubAA_C F S) ≠ 0 := by
    rwa [← cubAA_coeff_C_eq_coeff_C_support hmE]
  set G := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  set R : V → Prop := fun x ↦ ∃ s ∈ S, G.Reachable s x with hRdef
  have hR : ∀ e ∈ F, ∀ x ∈ e, ∀ y ∈ e, R x → R y := fun e he x hx y hy ⟨s, hs, h⟩ ↦
    ⟨s, hs, h.trans (cubAA_reachable_of_mem_edge he hx hy)⟩
  set F₁ := F.filter fun e ↦ ∃ w ∈ e, R w
  set F₂ := F.filter fun e ↦ ¬ ∃ w ∈ e, R w
  have hdisj : Disjoint (cubAA_verts F₁) (cubAA_verts F₂) := cubAC_disjoint_verts_split F R hR
  have hunion : F₁ ∪ F₂ = F := Finset.filter_union_filter_not_eq _ _
  have hS₂ : ∀ s ∈ S, s ∉ cubAA_verts F₂ := by
    intro s hs hs₂
    obtain ⟨e, he, hse⟩ := cubAA_mem_verts.1 hs₂
    exact (Finset.mem_filter.1 he).2 ⟨s, hse, s, hs, SimpleGraph.Reachable.refl s⟩
  have hfac := cubAA_N_union hdisj S
  rw [hunion] at hfac
  have hS₁ : S.filter (fun x ↦ x ∉ cubAA_verts F₂) = S := Finset.filter_true_of_mem hS₂
  have hS₀ : S.filter (fun x ↦ x ∈ cubAA_verts F₂) = ∅ := Finset.filter_false_of_mem hS₂
  rw [hS₁, hS₀, cubAA_N_empty] at hfac
  have hP : cubAA_P F = cubAA_P F₁ * cubAA_P F₂ := by
    rw [← hunion, cubAA_P_union hdisj]
  have hC : cubAA_C F S = cubAA_C F₁ S := by
    symm
    refine cubAA_eq_C_of_mul_P ?_
    rw [hP, hfac, MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← mul_assoc, cubAA_C_mul_P]
  rw [hC] at hmF
  have hsub := cubAA_support_subset_of_coeff_C_ne_zero hmF
  intro x hx
  obtain ⟨e, he, hxe⟩ := cubAA_mem_verts.1 hx
  obtain ⟨-, w, hw, hRw⟩ := Finset.mem_filter.1 (hsub he)
  exact hR e he w hw x hxe hRw

end Reach

/-! ### Lattice distance -/

/-- `‖-v‖₁ = ‖v‖₁`. -/
theorem cubAC_l1_neg (v : Fin d → ℤ) : cubAC_l1 (-v) = cubAC_l1 v := by
  simp [cubAC_l1]

/-- `‖u - v‖₁ = ‖v - u‖₁`. -/
theorem cubAC_l1_sub_comm (u v : Fin d → ℤ) : cubAC_l1 (u - v) = cubAC_l1 (v - u) := by
  rw [← cubAC_l1_neg, neg_sub]

/-- The triangle inequality `‖u - w‖₁ ≤ ‖u - v‖₁ + ‖v - w‖₁`. -/
theorem cubAC_l1_triangle (u v w : Fin d → ℤ) :
    cubAC_l1 (u - w) ≤ cubAC_l1 (u - v) + cubAC_l1 (v - w) := by
  unfold cubAC_l1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.sub_apply]
  have h := Int.natAbs_add_le (u i - v i) (v i - w i)
  rwa [sub_add_sub_cancel] at h

/-- `‖e_i‖₁ = 1`. -/
theorem cubAC_l1_unit (i : Fin d) : cubAC_l1 (cubAB_unit d i) = 1 := by
  unfold cubAC_l1
  rw [Finset.sum_eq_single i]
  · simp [cubAB_unit_apply]
  · intro j _ hj
    simp [cubAB_unit_apply, hj]
  · simp

/-- The two ends of a lattice edge are at distance `1`. -/
theorem cubAC_l1_of_edge {b : cubAB_Bond d} {x y : Fin d → ℤ} (h : cubAB_edge b = s(x, y)) :
    cubAC_l1 (x - y) = 1 := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [sub_add_cancel_left, cubAC_l1_neg, cubAC_l1_unit]
  · rw [add_sub_cancel_left, cubAC_l1_unit]

/-- A walk along lattice edges from `u` to `v` has at least `‖u - v‖₁` steps. -/
theorem cubAC_l1_le_length {F : Set (Sym2 (Fin d → ℤ))} (hF : F ⊆ cubAB_latEdges d)
    {u v : Fin d → ℤ} (p : (SimpleGraph.fromEdgeSet F).Walk u v) : cubAC_l1 (u - v) ≤ p.length := by
  induction p with
  | nil => simp [cubAC_l1]
  | @cons x y z h p ih =>
    rw [SimpleGraph.fromEdgeSet_adj] at h
    obtain ⟨b, hb⟩ := hF h.1
    have h1 := cubAC_l1_of_edge hb
    rw [SimpleGraph.Walk.length_cons]
    have h2 := cubAC_l1_triangle x y z
    omega

/-- Lattice-distance form of the source lemma: if `[x^m] C_G(S) ≠ 0` for a lattice graph `G`,
every vertex of the support of `m` is within lattice distance `|m|` of a source. -/
theorem cubAC_l1_le_of_coeff_C_ne_zero {E : Finset (Sym2 (Fin d → ℤ))}
    (hE : (E : Set (Sym2 (Fin d → ℤ))) ⊆ cubAB_latEdges d) {S : Finset (Fin d → ℤ)}
    {m : Sym2 (Fin d → ℤ) →₀ ℕ} (hm : MvPowerSeries.coeff m (cubAA_C E S) ≠ 0) :
    ∀ x ∈ cubAA_verts m.support, ∃ s ∈ S, cubAC_l1 (s - x) ≤ m.degree := by
  intro x hx
  obtain ⟨s, hs, hreach⟩ := cubAC_reachable_of_coeff_C_ne_zero hm x hx
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  have hsub : (m.support : Set (Sym2 (Fin d → ℤ))) ⊆ cubAB_latEdges d :=
    (Finset.coe_subset.2 (cubAA_support_subset_of_coeff_C_ne_zero hm)).trans hE
  exact ⟨s, hs, (cubAC_l1_le_length hsub p).trans
    ((cubAA_length_le_card_of_isPath hp).trans (cubAA_card_support_le_degree m))⟩

/-! ### Neighbourhoods and induced subgraphs -/

/-- Membership in the lattice distance-`N` neighbourhood. -/
theorem cubAC_mem_ball {N : ℕ} {S : Finset (Fin d → ℤ)} {v : Fin d → ℤ} :
    v ∈ cubAC_ball d N S ↔ ∃ s ∈ S, cubAC_l1 (v - s) ≤ N := by
  simp only [cubAC_ball, cubAC_ball0, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨s, hs, w, ⟨-, hw⟩, rfl⟩
    exact ⟨s, hs, by rwa [add_sub_cancel_left]⟩
  · rintro ⟨s, hs, h⟩
    refine ⟨s, hs, v - s, ⟨fun i ↦ ?_, h⟩, add_sub_cancel _ _⟩
    have hi : ((v - s) i).natAbs ≤ cubAC_l1 (v - s) :=
      Finset.single_le_sum (f := fun j ↦ ((v - s) j).natAbs) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)
    omega

/-- The neighbourhoods increase with the radius. -/
theorem cubAC_ball_mono {N N' : ℕ} (h : N ≤ N') (S : Finset (Fin d → ℤ)) :
    cubAC_ball d N S ⊆ cubAC_ball d N' S := fun v hv ↦ by
  obtain ⟨s, hs, hd⟩ := cubAC_mem_ball.1 hv
  exact cubAC_mem_ball.2 ⟨s, hs, hd.trans h⟩

/-- The sources lie in every neighbourhood. -/
theorem cubAC_subset_ball (N : ℕ) (S : Finset (Fin d → ℤ)) : S ⊆ cubAC_ball d N S :=
  fun s hs ↦ cubAC_mem_ball.2 ⟨s, hs, by simp [cubAC_l1]⟩

/-- The edges of the induced subgraph on `W` are the lattice edges with both ends in `W`. -/
theorem cubAC_mem_indEdges {W : Finset (Fin d → ℤ)} {e : Sym2 (Fin d → ℤ)} :
    e ∈ cubAC_indEdges d W ↔ e ∈ cubAB_latEdges d ∧ ∀ v ∈ e, v ∈ W := by
  constructor
  · intro he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 he
    have hb' := Finset.mem_filter.1 hb
    refine ⟨⟨b, rfl⟩, fun v hv ↦ ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact (Finset.mem_product.1 hb'.1).1
    · exact hb'.2
  · rintro ⟨⟨b, rfl⟩, h⟩
    refine Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨h _ (Sym2.mem_mk_left _ _), Finset.mem_univ _⟩, h _ (Sym2.mem_mk_right _ _)⟩, rfl⟩

/-- The induced subgraph is monotone in the vertex set. -/
theorem cubAC_indEdges_mono {W W' : Finset (Fin d → ℤ)} (h : W ⊆ W') :
    cubAC_indEdges d W ⊆ cubAC_indEdges d W' := fun e he ↦ by
  rw [cubAC_mem_indEdges] at he ⊢
  exact ⟨he.1, fun v hv ↦ h (he.2 v hv)⟩

/-- The induced subgraph consists of lattice edges. -/
theorem cubAC_indEdges_subset_latEdges (W : Finset (Fin d → ℤ)) :
    (cubAC_indEdges d W : Set (Sym2 (Fin d → ℤ))) ⊆ cubAB_latEdges d :=
  fun _ he ↦ (cubAC_mem_indEdges.1 he).1

/-- Lattice edges are not loops. -/
theorem cubAC_not_isDiag_of_mem_latEdges {e : Sym2 (Fin d → ℤ)} (he : e ∈ cubAB_latEdges d) :
    ¬ e.IsDiag := by
  obtain ⟨b, rfl⟩ := he
  rw [cubAB_edge, Sym2.mk_isDiag_iff]
  exact cubAB_sp_ends_ne b

/-! ### Stabilisation -/

/-- A monomial of total degree at most `N` with nonzero coefficient in `C_{G'}(S)`, `G'` induced
on any `W'`, is supported in the subgraph induced on any `W ⊇` the distance-`N` neighbourhood
of `S`. -/
theorem cubAC_support_subset_indEdges {S W W' : Finset (Fin d → ℤ)} {N : ℕ}
    (hW : cubAC_ball d N S ⊆ W) {m : Sym2 (Fin d → ℤ) →₀ ℕ} (hm : m.degree ≤ N)
    (h : MvPowerSeries.coeff m (cubAA_C (cubAC_indEdges d W') S) ≠ 0) :
    m.support ⊆ cubAC_indEdges d W := by
  intro e he
  have hE' := cubAA_support_subset_of_coeff_C_ne_zero h
  refine cubAC_mem_indEdges.2 ⟨(cubAC_mem_indEdges.1 (hE' he)).1, fun v hv ↦ hW ?_⟩
  obtain ⟨s, hs, hd⟩ := cubAC_l1_le_of_coeff_C_ne_zero (cubAC_indEdges_subset_latEdges W') h v
    (cubAA_mem_verts.2 ⟨e, he, hv⟩)
  exact cubAC_mem_ball.2 ⟨s, hs, by rw [cubAC_l1_sub_comm]; omega⟩

/-- **Locality, per-edge form** (Lemma 2.7, tex 375-379): if `W ⊆ W'` are finite and `W` contains
the lattice distance-`N` neighbourhood of `S`, the coefficients of total edge degree at most `N`
of `C_G(S; x)` and `C_{G'}(S; x)` agree, `G`, `G'` the subgraphs of `𝕃_d` induced on `W`, `W'`. -/
theorem cubAC_coeff_C_stable {S W W' : Finset (Fin d → ℤ)} {N : ℕ}
    (hW : cubAC_ball d N S ⊆ W) (hWW : W ⊆ W') {m : Sym2 (Fin d → ℤ) →₀ ℕ} (hm : m.degree ≤ N) :
    MvPowerSeries.coeff m (cubAA_C (cubAC_indEdges d W) S) =
      MvPowerSeries.coeff m (cubAA_C (cubAC_indEdges d W') S) := by
  by_cases h : MvPowerSeries.coeff m (cubAA_C (cubAC_indEdges d W) S) ≠ 0 ∨
      MvPowerSeries.coeff m (cubAA_C (cubAC_indEdges d W') S) ≠ 0
  · have hs : m.support ⊆ cubAC_indEdges d W := by
      rcases h with h | h
      · exact cubAC_support_subset_indEdges hW hm h
      · exact cubAC_support_subset_indEdges hW hm h
    rw [cubAA_coeff_C_eq_coeff_C_support hs,
      cubAA_coeff_C_eq_coeff_C_support (hs.trans (cubAC_indEdges_mono hWW))]
  · push Not at h
    rw [h.1, h.2]

/-- **Locality, directional form**: under the hypotheses of `cubAC_coeff_C_stable`, the
coefficients of total degree at most `N` of `C_G(S; t)` and `C_{G'}(S; t)` agree. -/
theorem cubAC_coeff_corrE_stable [NeZero d] {S W W' : Finset (Fin d → ℤ)} {N : ℕ}
    (hW : cubAC_ball d N S ⊆ W) (hWW : W ⊆ W') {α : Fin d →₀ ℕ} (hα : α.degree ≤ N) :
    MvPowerSeries.coeff α (cubAC_corrE d (cubAC_indEdges d W) S) =
      MvPowerSeries.coeff α (cubAC_corrE d (cubAC_indEdges d W') S) := by
  rw [cubAC_corrE, cubAC_corrE, cubAC_coeff_dirSpec, cubAC_coeff_dirSpec]
  have hsub : ((cubAC_indEdges d W).finsuppAntidiag α.degree).filter
      (fun m ↦ m.mapDomain cubAB_dir = α) ⊆
      ((cubAC_indEdges d W').finsuppAntidiag α.degree).filter
      (fun m ↦ m.mapDomain cubAB_dir = α) := by
    intro m hm
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
    obtain ⟨hs, hd⟩ := cubAC_mem_finsuppAntidiag.1 hm1
    exact Finset.mem_filter.2 ⟨cubAC_mem_finsuppAntidiag.2
      ⟨hs.trans (cubAC_indEdges_mono hWW), hd⟩, hm2⟩
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨-, hd⟩ := cubAC_mem_finsuppAntidiag.1 (Finset.mem_filter.1 hm).1
    exact cubAC_coeff_C_stable hW hWW (by rw [hd]; exact hα)
  · intro m hm hm'
    by_contra h
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hm
    obtain ⟨-, hd⟩ := cubAC_mem_finsuppAntidiag.1 hm1
    have hs := cubAC_support_subset_indEdges hW (by rw [hd]; exact hα) h
    exact hm' (Finset.mem_filter.2 ⟨cubAC_mem_finsuppAntidiag.2 ⟨hs, hd⟩, hm2⟩)

/-- **The infinite-lattice correlation**: for every finite `W` containing the lattice
distance-`N` neighbourhood of `S` and every `α` with `|α| ≤ N`, the coefficient of `t^α` of
`C_G(S; t)`, `G` induced on `W`, is the coefficient of `C_d(S; t)`. -/
theorem cubAC_coeff_corrE_eq_corr [NeZero d] {S W : Finset (Fin d → ℤ)} {N : ℕ}
    (hW : cubAC_ball d N S ⊆ W) {α : Fin d →₀ ℕ} (hα : α.degree ≤ N) :
    MvPowerSeries.coeff α (cubAC_corrE d (cubAC_indEdges d W) S) =
      MvPowerSeries.coeff α (cubAC_corr d S) := by
  rw [cubAC_coeff_corr]
  have h1 : cubAC_ball d α.degree S ⊆ W := (cubAC_ball_mono hα S).trans hW
  rw [cubAC_coeff_corrE_stable h1 (Finset.subset_union_left (s₂ := cubAC_ball d α.degree S))
    le_rfl, cubAC_coeff_corrE_stable (subset_refl _) (Finset.subset_union_right (s₁ := W))
    le_rfl]

/-- The directional specialisation of `1` is `1`. -/
theorem cubAC_dirSpec_one [NeZero d] (E : Finset (Sym2 (Fin d → ℤ))) :
    cubAC_dirSpec d E 1 = 1 := by
  rw [cubAC_dirSpec, ← MvPolynomial.coe_one, MvPowerSeries.subst_coe, map_one]

/-- The directional specialisation of `0` is `0`. -/
theorem cubAC_dirSpec_zero [NeZero d] (E : Finset (Sym2 (Fin d → ℤ))) :
    cubAC_dirSpec d E 0 = 0 := by
  have ha := cubAA_hasSubst_restrict (R := ℤ) E
    (fun e ↦ (MvPowerSeries.X (cubAB_dir e) : MvPowerSeries (Fin d) ℤ))
    fun e ↦ MvPowerSeries.constantCoeff_X (cubAB_dir e)
  rw [cubAC_dirSpec, ← MvPowerSeries.coe_substAlgHom ha, map_zero]

/-- `C_d(∅; t) = 1`. -/
theorem cubAC_corr_empty [NeZero d] : cubAC_corr d (∅ : Finset (Fin d → ℤ)) = 1 := by
  ext α
  rw [cubAC_coeff_corr, cubAC_corrE, cubAA_C_empty, cubAC_dirSpec_one]

/-- `C_d(S; t) = 0` for a source set of odd cardinality. -/
theorem cubAC_corr_eq_zero_of_odd [NeZero d] {S : Finset (Fin d → ℤ)} (hS : Odd S.card) :
    cubAC_corr d S = 0 := by
  ext α
  rw [cubAC_coeff_corr, cubAC_corrE, cubAA_C_eq_zero_of_odd _
    (fun e he ↦ cubAC_not_isDiag_of_mem_latEdges (cubAC_indEdges_subset_latEdges _ he)) S hS,
    cubAC_dirSpec_zero, map_zero]

/-! ### The order of two-point correlations -/

/-- A nonzero coefficient of `t^α` in `C_G({u, v}; t)`, `G` a finite lattice graph, has
`|α| ≥ ‖u - v‖₁`. -/
theorem cubAC_l1_le_of_coeff_corrE_ne_zero [NeZero d] {E : Finset (Sym2 (Fin d → ℤ))}
    (hE : (E : Set (Sym2 (Fin d → ℤ))) ⊆ cubAB_latEdges d) (u v : Fin d → ℤ)
    {α : Fin d →₀ ℕ} (h : MvPowerSeries.coeff α (cubAC_corrE d E {u, v}) ≠ 0) :
    cubAC_l1 (u - v) ≤ α.degree := by
  rw [cubAC_corrE, cubAC_coeff_dirSpec] at h
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_filter, cubAC_mem_finsuppAntidiag] at hm
  obtain ⟨hsub, hconn, hu, hv, -⟩ := cubAA_correlation_support _
    (fun e he ↦ cubAC_not_isDiag_of_mem_latEdges (hE he)) hm0
  obtain ⟨p, hp⟩ := (hconn u hu v hv).exists_isPath
  have hlat : (m.support : Set (Sym2 (Fin d → ℤ))) ⊆ cubAB_latEdges d :=
    (Finset.coe_subset.2 hsub).trans hE
  calc cubAC_l1 (u - v) ≤ p.length := cubAC_l1_le_length hlat p
    _ ≤ m.support.card := cubAA_length_le_card_of_isPath hp
    _ ≤ m.degree := cubAA_card_support_le_degree m
    _ = α.degree := hm.1.2

/-- A nonzero coefficient of `t^α` in `C_d({u, v}; t)` has `|α| ≥ ‖u - v‖₁`. -/
theorem cubAC_l1_le_of_coeff_corr_ne_zero [NeZero d] (u v : Fin d → ℤ) {α : Fin d →₀ ℕ}
    (h : MvPowerSeries.coeff α (cubAC_corr d {u, v}) ≠ 0) : cubAC_l1 (u - v) ≤ α.degree := by
  rw [cubAC_coeff_corr] at h
  exact cubAC_l1_le_of_coeff_corrE_ne_zero (cubAC_indEdges_subset_latEdges _) u v h

/-- **Order of two-point correlations** (Lemma 2.7, tex 380-383):
`ord_t C_d({u, v}; t) ≥ ‖u - v‖₁`. -/
theorem cubAC_order_corr_pair [NeZero d] (u v : Fin d → ℤ) :
    ((cubAC_l1 (u - v) : ℕ) : ℕ∞) ≤ (cubAC_corr d {u, v}).order :=
  MvPowerSeries.nat_le_order fun α hα ↦ by
    by_contra h
    have := cubAC_l1_le_of_coeff_corr_ne_zero u v h
    omega

/-! ### The quotient form -/

/-- The directional specialisation of `x^A = ∏_{e ∈ A} x_e` for `A ⊆ E`. -/
theorem cubAC_dirSpec_prod_X [NeZero d] {E A : Finset (Sym2 (Fin d → ℤ))} (hA : A ⊆ E) :
    cubAC_dirSpec d E ((∏ e ∈ A, MvPolynomial.X e : MvPolynomial (Sym2 (Fin d → ℤ)) ℤ) :
      MvPowerSeries (Sym2 (Fin d → ℤ)) ℤ) =
      ((MvPolynomial.rename cubAB_dir (∏ e ∈ A, MvPolynomial.X e) :
        MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ) := by
  rw [cubAC_dirSpec, MvPowerSeries.subst_coe, map_prod, map_prod,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  simp [hA he, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

/-- The directional specialisation of the source polynomial is `N_G(S; t)`. -/
theorem cubAC_dirSpec_N [NeZero d] (E : Finset (Sym2 (Fin d → ℤ))) (S : Finset (Fin d → ℤ)) :
    cubAC_dirSpec d E (cubAA_N E S : MvPowerSeries (Sym2 (Fin d → ℤ)) ℤ) =
      ((MvPolynomial.rename cubAB_dir (cubAA_N E S) : MvPolynomial (Fin d) ℤ) :
        MvPowerSeries (Fin d) ℤ) := by
  have ha := cubAA_hasSubst_restrict (R := ℤ) E
    (fun e ↦ (MvPowerSeries.X (cubAB_dir e) : MvPowerSeries (Fin d) ℤ))
    fun e ↦ MvPowerSeries.constantCoeff_X (cubAB_dir e)
  have hcoe : ∀ (s : Finset (Finset (Sym2 (Fin d → ℤ))))
      (f : Finset (Sym2 (Fin d → ℤ)) → MvPolynomial (Sym2 (Fin d → ℤ)) ℤ),
      ((∑ A ∈ s, f A : MvPolynomial (Sym2 (Fin d → ℤ)) ℤ) :
        MvPowerSeries (Sym2 (Fin d → ℤ)) ℤ) =
        ∑ A ∈ s, (f A : MvPowerSeries (Sym2 (Fin d → ℤ)) ℤ) :=
    fun s f ↦ map_sum MvPolynomial.coeToMvPowerSeries.ringHom f s
  have hcoe' : ∀ (s : Finset (Finset (Sym2 (Fin d → ℤ))))
      (f : Finset (Sym2 (Fin d → ℤ)) → MvPolynomial (Fin d) ℤ),
      ((∑ A ∈ s, f A : MvPolynomial (Fin d) ℤ) : MvPowerSeries (Fin d) ℤ) =
        ∑ A ∈ s, (f A : MvPowerSeries (Fin d) ℤ) :=
    fun s f ↦ map_sum MvPolynomial.coeToMvPowerSeries.ringHom f s
  rw [cubAA_N, hcoe, map_sum (MvPolynomial.rename cubAB_dir), hcoe', cubAC_dirSpec,
    ← MvPowerSeries.coe_substAlgHom ha, map_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [MvPowerSeries.coe_substAlgHom]
  exact cubAC_dirSpec_prod_X (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1)

/-- **Quotient form**: `C_G(S; t) · P_G(t) = N_G(S; t)` in `ℤ[[t]]`, i.e. `C_G(S; t)` is the
quotient of the directional source polynomial by the directional even-subgraph polynomial
(tex 134-147). -/
theorem cubAC_corrE_mul_P [NeZero d] (E : Finset (Sym2 (Fin d → ℤ))) (S : Finset (Fin d → ℤ)) :
    cubAC_corrE d E S *
        ((MvPolynomial.rename cubAB_dir (cubAA_P E) : MvPolynomial (Fin d) ℤ) :
          MvPowerSeries (Fin d) ℤ) =
      ((MvPolynomial.rename cubAB_dir (cubAA_N E S) : MvPolynomial (Fin d) ℤ) :
        MvPowerSeries (Fin d) ℤ) := by
  have ha := cubAA_hasSubst_restrict (R := ℤ) E
    (fun e ↦ (MvPowerSeries.X (cubAB_dir e) : MvPowerSeries (Fin d) ℤ))
    fun e ↦ MvPowerSeries.constantCoeff_X (cubAB_dir e)
  rw [← cubAA_N_empty, ← cubAC_dirSpec_N, ← cubAC_dirSpec_N, cubAC_corrE, cubAC_dirSpec,
    cubAC_dirSpec, cubAC_dirSpec, ← MvPowerSeries.coe_substAlgHom ha, ← map_mul,
    cubAA_N_empty, cubAA_C_mul_P]

end

end Ising3D
