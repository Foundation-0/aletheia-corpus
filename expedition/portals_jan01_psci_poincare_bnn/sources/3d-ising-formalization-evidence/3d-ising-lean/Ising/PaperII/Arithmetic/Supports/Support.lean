import Ising.PaperII.Arithmetic.Supports.Moebius

set_option autoImplicit false

/-!
# Paper II, stage P2J: Lemma `lem:support` with independent vertex fugacities

Source: `appendices/A-finite-lattice.tex`, l.46-109 and l.340-348, of the paper in
`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

`G` is a simple graph on a vertex type `W`, `Λ` a finite set of vertices, and the hypothesis
`hG : ∀ S, e_G(S) ≤ 3 |S|` says that the exponent `3|S| - e_G(S)` is the integer it is meant to
be. It holds for the nearest-neighbour graph of `ℤ³` (hence for every box) and of the torus
(`p2J_edgesIn_lat_le`, `p2J_edgesIn_torus_le`).

* `p2J_log_mul`: the formal logarithm of a product, over any `ℚ`-algebra of coefficients;
* `p2J_supportsum` (eq:supportsum), `p2J_disc` (eq:disc), `p2J_ord` (eq:ord), and
  `p2J_support`, the whole of `lem:support`;
* `p2J_coeff_spec_L`: `U_m(A) = [t^m] t ∂_t L_A(t, y)`;
* `p2J_H_graph`: `H_m[Q_G] = Σ_{A connected, 1 ≤ |A| ≤ m} U_m(A)`;
* `p2J_U_induced`: `U_m(A)` depends only on the graph induced on `A`;
* `p2J_edge`: the closed form of `L_{v,w}` for an edge.
-/

open Polynomial

namespace Ising3D

/-! ### Edges and weights -/

section weights

variable {W : Type*} [DecidableEq W]

/-- `e_G(S₁ ⊔ S₂) = e_G(S₁) + e_G(S₂)` when no edge joins the two parts. -/
theorem p2J_edgesIn_union (G : SimpleGraph W) [DecidableRel G.Adj] (S₁ S₂ : Finset W)
    (hd : Disjoint S₁ S₂) (hsep : ∀ a ∈ S₁, ∀ b ∈ S₂, ¬G.Adj a b) :
    p2B_edgesIn G (S₁ ∪ S₂) = p2B_edgesIn G S₁ + p2B_edgesIn G S₂ := by
  have hU : (S₁ ∪ S₂).sym2.filter (fun e ↦ e ∈ G.edgeSet) =
      S₁.sym2.filter (fun e ↦ e ∈ G.edgeSet) ∪ S₂.sym2.filter (fun e ↦ e ∈ G.edgeSet) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_union,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨⟨hu | hu, hv | hv⟩, h⟩
        · exact Or.inl ⟨⟨hu, hv⟩, h⟩
        · exact absurd h (hsep u hu v hv)
        · exact absurd h.symm (hsep v hv u hu)
        · exact Or.inr ⟨⟨hu, hv⟩, h⟩
      · rintro (⟨⟨hu, hv⟩, h⟩ | ⟨⟨hu, hv⟩, h⟩)
        · exact ⟨⟨Or.inl hu, Or.inl hv⟩, h⟩
        · exact ⟨⟨Or.inr hu, Or.inr hv⟩, h⟩
  have hdis : Disjoint (S₁.sym2.filter (fun e ↦ e ∈ G.edgeSet))
      (S₂.sym2.filter (fun e ↦ e ∈ G.edgeSet)) := by
    refine Finset.disjoint_left.2 fun e h₁ h₂ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff] at h₁ h₂
      exact Finset.disjoint_left.1 hd h₁.1.1 h₂.1.1
  rw [p2B_edgesIn, hU, Finset.card_union_of_disjoint hdis, p2B_edgesIn, p2B_edgesIn]

/-- A map that is injective on `S` and preserves and reflects adjacency on `S` preserves
`e(S)`. -/
theorem p2J_edgesIn_image {W' : Type*} [DecidableEq W'] (G : SimpleGraph W)
    [DecidableRel G.Adj] (G' : SimpleGraph W') [DecidableRel G'.Adj] (f : W → W')
    (S : Finset W) (hf : Set.InjOn f S)
    (hadj : ∀ u ∈ S, ∀ v ∈ S, G'.Adj (f u) (f v) ↔ G.Adj u v) :
    p2B_edgesIn G' (S.image f) = p2B_edgesIn G S := by
  symm
  refine Finset.card_bij (fun e _ ↦ Sym2.map f e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet,
        Sym2.map_mk] at he ⊢
      exact ⟨⟨Finset.mem_image_of_mem f he.1.1, Finset.mem_image_of_mem f he.1.2⟩,
        (hadj u he.1.1 v he.1.2).2 he.2⟩
  · intro e he e' he' h
    induction e using Sym2.ind with
    | _ u v =>
      induction e' using Sym2.ind with
      | _ u' v' =>
        simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff] at he he'
        simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hf he.1.1 he'.1.1 h1, hf he.1.2 he'.1.2 h2⟩
        · exact Or.inr ⟨hf he.1.1 he'.1.2 h1, hf he.1.2 he'.1.1 h2⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u' v' =>
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_image,
        SimpleGraph.mem_edgeSet] at he
      obtain ⟨⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, h⟩ := he
      refine ⟨s(u, v), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]
      exact ⟨⟨hu, hv⟩, (hadj u hu v hv).1 h⟩

/-- The empty set has weight one. -/
theorem p2J_gwt_empty (c : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj] :
    p2J_gwt c G ∅ = 1 := by
  simp [p2J_gwt, p2B_edgesIn]

/-- The weight is multiplicative over unions of two sets joined by no edge, provided
`e_G(S) ≤ c|S|` for all `S`. -/
theorem p2J_gwt_mul (c : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
    (hG : ∀ S : Finset W, p2B_edgesIn G S ≤ c * S.card) (S₁ S₂ : Finset W)
    (hd : Disjoint S₁ S₂) (hsep : ∀ a ∈ S₁, ∀ b ∈ S₂, ¬G.Adj a b) :
    p2J_gwt c G (S₁ ∪ S₂) = p2J_gwt c G S₁ * p2J_gwt c G S₂ := by
  have h₁ := hG S₁
  have h₂ := hG S₂
  rw [p2J_gwt, p2J_gwt, p2J_gwt, ← pow_add, p2J_edgesIn_union G S₁ S₂ hd hsep,
    Finset.card_union_of_disjoint hd]
  congr 1
  rw [mul_add]
  omega

/-- A map that is injective on `S` and preserves and reflects adjacency on `S` preserves the
weight. -/
theorem p2J_gwt_image (c : ℕ) {W' : Type*} [DecidableEq W'] (G : SimpleGraph W)
    [DecidableRel G.Adj] (G' : SimpleGraph W') [DecidableRel G'.Adj] (f : W → W')
    (S : Finset W) (hf : Set.InjOn f S)
    (hadj : ∀ u ∈ S, ∀ v ∈ S, G'.Adj (f u) (f v) ↔ G.Adj u v) :
    p2J_gwt c G' (S.image f) = p2J_gwt c G S := by
  rw [p2J_gwt, p2J_gwt, p2J_edgesIn_image G G' f S hf hadj, Finset.card_image_of_injOn hf]

/-- **"`U_m(A)` depends only on the graph induced on `A`."** If the graph induced by `G` on `A`
and the graph induced by `G'` on `A'` are isomorphic, then `U_m(A) = U_m(A')`. -/
theorem p2J_U_induced (c : ℕ) {W' : Type*} [DecidableEq W'] (G : SimpleGraph W)
    [DecidableRel G.Adj] (G' : SimpleGraph W') [DecidableRel G'.Adj] (A : Finset W)
    (A' : Finset W') (e : G.induce (A : Set W) ≃g G'.induce (A' : Set W')) (m : ℕ) :
    p2J_U (p2J_gwt c G') m A' = p2J_U (p2J_gwt c G) m A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · have hA' : A' = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨a', ha'⟩
      exact Finset.notMem_empty _ (e.symm ⟨a', ha'⟩).2
    rw [hA', p2J_U_empty _ (p2J_gwt_empty c G'), p2J_U_empty _ (p2J_gwt_empty c G)]
  set f : W → W' := fun v ↦ if h : v ∈ (A : Set W) then (e ⟨v, h⟩).1 else (e ⟨a, ha⟩).1 with hfdef
  have hf : ∀ v (h : v ∈ A), f v = (e ⟨v, h⟩).1 := fun v h ↦ by
    simp [hfdef, h]
  have hinj : Set.InjOn f A := by
    intro u hu v hv huv
    rw [hf u hu, hf v hv] at huv
    exact congrArg Subtype.val (e.injective (Subtype.ext huv))
  have himg : A.image f = A' := by
    ext w
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hf v hv]
      exact (e ⟨v, hv⟩).2
    · intro hw
      refine ⟨(e.symm ⟨w, hw⟩).1, (e.symm ⟨w, hw⟩).2, ?_⟩
      rw [hf _ (e.symm ⟨w, hw⟩).2]
      simp
  have hadj : ∀ u ∈ A, ∀ v ∈ A, G'.Adj (f u) (f v) ↔ G.Adj u v := by
    intro u hu v hv
    rw [hf u hu, hf v hv]
    exact e.map_adj_iff (v := ⟨u, hu⟩) (w := ⟨v, hv⟩)
  rw [← himg]
  exact p2J_U_image _ _ f A hinj (fun S hS ↦ p2J_gwt_image c G G' f S
    (hinj.mono (Finset.coe_subset.2 hS)) fun u hu v hv ↦ hadj u (hS hu) v (hS hv)) m

open Classical in
/-- **`H_m[Q_G](y) = Σ_{A ⊆ Λ connected, 1 ≤ |A| ≤ m} U_m(A)`** (display after `lem:support`),
for the weight `y^{c|S| - e_G(S)}` of a graph (`c = 3` in the paper) and a finite vertex set
`Λ`. -/
theorem p2J_H_graph (c : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj]
    (hG : ∀ S : Finset W, p2B_edgesIn G S ≤ c * S.card) (m : ℕ) (Λ : Finset W) :
    p2B_H (exAH_gen (p2J_gwt c G) Λ) m =
      ∑ A ∈ Λ.powerset.filter (fun A ↦ p2J_conn G A ∧ 1 ≤ A.card ∧ A.card ≤ m),
        p2J_U (p2J_gwt c G) m A :=
  p2J_H_eq_sum_conn G (p2J_gwt c G) (p2J_gwt_empty c G) (p2J_gwt_mul c G hG) m Λ

end weights

/-! ### The formal logarithm over a `ℚ`-algebra -/

/-- The exponential series over a `ℚ`-algebra is exponential. -/
theorem p2J_isExponential_exp (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.IsExponential (PowerSeries.exp A) := by
  have h := (PowerSeries.isExponential_iff.1 isExponential_exp).1
  rw [PowerSeries.isExponential_iff]
  refine ⟨fun p q ↦ ?_, PowerSeries.constantCoeff_exp⟩
  have h1 := congrArg (algebraMap ℚ A) (h p q)
  simpa only [PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, map_mul,
    map_natCast] using h1

/-- `exp (a + b) = exp a * exp b` for multivariate power series without constant term over a
`ℚ`-algebra. -/
theorem p2J_exp_add {σ A : Type*} [CommRing A] [Algebra ℚ A] {a b : MvPowerSeries σ A}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    (PowerSeries.exp A).subst (a + b) =
      (PowerSeries.exp A).subst a * (PowerSeries.exp A).subst b := by
  have hab : MvPowerSeries.HasSubst ![a, b] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (Fin.forall_fin_two.mpr ⟨ha, hb⟩)
  have h := congrArg (MvPowerSeries.subst ![a, b]) (p2J_isExponential_exp A).subst_add_eq_mul
  rw [MvPowerSeries.subst_mul hab] at h
  simp only [PowerSeries.subst] at h
  rw [MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)).const hab,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X 0).const hab,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X 1).const hab] at h
  simpa [PowerSeries.subst, MvPowerSeries.subst_add hab, MvPowerSeries.subst_X hab] using h

/-- `exp (log f) = f` for a multivariate power series with constant term one over a
`ℚ`-algebra. -/
theorem p2J_exp_log {σ A : Type*} [CommRing A] [Algebra ℚ A] {f : MvPowerSeries σ A}
    (hf : MvPowerSeries.constantCoeff f = 1) :
    (PowerSeries.exp A).subst ((PowerSeries.log A).subst (f - 1)) = f := by
  have h1 : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hf])
  rw [← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log h1,
    PowerSeries.subst_exp_log, ← PowerSeries.coe_substAlgHom h1, map_add, map_one,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X h1, add_sub_cancel]

/-- `log (exp c) = c` for a multivariate power series without constant term over a
`ℚ`-algebra. -/
theorem p2J_log_exp {σ A : Type*} [CommRing A] [Algebra ℚ A] {c : MvPowerSeries σ A}
    (hc : MvPowerSeries.constantCoeff c = 0) :
    (PowerSeries.log A).subst ((PowerSeries.exp A).subst c - 1) = c := by
  have h1 : PowerSeries.HasSubst c := PowerSeries.HasSubst.of_constantCoeff_zero hc
  have h2 : (PowerSeries.exp A).subst c - 1 = (PowerSeries.exp A - 1).subst c := by
    rw [← PowerSeries.coe_substAlgHom h1, map_sub, map_one]
  rw [h2, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one h1,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X h1]

/-- `log (f g) = log f + log g` for multivariate power series with constant term one over any
commutative `ℚ`-algebra. -/
theorem p2J_log_mul {σ A : Type*} [CommRing A] [Algebra ℚ A] (f g : MvPowerSeries σ A)
    (hf : MvPowerSeries.constantCoeff f = 1) (hg : MvPowerSeries.constantCoeff g = 1) :
    (PowerSeries.log A).subst (f * g - 1) =
      (PowerSeries.log A).subst (f - 1) + (PowerSeries.log A).subst (g - 1) := by
  have hf1 : MvPowerSeries.constantCoeff (f - 1) = 0 := by simp [hf]
  have hg1 : MvPowerSeries.constantCoeff (g - 1) = 0 := by simp [hg]
  have ha : MvPowerSeries.constantCoeff ((PowerSeries.log A).subst (f - 1)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hf1 _ PowerSeries.constantCoeff_log
  have hb : MvPowerSeries.constantCoeff ((PowerSeries.log A).subst (g - 1)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hg1 _ PowerSeries.constantCoeff_log
  conv_lhs =>
    rw [← p2J_exp_log hf, ← p2J_exp_log hg, ← p2J_exp_add ha hb]
  exact p2J_log_exp (by simp [ha, hb])

/-! ### Lemma `lem:support` -/

section support

variable {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- The polynomial `Q_D(𝐭, y)` is the sum of the weights with vertex fugacities. -/
theorem p2J_QD_eq (D : Finset W) :
    p2B_QD G D = ∑ S ∈ D.powerset, p2J_mvWt (p2J_wt G) S := rfl

/-- `Q_D(𝐭, y)` has constant term one. -/
theorem p2J_QDser_constantCoeff (D : Finset W) :
    MvPowerSeries.constantCoeff (p2J_QDser G D) = 1 := by
  rw [p2J_QDser, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    p2J_QD_eq, map_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single ∅]
  · simp [p2J_mvWt, p2J_gwt_empty]
  · intro S _ hS
    obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.1 hS
    rw [← MvPolynomial.constantCoeff_eq, p2J_mvWt, map_mul, map_mul, map_prod, map_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hv (by simp))
  · exact fun h ↦ absurd (Finset.empty_mem_powerset D) h

/-- `log Q_∅ = 0`. -/
theorem p2J_logQ_empty : p2J_logQ G ∅ = 0 := by
  have h1 : MvPowerSeries.constantCoeff (1 : MvPowerSeries W ℚ[X]) = 1 := map_one _
  have h := p2J_log_mul (1 : MvPowerSeries W ℚ[X]) 1 h1 h1
  rw [mul_one, left_eq_add] at h
  rw [p2J_logQ, p2J_QDser, p2B_QD_empty, map_one, MvPolynomial.coe_one]
  exact h

/-- **`log Q_{A₁ ⊔ A₂} = log Q_{A₁} + log Q_{A₂}`** when no edge joins the two parts (proof of
`lem:support`: "`Q_A = Q_{A₁} Q_{A₂}`; its logarithm has no monomial involving both parts"; the
second half is stated in `p2X_log_no_mixed_monomial`). -/
theorem p2J_logQ_union (hG : ∀ S : Finset W, p2B_edgesIn G S ≤ 3 * S.card) {D₁ D₂ : Finset W}
    (hd : Disjoint D₁ D₂) (hsep : ∀ a ∈ D₁, ∀ b ∈ D₂, ¬G.Adj a b) :
    p2J_logQ G (D₁ ∪ D₂) = p2J_logQ G D₁ + p2J_logQ G D₂ := by
  have hQ : p2B_QD G (D₁ ∪ D₂) = p2B_QD G D₁ * p2B_QD G D₂ := by
    rw [p2J_QD_eq, p2J_QD_eq, p2J_QD_eq, sum_powerset_union_eq_sum_product D₁ D₂ hd,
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
  rw [p2J_logQ, p2J_logQ, p2J_logQ, p2J_QDser, hQ, map_mul, MvPolynomial.coe_mul]
  exact p2J_log_mul _ _ (p2J_QDser_constantCoeff G D₁) (p2J_QDser_constantCoeff G D₂)

/-- **(eq:supportsum).** `log Q_G(𝐭, y) = Σ_{A ⊆ Λ} L_A(𝐭, y)`, with independent vertex
fugacities, for any finite vertex set `Λ` of any graph. -/
theorem p2J_supportsum (Λ : Finset W) :
    p2J_logQ G Λ = ∑ A ∈ Λ.powerset, p2J_L G A :=
  (p2J_moebius (p2J_logQ G) Λ).symm

/-- **(eq:disc).** `L_A = 0` if `A` is not connected, with independent vertex fugacities. -/
theorem p2J_disc (hG : ∀ S : Finset W, p2B_edgesIn G S ≤ 3 * S.card) (A : Finset W)
    (hA : ¬p2J_conn G A) : p2J_L G A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · rw [p2J_L, Finset.powerset_empty, Finset.sum_singleton, p2J_logQ_empty, smul_zero]
  obtain ⟨T₁, T₂, h₁, h₂, hd, rfl, hsep⟩ := p2J_not_conn_split G A hne hA
  exact p2J_moebius_union (p2J_logQ G) T₁ T₂ h₁ h₂ hd fun D₁ hD₁ D₂ hD₂ ↦
    p2J_logQ_union G hG ((hd.mono_left hD₁).mono_right hD₂)
      fun a ha b hb ↦ hsep a (hD₁ ha) b (hD₂ hb)

/-- The specialization `t_v = t` for `v ∈ Λ`, `t_v = 0` for `v ∉ Λ` is an admissible
substitution. -/
theorem p2J_spec_hasSubst (Λ : Finset W) :
    MvPowerSeries.HasSubst
      (fun v ↦ if v ∈ Λ then (PowerSeries.X : PowerSeries ℚ[X]) else 0) where
  const_coeff v := by
    refine ⟨1, ?_⟩
    rw [pow_one]
    split_ifs
    · exact PowerSeries.constantCoeff_X
    · exact map_zero _
  coeff_zero e := by
    refine Λ.finite_toSet.subset fun v hv ↦ ?_
    by_contra h
    rw [Finset.mem_coe] at h
    apply hv
    simp [h]

/-- The specialization of `Q_D(𝐭, y)` at `t_v = t` is `Q_D(t, y)`, for `D ⊆ Λ`. -/
theorem p2J_spec_QDser (Λ D : Finset W) (hD : D ⊆ Λ) :
    p2J_spec Λ (p2J_QDser G D) =
      (((exAH_gen (p2J_wt G) D).map (mapRingHom (Int.castRingHom ℚ)) : (ℚ[X])[X]) :
        PowerSeries ℚ[X]) := by
  have h0 : p2J_spec Λ (p2J_QDser G D) = MvPolynomial.eval₂ PowerSeries.C
      (fun v ↦ if v ∈ Λ then (PowerSeries.X : PowerSeries ℚ[X]) else 0)
      (MvPolynomial.map (mapRingHom (Int.castRingHom ℚ)) (p2B_QD G D)) :=
    MvPowerSeries.subst_coe _
  rw [h0, p2J_QD_eq, map_sum, MvPolynomial.eval₂_sum, exAH_gen,
    Polynomial.map_sum, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSΛ := (Finset.mem_powerset.1 hS).trans hD
  have h1 : ∀ v ∈ S, (if v ∈ Λ then (PowerSeries.X : PowerSeries ℚ[X]) else 0) =
      PowerSeries.X := fun v hv ↦ by simp [hSΛ hv]
  rw [p2J_mvWt, map_mul, map_prod, MvPolynomial.map_C]
  simp only [MvPolynomial.map_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_prod,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [Finset.prod_congr rfl h1, Finset.prod_const, Polynomial.map_monomial,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial]
  have h2 : ∀ (c : ℚ[X]) (n : ℕ), PowerSeries.C c * PowerSeries.X ^ n =
      PowerSeries.monomial n c := fun c n ↦ by
    ext k
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_monomial]
    split_ifs <;> simp
  exact h2 _ _

/-- The specialization of `L_A` is the Möbius transform of the logarithms of the one-variable
polynomials: `L_A(t, y) = Σ_{D ⊆ A} (-1)^{|A| - |D|} log Q_D(t, y)`. -/
theorem p2J_spec_L (Λ A : Finset W) (hA : A ⊆ Λ) :
    p2J_spec Λ (p2J_L G A) = ∑ D ∈ A.powerset, (-1 : ℤ) ^ (A \ D).card •
      PowerSeries.logOf (((exAH_gen (p2J_wt G) D).map (mapRingHom (Int.castRingHom ℚ)) :
        (ℚ[X])[X]) : PowerSeries ℚ[X]) := by
  have ha := p2J_spec_hasSubst Λ
  have hlog : ∀ D ∈ A.powerset, p2J_spec Λ (p2J_logQ G D) =
      PowerSeries.logOf (((exAH_gen (p2J_wt G) D).map (mapRingHom (Int.castRingHom ℚ)) :
        (ℚ[X])[X]) : PowerSeries ℚ[X]) := by
    intro D hD
    have hDΛ := (Finset.mem_powerset.1 hD).trans hA
    have h1 : PowerSeries.HasSubst (p2J_QDser G D - 1) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by
        rw [map_sub, p2J_QDser_constantCoeff, map_one, sub_self])
    rw [p2J_logQ, PowerSeries.logOf_eq, ← p2J_spec_QDser G Λ D hDΛ]
    simp only [p2J_spec, PowerSeries.subst]
    rw [MvPowerSeries.subst_comp_subst_apply h1.const ha]
    congr 1
    funext _
    rw [← MvPowerSeries.coe_substAlgHom ha, map_sub, map_one]
  have hsub : ∀ f, p2J_spec Λ f = MvPowerSeries.substAlgHom ha f := fun f ↦ by
    rw [p2J_spec, MvPowerSeries.coe_substAlgHom]
  rw [hsub, p2J_L, map_sum]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  rw [map_zsmul, ← hsub, hlog D hD]

/-- **`U_m(A) = [t^m] t ∂_t L_A(t, y)`** (display after `lem:support`): `m` times the
coefficient of `t^m` of `L_A(t, y)` is `Σ_{D ⊆ A} (-1)^{|A| - |D|} H_m[Q_D](y)`. -/
theorem p2J_coeff_spec_L (Λ A : Finset W) (hA : A ⊆ Λ) (m : ℕ) :
    (m : ℚ) • PowerSeries.coeff m (p2J_spec Λ (p2J_L G A)) =
      (p2J_U (p2J_wt G) m A).map (Int.castRingHom ℚ) := by
  have hg : ∀ D : Finset W, (exAH_gen (p2J_wt G) D).coeff 0 = 1 := fun D ↦ by
    rw [exAH_gen_coeff_zero, p2J_wt, p2J_gwt_empty]
  rw [p2J_spec_L G Λ A hA, map_sum, Finset.smul_sum, p2J_U, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  have h0 : ((exAH_gen (p2J_wt G) D).map (mapRingHom (Int.castRingHom ℚ))).coeff 0 = 1 := by
    rw [coeff_map, hg D, map_one]
  rw [map_zsmul, smul_comm, p2B_coeff_log _ h0 m, p2B_H_map _ _ (hg D), coe_mapRingHom]
  exact (map_zsmul (mapRingHom (Int.castRingHom ℚ)) _ _).symm

/-- **(eq:ord).** `ord_t L_A(t, y) ≥ |A|`; the order of the zero series is `+∞`. -/
theorem p2J_ord (Λ A : Finset W) (hA : A ⊆ Λ) :
    (A.card : ℕ∞) ≤ (p2J_spec Λ (p2J_L G A)).order := by
  refine PowerSeries.nat_le_order _ _ fun m hm ↦ ?_
  have h := p2J_coeff_spec_L G Λ A hA m
  rw [p2J_U_eq_zero_of_card _ (p2J_gwt_empty 3 G) m A hm, Polynomial.map_zero] at h
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [p2J_spec_L G Λ A hA, map_sum]
    refine Finset.sum_eq_zero fun D _ ↦ ?_
    rw [map_zsmul, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf,
      smul_zero]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_map,
      exAH_gen_coeff_zero, p2J_wt, p2J_gwt_empty, map_one]
  · exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hm0.ne')

/-- **Lemma `lem:support` (Exact support).** For a finite vertex set `Λ` of a graph `G` with
`e_G(S) ≤ 3|S|`: `log Q_G(𝐭, y) = Σ_{A ⊆ Λ} L_A(𝐭, y)`; `L_A = 0` if `A` is disconnected;
`ord_t L_A(t, y) ≥ |A|`. -/
theorem p2J_support (hG : ∀ S : Finset W, p2B_edgesIn G S ≤ 3 * S.card) (Λ : Finset W) :
    p2J_logQ G Λ = ∑ A ∈ Λ.powerset, p2J_L G A ∧
      (∀ A ⊆ Λ, ¬p2J_conn G A → p2J_L G A = 0) ∧
      ∀ A ⊆ Λ, (A.card : ℕ∞) ≤ (p2J_spec Λ (p2J_L G A)).order :=
  ⟨p2J_supportsum G Λ, fun A _ h ↦ p2J_disc G hG A h, fun A hA ↦ p2J_ord G Λ A hA⟩

/-- **The support contribution of an edge** (Appendix A.3). For an edge `{v, w}`,
`L_{v,w} = log(1 + t_v t_w y⁵(1 - y)/((1 + t_v y³)(1 + t_w y³)))`; the quotient is taken in the
ring of power series in the fugacities, where the denominator has constant term one. -/
theorem p2J_edge (v w : W) (h : G.Adj v w) :
    p2J_L G {v, w} = (PowerSeries.log ℚ[X]).subst
      (MvPowerSeries.X v * MvPowerSeries.X w * MvPowerSeries.C ((X : ℚ[X]) ^ 5 * (1 - X)) *
        MvPowerSeries.invOfUnit
          ((1 + MvPowerSeries.X v * MvPowerSeries.C ((X : ℚ[X]) ^ 3)) *
            (1 + MvPowerSeries.X w * MvPowerSeries.C ((X : ℚ[X]) ^ 3))) 1) := by
  have hvw : v ≠ w := h.ne
  set P : W → MvPowerSeries W ℚ[X] :=
    fun u ↦ 1 + MvPowerSeries.X u * MvPowerSeries.C ((X : ℚ[X]) ^ 3) with hP
  set x : MvPowerSeries W ℚ[X] := MvPowerSeries.X v * MvPowerSeries.X w *
    MvPowerSeries.C ((X : ℚ[X]) ^ 5 * (1 - X)) with hx
  have hP1 : ∀ u, MvPowerSeries.constantCoeff (P u) = 1 := fun u ↦ by simp [hP]
  have hPP : MvPowerSeries.constantCoeff (P v * P w) = 1 := by rw [map_mul, hP1, hP1, one_mul]
  have hinv : P v * P w * MvPowerSeries.invOfUnit (P v * P w) 1 = 1 :=
    MvPowerSeries.mul_invOfUnit _ _ (by rw [hPP]; rfl)
  have e1 : ∀ u : W, p2B_edgesIn G {u} = 0 := fun u ↦ by simp [p2B_edgesIn]
  have e2 : p2B_edgesIn G {v, w} = 1 := by
    have hs : ({v, w} : Finset W).sym2.filter (fun e ↦ e ∈ G.edgeSet) = {s(v, w)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_insert,
          Finset.mem_singleton, SimpleGraph.mem_edgeSet, Sym2.eq_iff]
        constructor
        · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, hab⟩
          · exact absurd hab (G.loopless.irrefl _)
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd hab (G.loopless.irrefl _)
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨Or.inl rfl, Or.inr rfl⟩, h⟩
          · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, h.symm⟩
    rw [p2B_edgesIn, hs, Finset.card_singleton]
  have hps : ∀ {M : Type _} [AddCommMonoid M] (u : W) (f : Finset W → M),
      ∑ D ∈ ({u} : Finset W).powerset, f D = f ∅ + f {u} := by
    intro M _ u f
    rw [← insert_empty_eq, Finset.sum_powerset_insert (Finset.notMem_empty u)]
    simp
  have hpow : ∀ f : Finset W → MvPowerSeries W ℚ[X], ∑ D ∈ ({v, w} : Finset W).powerset, f D =
      f ∅ + f {w} + (f {v} + f {v, w}) := by
    intro f
    rw [Finset.sum_powerset_insert (by simpa using hvw), hps, hps, insert_empty_eq]
  have hsing : ∀ u : W, p2J_QDser G {u} = P u := by
    intro u
    rw [p2J_QDser, p2J_QD_eq, hps]
    simp only [p2J_mvWt, p2J_wt, p2J_gwt, e1, hP]
    simp [p2B_edgesIn, mul_comm]
  have hpair : p2J_QDser G {v, w} =
      P v * P w * (1 + x * MvPowerSeries.invOfUnit (P v * P w) 1) := by
    have h1 : P v * P w * (1 + x * MvPowerSeries.invOfUnit (P v * P w) 1) = P v * P w + x := by
      linear_combination x * hinv
    have h2 : p2B_QD G {v, w} = 1 + MvPolynomial.C (X ^ 3) * MvPolynomial.X w +
        (MvPolynomial.C (X ^ 3) * MvPolynomial.X v +
          MvPolynomial.C (X ^ 5) * (MvPolynomial.X v * MvPolynomial.X w)) := by
      rw [p2J_QD_eq, Finset.sum_powerset_insert (by simpa using hvw), hps, hps, insert_empty_eq]
      simp only [p2J_mvWt, p2J_wt, p2J_gwt, e1, e2, Finset.card_singleton,
        Finset.card_pair hvw, Finset.prod_singleton, Finset.prod_pair hvw]
      simp [p2B_edgesIn]
    rw [h1, p2J_QDser, h2]
    simp only [hP, hx, map_add, map_mul, map_one, MvPolynomial.map_C, MvPolynomial.map_X,
      MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_one, MvPolynomial.coe_C,
      MvPolynomial.coe_X, coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X, map_sub]
    simp only [map_pow]
    ring
  have hlogs : ∀ u, p2J_logQ G {u} = (PowerSeries.log ℚ[X]).subst (P u - 1) := fun u ↦ by
    rw [p2J_logQ, hsing]
  have hlog : p2J_logQ G {v, w} = (PowerSeries.log ℚ[X]).subst (P v - 1) +
      (PowerSeries.log ℚ[X]).subst (P w - 1) +
        (PowerSeries.log ℚ[X]).subst (x * MvPowerSeries.invOfUnit (P v * P w) 1) := by
    rw [p2J_logQ, hpair, p2J_log_mul _ _ hPP (by simp [hx]), p2J_log_mul _ _ (hP1 v) (hP1 w),
      add_sub_cancel_left 1 (x * MvPowerSeries.invOfUnit (P v * P w) 1)]
  have c1 : (({v, w} : Finset W) \ {w}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (by simp), Finset.card_pair hvw, Finset.card_singleton]
  have c2 : (({v, w} : Finset W) \ {v}).card = 1 := by
    rw [Finset.card_sdiff_of_subset (by simp), Finset.card_pair hvw, Finset.card_singleton]
  rw [p2J_L, hpow, p2J_logQ_empty, c1, c2, hlogs, hlogs, hlog, Finset.sdiff_self,
    Finset.card_empty]
  simp only [smul_zero, pow_one, pow_zero, neg_smul, one_smul]
  abel

end support

end Ising3D
