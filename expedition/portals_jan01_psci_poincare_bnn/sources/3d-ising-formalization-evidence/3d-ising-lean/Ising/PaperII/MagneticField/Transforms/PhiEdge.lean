import Ising.PaperII.MagneticField.Transforms.PhiDefs
import Ising.PaperII.Cubic.FiniteGraphs.Log
import Ising.PaperII.Cubic.FiniteGraphs.Formal

/-!
# Stage ExAI (first part): the field polynomial with independent edge activities

`cubic_ising_onsager.tex`, appendix "Locality and the high-temperature domain" (tex l.4000,
inventory J116): "Give the physical edges independent activities in `field:source-poly`.
Restriction to a disconnected edge support factors the polynomial over its connected components,
because the odd-boundary sizes add. Thus logarithmic monomials have connected support."

For a finite graph with edge set `E : Finset (Sym2 V)` the polynomial is
`exAI_edgeP E = ∑_{A ⊆ E} (∏_{e ∈ A} x_e) q^{|∂A|/2}` (variables `some e` and `none`), its
logarithm is `exAI_edgeLog E`, and `exAI_edgeLam μ k` is the coefficient of `x^μ q^k` of the
logarithm for the support graph of `μ`.

* `exAI_mon_some`, `exAI_mon_none`, `exAI_mon_some_none`, `exAI_degree_mon`: the monomials
  `x^μ q^k`;
* `exAI_trunc_edgeP`, `exAI_trunc_edgeLog`: setting the activities outside `F` to zero gives the
  polynomial and the logarithm of the subgraph `E ∩ F`;
* `exAI_coeff_edgeLog`: the coefficient of `x^μ q^k` in the logarithm is the same for every
  finite graph containing the support of `μ`;
* `exAI_edgeP_union`, `exAI_edgeLog_union`: for loop-free vertex-disjoint edge sets the
  polynomial factorises and the logarithm is additive (the odd-boundary sizes add);
* `exAI_isConn_of_edgeLam_ne_zero`: logarithmic monomials have connected support.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### The monomials `x^μ q^k` -/

omit [DecidableEq V] in
/-- The exponent of `x_e` in `x^μ q^k` is `μ_e`. -/
theorem exAI_mon_some (μ : Sym2 V →₀ ℕ) (k : ℕ) (e : Sym2 V) :
    exAI_mon μ k (some e) = μ e := by
  rw [exAI_mon, Finsupp.add_apply,
    Finsupp.mapDomain_apply_of_injective (Option.some_injective (Sym2 V)) μ e,
    Finsupp.single_apply]
  simp

omit [DecidableEq V] in
/-- The exponent of `q` in `x^μ q^k` is `k`. -/
theorem exAI_mon_none (μ : Sym2 V →₀ ℕ) (k : ℕ) : exAI_mon μ k none = k := by
  rw [exAI_mon, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.single_eq_same, zero_add]

omit [DecidableEq V] in
/-- Every exponent on the variables `x_e`, `q` is of the form `x^μ q^k`. -/
theorem exAI_mon_some_none (n : Option (Sym2 V) →₀ ℕ) : exAI_mon n.some (n none) = n := by
  ext s
  cases s with
  | none => rw [exAI_mon_none]
  | some e => rw [exAI_mon_some, Finsupp.some_apply]

omit [DecidableEq V] in
/-- The edge part of `x^μ q^k` is `μ`. -/
theorem exAI_some_mon (μ : Sym2 V →₀ ℕ) (k : ℕ) : (exAI_mon μ k).some = μ := by
  ext e
  rw [Finsupp.some_apply, exAI_mon_some]

omit [DecidableEq V] in
/-- The total degree of `x^μ q^k` is `|μ| + k`. -/
theorem exAI_degree_mon (μ : Sym2 V →₀ ℕ) (k : ℕ) :
    (exAI_mon μ k).degree = μ.degree + k := by
  rw [exAI_mon, map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]

omit [DecidableEq V] in
/-- The variables of `x^μ q^k` lie in `F ∪ {q}` iff the support of `μ` lies in `F`. -/
theorem exAI_support_mon_subset (μ : Sym2 V →₀ ℕ) (k : ℕ) (F : Finset (Sym2 V)) :
    (exAI_mon μ k).support ⊆ Finset.insertNone F ↔ μ.support ⊆ F := by
  constructor
  · intro h e he
    have h1 : some e ∈ (exAI_mon μ k).support := by
      rw [Finsupp.mem_support_iff, exAI_mon_some]
      exact Finsupp.mem_support_iff.1 he
    exact Finset.some_mem_insertNone.1 (h h1)
  · intro h s hs
    cases s with
    | none => exact Finset.none_mem_insertNone
    | some e =>
      rw [Finsupp.mem_support_iff, exAI_mon_some] at hs
      exact Finset.some_mem_insertNone.2 (h (Finsupp.mem_support_iff.2 hs))

/-! ### Constant term and truncation -/

/-- The polynomial `exAI_edgeP E` has constant term `1`: only `A = ∅` contributes. -/
theorem exAI_constantCoeff_edgeP (E : Finset (Sym2 V)) :
    MvPolynomial.constantCoeff (exAI_edgeP E) = 1 := by
  rw [exAI_edgeP, map_sum, Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset E)]
  · simp [cubAA_bdry_empty]
  · intro A _ hA
    obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.1 hA
    rw [map_mul, map_prod, Finset.prod_eq_zero he (by simp), zero_mul]

/-- The constant coefficient of `exAI_edgeP E` over `ℚ`, viewed as a power series, is `1`. -/
theorem exAI_constantCoeff_coe_edgeP (E : Finset (Sym2 V)) :
    MvPowerSeries.constantCoeff ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_edgeP E) :
      MvPowerSeries (Option (Sym2 V)) ℚ)) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_map, exAI_constantCoeff_edgeP,
    map_one]

/-- The polynomial over `ℚ` as a power series: the sum of the monomials
`(∏_{e ∈ A} x_e) q^{|∂A|/2}`. -/
theorem exAI_coe_map_edgeP (E : Finset (Sym2 V)) :
    ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_edgeP E) : MvPolynomial (Option (Sym2 V)) ℚ) :
      MvPowerSeries (Option (Sym2 V)) ℚ) =
    ∑ A ∈ E.powerset, (∏ e ∈ A, (MvPowerSeries.X (some e) : MvPowerSeries (Option (Sym2 V)) ℚ)) *
      MvPowerSeries.X none ^ ((cubAA_bdry A).card / 2) := by
  rw [exAI_edgeP, map_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [map_mul, map_prod, map_pow, map_mul, map_prod, map_pow]
  simp only [MvPolynomial.map_X, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X]

/-- Setting the activities of the edges outside `F` to zero maps the polynomial of `E` to the
polynomial of the subgraph `E ∩ F`. -/
theorem exAI_trunc_edgeP (F E : Finset (Sym2 V)) :
    cubAA_trunc (Finset.insertNone F)
      ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_edgeP E) : MvPolynomial (Option (Sym2 V)) ℚ) :
        MvPowerSeries (Option (Sym2 V)) ℚ) =
    ((MvPolynomial.map (Int.castRingHom ℚ) (exAI_edgeP (E.filter (· ∈ F))) :
      MvPolynomial (Option (Sym2 V)) ℚ) : MvPowerSeries (Option (Sym2 V)) ℚ) := by
  rw [exAI_coe_map_edgeP, exAI_coe_map_edgeP, map_sum]
  have hterm : ∀ A : Finset (Sym2 V), cubAA_trunc (Finset.insertNone F)
      ((∏ e ∈ A, (MvPowerSeries.X (some e) : MvPowerSeries (Option (Sym2 V)) ℚ)) *
        MvPowerSeries.X none ^ ((cubAA_bdry A).card / 2)) =
      if A ⊆ F then (∏ e ∈ A, (MvPowerSeries.X (some e) : MvPowerSeries (Option (Sym2 V)) ℚ)) *
        MvPowerSeries.X none ^ ((cubAA_bdry A).card / 2) else 0 := by
    intro A
    rw [map_mul, map_prod, map_pow]
    simp only [cubAA_trunc_X, Finset.some_mem_insertNone, Finset.none_mem_insertNone,
      ↓reduceIte]
    rw [Finset.prod_ite_zero]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (fun e he ↦ h1 e he) h2
    · exact absurd (fun e he ↦ h2 he) h1
    · rw [zero_mul]
  simp only [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext A
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  exact ⟨fun h e he ↦ ⟨h.1 he, h.2 he⟩, fun h ↦ ⟨fun e he ↦ (h he).1, fun e he ↦ (h he).2⟩⟩

/-- Setting the activities of the edges outside `F` to zero maps the logarithm of `E` to the
logarithm of the subgraph `E ∩ F`. -/
theorem exAI_trunc_edgeLog (F E : Finset (Sym2 V)) :
    cubAA_trunc (Finset.insertNone F) (exAI_edgeLog E) = exAI_edgeLog (E.filter (· ∈ F)) := by
  rw [exAI_edgeLog, cubAA_trunc_subst _ _
    (by rw [map_sub, map_one, exAI_constantCoeff_coe_edgeP, sub_self]),
    map_sub, map_one, exAI_trunc_edgeP, exAI_edgeLog]

/-- Independence of the containing graph: for every finite graph `E` containing the support of
`μ`, the coefficient of `x^μ q^k` in the logarithm of `exAI_edgeP E` is `exAI_edgeLam μ k`. -/
theorem exAI_coeff_edgeLog {E : Finset (Sym2 V)} {μ : Sym2 V →₀ ℕ} (hμ : μ.support ⊆ E)
    (k : ℕ) : MvPowerSeries.coeff (exAI_mon μ k) (exAI_edgeLog E) = exAI_edgeLam μ k := by
  have h := congrArg (MvPowerSeries.coeff (exAI_mon μ k)) (exAI_trunc_edgeLog μ.support E)
  simp only [cubAA_coeff_trunc, (exAI_support_mon_subset μ k μ.support).2 subset_rfl,
    ↓reduceIte] at h
  rw [h, exAI_edgeLam]
  congr 2
  ext e
  simp only [Finset.mem_filter]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hμ h', h'⟩⟩

/-- The logarithm of `exAI_edgeP E` involves only the activities of the edges of `E` (and
`q`). -/
theorem exAI_support_of_coeff_edgeLog_ne_zero {E : Finset (Sym2 V)}
    {n : Option (Sym2 V) →₀ ℕ} (hn : MvPowerSeries.coeff n (exAI_edgeLog E) ≠ 0) :
    n.support ⊆ Finset.insertNone E := by
  have h : cubAA_trunc (Finset.insertNone E) (exAI_edgeLog E) = exAI_edgeLog E := by
    rw [exAI_trunc_edgeLog, Finset.filter_true_of_mem fun _ h ↦ h]
  rw [← h, cubAA_coeff_trunc] at hn
  by_contra h'
  exact hn (by simp only [h', ↓reduceIte])

/-! ### Factorisation over vertex-disjoint edge sets -/

/-- **Factorisation** (tex l.4000): for two loop-free edge sets without a common vertex the
polynomial factorises, `P_{F₁ ∪ F₂} = P_{F₁} P_{F₂}`, because the odd-boundary sizes add. -/
theorem exAI_edgeP_union {F₁ F₂ : Finset (Sym2 V)}
    (h : Disjoint (cubAA_verts F₁) (cubAA_verts F₂))
    (h₁ : ∀ e ∈ F₁, ¬ e.IsDiag) (h₂ : ∀ e ∈ F₂, ¬ e.IsDiag) :
    exAI_edgeP (F₁ ∪ F₂) = exAI_edgeP F₁ * exAI_edgeP F₂ := by
  have hd := cubAA_disjoint_of_disjoint_verts h
  unfold exAI_edgeP
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun A ↦ (A ∩ F₁, A ∩ F₂)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A₁, A₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset_union hp.1 hp.2
  · intro A _
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · rintro ⟨A₁, A₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have e₁ : (A₁ ∪ A₂) ∩ F₁ = A₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp.2), Finset.union_empty]
    have e₂ : (A₁ ∪ A₂) ∩ F₂ = A₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp.1), Finset.empty_union]
    simp [e₁, e₂]
  · intro A hA
    simp only [Finset.mem_powerset] at hA
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hA]
  · rintro ⟨A₁, A₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    simp only
    have hA : Disjoint (cubAA_verts A₁) (cubAA_verts A₂) :=
      (h.mono_left (cubAA_verts_mono hp.1)).mono_right (cubAA_verts_mono hp.2)
    have hb : Disjoint (cubAA_bdry A₁) (cubAA_bdry A₂) :=
      (hA.mono_left (cubAA_bdry_subset_verts A₁)).mono_right (cubAA_bdry_subset_verts A₂)
    obtain ⟨c₁, hc₁⟩ := cubAA_even_card_bdry A₁ fun e he ↦ h₁ e (hp.1 he)
    obtain ⟨c₂, hc₂⟩ := cubAA_even_card_bdry A₂ fun e he ↦ h₂ e (hp.2 he)
    have hdiv : ((cubAA_bdry A₁).card + (cubAA_bdry A₂).card) / 2 =
        (cubAA_bdry A₁).card / 2 + (cubAA_bdry A₂).card / 2 := by omega
    rw [Finset.prod_union ((hd.mono_left hp.1).mono_right hp.2), cubAA_bdry_union hA,
      Finset.card_union_of_disjoint hb, hdiv, pow_add]
    ring

/-- The logarithm is additive on loop-free vertex-disjoint edge sets. -/
theorem exAI_edgeLog_union {F₁ F₂ : Finset (Sym2 V)}
    (h : Disjoint (cubAA_verts F₁) (cubAA_verts F₂))
    (h₁ : ∀ e ∈ F₁, ¬ e.IsDiag) (h₂ : ∀ e ∈ F₂, ¬ e.IsDiag) :
    exAI_edgeLog (F₁ ∪ F₂) = exAI_edgeLog F₁ + exAI_edgeLog F₂ := by
  unfold exAI_edgeLog
  rw [exAI_edgeP_union h h₁ h₂, map_mul, MvPolynomial.coe_mul]
  exact cubAA_log_mul (exAI_constantCoeff_coe_edgeP F₁) (exAI_constantCoeff_coe_edgeP F₂)

/-! ### Connected support -/

/-- The polynomial of the empty graph is `1`. -/
theorem exAI_edgeP_empty : exAI_edgeP (∅ : Finset (Sym2 V)) = 1 := by
  simp [exAI_edgeP, cubAA_bdry_empty]

/-- The logarithm of the polynomial of the empty graph is `0`. -/
theorem exAI_edgeLog_empty : exAI_edgeLog (∅ : Finset (Sym2 V)) = 0 := by
  ext n
  rw [exAI_edgeLog, exAI_edgeP_empty, map_one, MvPolynomial.coe_one, sub_self,
    cubAA_coeff_log_subst (map_zero _), map_zero]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj0 : j ≠ 0 := by have := (Finset.mem_Icc.1 hj).1; omega
  rw [zero_pow hj0, map_zero, mul_zero]

/-- The connected coefficient of the zero multiplicity vanishes. -/
theorem exAI_edgeLam_zero (k : ℕ) : exAI_edgeLam (0 : Sym2 V →₀ ℕ) k = 0 := by
  rw [exAI_edgeLam, Finsupp.support_zero, exAI_edgeLog_empty, map_zero]

open Classical in
/-- **Connected support** (tex l.4000): "logarithmic monomials have connected support". If the
coefficient of `x^μ q^k` in the logarithm is nonzero and the support of `μ` has no loop, then
the support graph of `μ` is connected. -/
theorem exAI_isConn_of_edgeLam_ne_zero {μ : Sym2 V →₀ ℕ} {k : ℕ}
    (hloop : ∀ e ∈ μ.support, ¬ e.IsDiag) (h : exAI_edgeLam μ k ≠ 0) :
    cubAA_IsConn μ.support := by
  intro u hu v hv
  by_contra hnot
  set G := SimpleGraph.fromEdgeSet (μ.support : Set (Sym2 V))
  set F₁ := μ.support.filter fun e ↦ ∃ w ∈ e, G.Reachable u w
  set F₂ := μ.support.filter fun e ↦ ¬ ∃ w ∈ e, G.Reachable u w
  have hdisj := cubAA_disjoint_verts_split μ.support u
  have hunion : F₁ ∪ F₂ = μ.support := Finset.filter_union_filter_not_eq _ _
  obtain ⟨e₁, he₁, hue₁⟩ := cubAA_mem_verts.1 hu
  obtain ⟨e₂, he₂, hve₂⟩ := cubAA_mem_verts.1 hv
  have he₁F : e₁ ∈ F₁ := Finset.mem_filter.2 ⟨he₁, u, hue₁, SimpleGraph.Reachable.refl u⟩
  have he₂F : e₂ ∈ F₂ := by
    refine Finset.mem_filter.2 ⟨he₂, ?_⟩
    rintro ⟨w, hw, hreach⟩
    exact hnot (hreach.trans (cubAA_reachable_of_mem_edge he₂ hw hve₂))
  have hlog : exAI_edgeLog μ.support = exAI_edgeLog F₁ + exAI_edgeLog F₂ := by
    rw [← exAI_edgeLog_union hdisj (fun e he ↦ hloop e (Finset.mem_filter.1 he).1)
      (fun e he ↦ hloop e (Finset.mem_filter.1 he).1), hunion]
  rw [exAI_edgeLam, hlog, map_add] at h
  refine h ?_
  have h1 : MvPowerSeries.coeff (exAI_mon μ k) (exAI_edgeLog F₁) = 0 := by
    by_contra h1
    have hs := (exAI_support_mon_subset μ k F₁).1
      (exAI_support_of_coeff_edgeLog_ne_zero h1) he₂
    exact (Finset.mem_filter.1 he₂F).2 (Finset.mem_filter.1 hs).2
  have h2 : MvPowerSeries.coeff (exAI_mon μ k) (exAI_edgeLog F₂) = 0 := by
    by_contra h2
    have hs := (exAI_support_mon_subset μ k F₂).1
      (exAI_support_of_coeff_edgeLog_ne_zero h2) he₁
    exact (Finset.mem_filter.1 hs).2 (Finset.mem_filter.1 he₁F).2
  rw [h1, h2, add_zero]

end

end Ising3D
