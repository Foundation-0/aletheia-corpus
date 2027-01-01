import Ising.PaperII.Cubic.Correlations.Local

/-!
# Relabelling and translation invariance of formal correlations (stage AC)

Supplement to Lemma 2.7 of `manuscript/cubic_ising_ams.tex` (tex 373-417): the infinite-lattice
correlation `C_d(S; t)` depends only on the translation class of the source set,
`C_d(S + w; t) = C_d(S; t)` (`cubAC_corr_translate`). This is the fact behind the notation
`C_2(r; b, c) = C_2({0, r}; b, c)` of tex 410-414: for `u ≠ v`,
`C_2({u, v}; b, c) = C_2(v - u; b, c)` (`cubAC_corr_pair_eq_C2` in `CubACPlanar`).

* `cubAC_bdry_image`, `cubAC_N_image`: relabelling the vertices of a finite graph by an injective
  map relabels the boundary and the source polynomial;
* `cubAC_subst_relabel_C`, `cubAC_coeff_C_image`: the same for the per-edge correlation,
  `[x^{f_* m}] C_{f(G)}(f(S)) = [x^m] C_G(S)`;
* `cubAC_indEdges_translate`, `cubAC_ball_translate`: translation of induced subgraphs and of
  neighbourhoods.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### Relabelling a finite graph -/

section Relabel

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- An injective relabelling preserves degrees: `deg_{f(A)}(f v) = deg_A(v)`. -/
theorem cubAC_deg_image (f : V → W) (hf : Function.Injective f) (A : Finset (Sym2 V)) (v : V) :
    cubAA_deg (A.image (Sym2.map f)) (f v) = cubAA_deg A v := by
  rw [cubAA_deg, cubAA_deg, Finset.filter_image,
    Finset.card_image_of_injective _ (Sym2.map.injective hf)]
  congr 1
  refine Finset.filter_congr fun e _ ↦ ?_
  simp only [Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, hfa⟩
    rwa [← hf hfa]
  · intro h
    exact ⟨v, h, rfl⟩

omit [DecidableEq V] in
/-- A vertex outside the range of the relabelling has degree `0`. -/
theorem cubAC_deg_image_of_forall_ne (f : V → W) (A : Finset (Sym2 V)) {x : W}
    (hx : ∀ v, f v ≠ x) : cubAA_deg (A.image (Sym2.map f)) x = 0 := by
  rw [cubAA_deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hxe
  obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 hxe
  exact hx a ha

/-- An injective relabelling relabels the boundary: `∂ f(A) = f(∂A)`. -/
theorem cubAC_bdry_image (f : V → W) (hf : Function.Injective f) (A : Finset (Sym2 V)) :
    cubAA_bdry (A.image (Sym2.map f)) = (cubAA_bdry A).image f := by
  ext x
  rw [cubAA_mem_bdry, Finset.mem_image]
  by_cases hx : ∃ v, f v = x
  · obtain ⟨v, rfl⟩ := hx
    rw [cubAC_deg_image f hf]
    constructor
    · intro h
      exact ⟨v, cubAA_mem_bdry.2 h, rfl⟩
    · rintro ⟨v', hv', hfv⟩
      rw [← hf hfv]
      exact cubAA_mem_bdry.1 hv'
  · push Not at hx
    rw [cubAC_deg_image_of_forall_ne f A hx]
    simp only [Nat.not_odd_zero, false_iff, not_exists, not_and]
    exact fun v _ ↦ hx v

/-- An injective relabelling relabels the source polynomial:
`N_{f(G)}(f(S)) = N_G(S)(x ∘ f)`. -/
theorem cubAC_N_image (f : V → W) (hf : Function.Injective f) (E : Finset (Sym2 V))
    (S : Finset V) :
    cubAA_N (E.image (Sym2.map f)) (S.image f) =
      MvPolynomial.rename (Sym2.map f) (cubAA_N E S) := by
  classical
  have hinj : Set.InjOn (Sym2.map f) (E : Set (Sym2 V)) := (Sym2.map.injective hf).injOn
  rw [cubAA_N, cubAA_N, Finset.powerset_image, Finset.filter_image, Finset.sum_image
    ((Finset.image_injOn_powerset_of_injOn hinj).mono fun S hS ↦ (Finset.mem_filter.1 hS).1),
    map_sum]
  refine Finset.sum_congr (Finset.filter_congr fun A _ ↦ ?_) fun A _ ↦ ?_
  · rw [cubAC_bdry_image f hf, (Finset.image_injective hf).eq_iff]
  · rw [map_prod, Finset.prod_image fun _ _ _ _ h ↦ Sym2.map.injective hf h]
    simp [MvPolynomial.rename_X]

/-- The relabelling substitution `x_e ↦ x_{f(e)}` on the edges of `E` (`0` off `E`) maps
`N_G(S)` to `N_{f(G)}(f(S))`. -/
theorem cubAC_subst_relabel_N (f : V → W) (hf : Function.Injective f) (E : Finset (Sym2 V))
    (S : Finset V) :
    MvPowerSeries.subst (fun e ↦ if e ∈ E then
        (MvPowerSeries.X (Sym2.map f e) : MvPowerSeries (Sym2 W) ℤ) else 0)
      (cubAA_N E S : MvPowerSeries (Sym2 V) ℤ) =
      (cubAA_N (E.image (Sym2.map f)) (S.image f) : MvPowerSeries (Sym2 W) ℤ) := by
  rw [MvPowerSeries.subst_coe, cubAC_N_image f hf, cubAA_N, map_sum, map_sum,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAE := Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1
  rw [map_prod, map_prod, map_prod]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  simp [hAE he, MvPolynomial.coeToMvPowerSeries.ringHom_apply]

/-- The relabelling substitution maps `C_G(S)` to `C_{f(G)}(f(S))`. -/
theorem cubAC_subst_relabel_C (f : V → W) (hf : Function.Injective f) (E : Finset (Sym2 V))
    (S : Finset V) :
    MvPowerSeries.subst (fun e ↦ if e ∈ E then
        (MvPowerSeries.X (Sym2.map f e) : MvPowerSeries (Sym2 W) ℤ) else 0) (cubAA_C E S) =
      cubAA_C (E.image (Sym2.map f)) (S.image f) := by
  have ha := cubAA_hasSubst_restrict (R := ℤ) E
    (fun e ↦ (MvPowerSeries.X (Sym2.map f e) : MvPowerSeries (Sym2 W) ℤ))
    fun e ↦ MvPowerSeries.constantCoeff_X (Sym2.map f e)
  refine cubAA_eq_C_of_mul_P ?_
  rw [← cubAA_N_empty, ← Finset.image_empty f, ← cubAC_subst_relabel_N f hf,
    ← cubAC_subst_relabel_N f hf, ← MvPowerSeries.coe_substAlgHom ha, ← map_mul, cubAA_N_empty,
    cubAA_C_mul_P]

/-- **Relabelling invariance of correlation coefficients**: for an injective vertex map `f`,
`[x^{f_* m}] C_{f(G)}(f(S)) = [x^m] C_G(S)`. -/
theorem cubAC_coeff_C_image (f : V → W) (hf : Function.Injective f) (E : Finset (Sym2 V))
    (S : Finset V) (m : Sym2 V →₀ ℕ) :
    MvPowerSeries.coeff (m.mapDomain (Sym2.map f)) (cubAA_C (E.image (Sym2.map f)) (S.image f)) =
      MvPowerSeries.coeff m (cubAA_C E S) := by
  have hg : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  rw [← cubAC_subst_relabel_C f hf, cubAC_coeff_subst_restrict]
  by_cases hm : m.support ⊆ E
  · refine Finset.sum_eq_single_of_mem m ?_ ?_
    · exact Finset.mem_filter.2 ⟨cubAC_mem_finsuppAntidiag.2
        ⟨hm, (Finsupp.degree_mapDomain _ _).symm⟩, rfl⟩
    · intro ν hν hne
      exact absurd (Finsupp.mapDomain_injective hg (Finset.mem_filter.1 hν).2) hne
  · rw [Finset.sum_eq_zero]
    · by_contra h
      exact hm (cubAA_support_subset_of_coeff_C_ne_zero (Ne.symm h))
    · intro ν hν
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hν
      rw [Finsupp.mapDomain_injective hg h2] at h1
      exact absurd (cubAC_mem_finsuppAntidiag.1 h1).1 hm

end Relabel

/-! ### Translation of lattice graphs -/

variable {d : ℕ}

/-- The inverse translation on edges: translating by `w` and then by `-w` is the identity. -/
theorem cubAC_map_sub_map_add (w : Fin d → ℤ) (e : Sym2 (Fin d → ℤ)) :
    Sym2.map (· - w) (Sym2.map (· + w) e) = e := by
  rw [Sym2.map_map]
  have h : ((· - w) ∘ (· + w) : (Fin d → ℤ) → Fin d → ℤ) = id := by
    funext x
    simp
  rw [h, Sym2.map_id, id]

/-- Translating by `-w` and then by `w` is the identity on edges. -/
theorem cubAC_map_add_map_sub (w : Fin d → ℤ) (e : Sym2 (Fin d → ℤ)) :
    Sym2.map (· + w) (Sym2.map (· - w) e) = e := by
  rw [Sym2.map_map]
  have h : ((· + w) ∘ (· - w) : (Fin d → ℤ) → Fin d → ℤ) = id := by
    funext x
    simp
  rw [h, Sym2.map_id, id]

/-- Translations of lattice edges are lattice edges. -/
theorem cubAC_map_add_mem_latEdges {e : Sym2 (Fin d → ℤ)} (he : e ∈ cubAB_latEdges d)
    (w : Fin d → ℤ) : Sym2.map (· + w) e ∈ cubAB_latEdges d := by
  obtain ⟨b, rfl⟩ := he
  exact ⟨cubAB_shift w b, cubAB_edge_shift w b⟩

/-- Translation preserves the direction of a lattice edge. -/
theorem cubAC_dir_map_add [NeZero d] {e : Sym2 (Fin d → ℤ)} (he : e ∈ cubAB_latEdges d)
    (w : Fin d → ℤ) : cubAB_dir (Sym2.map (· + w) e) = cubAB_dir e := by
  obtain ⟨b, rfl⟩ := he
  rw [← cubAB_edge_shift, cubAB_dir_edge, cubAB_dir_edge]
  rfl

/-- The subgraph induced on a translate is the translate of the induced subgraph. -/
theorem cubAC_indEdges_translate (W : Finset (Fin d → ℤ)) (w : Fin d → ℤ) :
    cubAC_indEdges d (W.image (· + w)) = (cubAC_indEdges d W).image (Sym2.map (· + w)) := by
  ext e
  rw [cubAC_mem_indEdges, Finset.mem_image]
  constructor
  · rintro ⟨he, hv⟩
    refine ⟨Sym2.map (· - w) e, cubAC_mem_indEdges.2 ⟨?_, fun v hv' ↦ ?_⟩,
      cubAC_map_add_map_sub w e⟩
    · have := cubAC_map_add_mem_latEdges he (-w)
      simpa only [← sub_eq_add_neg] using this
    · obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hv'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (hv x hx)
      simpa using hy
  · rintro ⟨e', he', rfl⟩
    obtain ⟨hl, hv⟩ := cubAC_mem_indEdges.1 he'
    refine ⟨cubAC_map_add_mem_latEdges hl w, fun v hv' ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hv'
    exact Finset.mem_image_of_mem _ (hv x hx)

/-- The neighbourhood of a translate is the translate of the neighbourhood. -/
theorem cubAC_ball_translate (N : ℕ) (S : Finset (Fin d → ℤ)) (w : Fin d → ℤ) :
    cubAC_ball d N (S.image (· + w)) = (cubAC_ball d N S).image (· + w) := by
  ext v
  rw [cubAC_mem_ball, Finset.mem_image]
  constructor
  · rintro ⟨s', hs', hd⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hs'
    refine ⟨v - w, cubAC_mem_ball.2 ⟨s, hs, ?_⟩, sub_add_cancel v w⟩
    rwa [sub_sub, add_comm w s]
  · rintro ⟨v', hv', rfl⟩
    obtain ⟨s, hs, hd⟩ := cubAC_mem_ball.1 hv'
    refine ⟨s + w, Finset.mem_image_of_mem _ hs, ?_⟩
    rwa [add_sub_add_right_eq_sub]

/-- **Translation invariance**: `C_d(S + w; t) = C_d(S; t)`. -/
theorem cubAC_corr_translate [NeZero d] (S : Finset (Fin d → ℤ)) (w : Fin d → ℤ) :
    cubAC_corr d (S.image (· + w)) = cubAC_corr d S := by
  ext α
  rw [cubAC_coeff_corr, cubAC_coeff_corr, cubAC_ball_translate, cubAC_indEdges_translate,
    cubAC_corrE, cubAC_corrE, cubAC_coeff_dirSpec, cubAC_coeff_dirSpec]
  set E := cubAC_indEdges d (cubAC_ball d α.degree S) with hEdef
  have hE : ∀ e ∈ E, e ∈ cubAB_latEdges d := fun e he ↦ (cubAC_mem_indEdges.1 he).1
  have hinj : Function.Injective (· + w : (Fin d → ℤ) → Fin d → ℤ) := add_left_injective w
  symm
  refine Finset.sum_nbij' (fun m ↦ m.mapDomain (Sym2.map (· + w)))
    (fun m ↦ m.mapDomain (Sym2.map (· - w))) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, cubAC_mem_finsuppAntidiag] at hm ⊢
    obtain ⟨⟨hs, hd⟩, hα⟩ := hm
    refine ⟨⟨(Finsupp.mapDomain_support).trans (Finset.image_subset_image hs), ?_⟩, ?_⟩
    · rw [Finsupp.degree_mapDomain, hd]
    · rw [← Finsupp.mapDomain_comp, ← hα]
      exact Finsupp.mapDomain_congr rfl fun e he ↦ cubAC_dir_map_add (hE e (hs he)) w
  · intro m hm
    rw [Finset.mem_filter, cubAC_mem_finsuppAntidiag] at hm ⊢
    obtain ⟨⟨hs, hd⟩, hα⟩ := hm
    refine ⟨⟨fun e he ↦ ?_, ?_⟩, ?_⟩
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
      obtain ⟨e'', he'', rfl⟩ := Finset.mem_image.1 (hs he')
      rwa [cubAC_map_sub_map_add]
    · rw [Finsupp.degree_mapDomain, hd]
    · rw [← Finsupp.mapDomain_comp, ← hα]
      refine Finsupp.mapDomain_congr rfl fun e he ↦ ?_
      obtain ⟨e'', he'', rfl⟩ := Finset.mem_image.1 (hs he)
      simp only [Function.comp_apply]
      rw [cubAC_map_sub_map_add, cubAC_dir_map_add (hE e'' he'') w]
  · intro m _
    rw [← Finsupp.mapDomain_comp]
    conv_rhs => rw [← Finsupp.mapDomain_id (v := m)]
    exact Finsupp.mapDomain_congr rfl fun e _ ↦ cubAC_map_sub_map_add w e
  · intro m _
    rw [← Finsupp.mapDomain_comp]
    conv_rhs => rw [← Finsupp.mapDomain_id (v := m)]
    exact Finsupp.mapDomain_congr rfl fun e _ ↦ cubAC_map_add_map_sub w e
  · intro m _
    exact (cubAC_coeff_C_image _ hinj E S m).symm

end

end Ising3D
