import Ising.PaperII.Cubic.Lattices.Definitions
import Ising.PaperII.Cubic.FiniteGraphs.Formal

/-!
# Translation invariance and relabelling (stage AB)

`manuscript/cubic_ising_ams.tex`, tex 217-223 and the proof of Lemma 2.5 (tex 300-310).

* Bonds and edges: `cubAB_edge_injective` (distinct bonds give distinct edges), the coordinates
  of `e_i`, and the translate of an edge.
* Translation: `cubAB_translate_apply`, the translated support, and invariance of the directional
  degrees, the total degree and the span; the support vertices and the extreme coordinates are
  translated (`cubAB_verts_translate`, `cubAB_lo_translate`, `cubAB_hi_translate`).
* Relabelling of finite graphs by an injective vertex map `f`: `P_{f(E)} = P_E ∘ f`
  (`cubAB_P_image`) and `λ(f_* μ) = λ(μ)` (`cubAB_lam_mapDomain`). In particular the connected
  coefficient is translation invariant (`cubAB_lam_translate`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### The coordinate vectors and the edge map -/

/-- The coordinates of `e_i`: `(e_i)_j = 1` if `j = i` and `0` otherwise. -/
theorem cubAB_unit_apply {d : ℕ} (i j : Fin d) :
    cubAB_unit d i j = if j = i then 1 else 0 := by
  simp [cubAB_unit, Pi.single_apply]

/-- Distinct bonds give distinct edges: the bond `(v, i)` is recovered from `{v, v + e_i}`. -/
theorem cubAB_edge_injective (d : ℕ) : Function.Injective (@cubAB_edge d) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only at h1 h2
    subst h1
    have h3 := congrFun (add_left_cancel h2) i
    by_cases hij : i = j
    · rw [hij]
    · simp [cubAB_unit_apply, hij] at h3
  · simp only at h1 h2
    have h3 := congrFun (show x + cubAB_unit d i + cubAB_unit d j = x by rw [h2, h1]) i
    simp only [Pi.add_apply, cubAB_unit_apply] at h3
    split_ifs at h3 <;> omega

/-- The translate of the edge of a bond is the edge of the translated bond. -/
theorem cubAB_edge_shift {d : ℕ} (w : Fin d → ℤ) (b : cubAB_Bond d) :
    cubAB_edge (cubAB_shift w b) = Sym2.map (· + w) (cubAB_edge b) := by
  simp [cubAB_edge, cubAB_shift, add_right_comm]

/-! ### Translation of multiplicities -/

/-- The value of a translate: `(τ_w ν)(v, i) = ν(v - w, i)`. -/
theorem cubAB_translate_apply {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ)
    (b : cubAB_Bond d) : cubAB_translate w ν b = ν (b.1 - w, b.2) := by
  have hb : b = cubAB_shift w (b.1 - w, b.2) := by simp [cubAB_shift]
  conv_lhs => rw [hb]
  exact Finsupp.mapDomain_apply_of_injective (cubAB_shift_injective w) ν _

/-- The value of a translate at a translated bond. -/
theorem cubAB_translate_apply_shift {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ)
    (b : cubAB_Bond d) : cubAB_translate w ν (cubAB_shift w b) = ν b :=
  Finsupp.mapDomain_apply_of_injective (cubAB_shift_injective w) ν b

/-- The support of a translate is the translated support. -/
theorem cubAB_support_translate {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) :
    (cubAB_translate w ν).support = ν.support.image (cubAB_shift w) :=
  Finsupp.mapDomain_support_of_injective (cubAB_shift_injective w) ν

/-- Translation is injective on multiplicities. -/
theorem cubAB_translate_injective {d : ℕ} (w : Fin d → ℤ) :
    Function.Injective (cubAB_translate (d := d) w) :=
  Finsupp.mapDomain_injective (cubAB_shift_injective w)

/-- A translate vanishes iff the multiplicity vanishes. -/
theorem cubAB_translate_eq_zero_iff {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_translate w ν = 0 ↔ ν = 0 := by
  have h0 : cubAB_translate w (0 : cubAB_Bond d →₀ ℕ) = 0 := Finsupp.mapDomain_zero
  rw [← h0, (cubAB_translate_injective w).eq_iff, h0]

/-- Translation preserves the directional degrees `α_i(ν)`. -/
theorem cubAB_alpha_translate {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_alpha (cubAB_translate w ν) = cubAB_alpha ν := by
  rw [cubAB_alpha, cubAB_translate, ← Finsupp.mapDomain_comp]
  rfl

/-- Translation preserves the total degree `|ν|`. -/
theorem cubAB_degree_translate {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) :
    (cubAB_translate w ν).degree = ν.degree :=
  Finsupp.degree_mapDomain _ _

/-- On edges, translation is the relabelling of the vertices by `x ↦ x + w`. -/
theorem cubAB_toEdge_translate {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_toEdge (cubAB_translate w ν) = (cubAB_toEdge ν).mapDomain (Sym2.map (· + w)) := by
  rw [cubAB_toEdge, cubAB_toEdge, cubAB_translate, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  congr 1
  funext b
  exact cubAB_edge_shift w b

/-- The total degree is the sum of the directional degrees: `|ν| = Σ_i α_i(ν)`. -/
theorem cubAB_degree_alpha {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) :
    (cubAB_alpha ν).degree = ν.degree :=
  Finsupp.degree_mapDomain _ _

/-! ### Support vertices and extreme coordinates -/

/-- `x` is a support vertex iff it is an end of a bond of the support. -/
theorem cubAB_mem_verts {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} {x : Fin d → ℤ} :
    x ∈ cubAB_verts ν ↔ ∃ b ∈ ν.support, x = b.1 ∨ x = b.1 + cubAB_unit d b.2 := by
  simp [cubAB_verts]

/-- The support vertices in bond form are the vertices of the support graph of stage AA. -/
theorem cubAB_verts_eq {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_verts ν = cubAA_verts (cubAB_toEdge ν).support := by
  ext x
  rw [cubAB_mem_verts, cubAA_mem_verts, cubAB_toEdge,
    Finsupp.mapDomain_support_of_injective (cubAB_edge_injective d)]
  simp [cubAB_edge]

/-- The support vertices of a translate are the translated support vertices. -/
theorem cubAB_verts_translate {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_verts (cubAB_translate w ν) = (cubAB_verts ν).image (· + w) := by
  ext x
  simp only [cubAB_mem_verts, cubAB_support_translate, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, hx⟩
    refine ⟨x - w, ⟨b, hb, ?_⟩, by simp⟩
    rcases hx with rfl | rfl
    · left; simp [cubAB_shift]
    · right; simp only [cubAB_shift]; abel
  · rintro ⟨y, ⟨b, hb, hy⟩, rfl⟩
    refine ⟨cubAB_shift w b, ⟨b, hb, rfl⟩, ?_⟩
    rcases hy with rfl | rfl
    · left; rfl
    · right; simp [cubAB_shift, add_right_comm]

/-- A nonzero multiplicity has a support vertex. -/
theorem cubAB_verts_nonempty {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hν : ν ≠ 0) :
    (cubAB_verts ν).Nonempty := by
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.2 hν
  exact ⟨b.1, cubAB_mem_verts.2 ⟨b, hb, Or.inl rfl⟩⟩

/-- The support vertices are empty iff the multiplicity vanishes. -/
theorem cubAB_verts_nonempty_iff {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} :
    (cubAB_verts ν).Nonempty ↔ ν ≠ 0 := by
  refine ⟨fun ⟨x, hx⟩ h ↦ ?_, cubAB_verts_nonempty⟩
  obtain ⟨b, hb, -⟩ := cubAB_mem_verts.1 hx
  simp [h] at hb

/-- `min_{V(ν)} v_i ≤ x_i` for every support vertex `x`. -/
theorem cubAB_lo_le {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} {x : Fin d → ℤ} (hx : x ∈ cubAB_verts ν)
    (i : Fin d) : cubAB_lo ν i ≤ x i := by
  have h : (cubAB_verts ν).Nonempty := ⟨x, hx⟩
  simp only [cubAB_lo, h, ↓reduceDIte]
  exact Finset.inf'_le _ hx

/-- `x_i ≤ max_{V(ν)} v_i` for every support vertex `x`. -/
theorem cubAB_le_hi {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} {x : Fin d → ℤ} (hx : x ∈ cubAB_verts ν)
    (i : Fin d) : x i ≤ cubAB_hi ν i := by
  have h : (cubAB_verts ν).Nonempty := ⟨x, hx⟩
  simp only [cubAB_hi, h, ↓reduceDIte]
  exact Finset.le_sup' (fun y : Fin d → ℤ ↦ y i) hx

/-- The minimum is attained at a support vertex. -/
theorem cubAB_exists_lo {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hν : ν ≠ 0) (i : Fin d) :
    ∃ x ∈ cubAB_verts ν, x i = cubAB_lo ν i := by
  have h := cubAB_verts_nonempty hν
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_inf' h fun y : Fin d → ℤ ↦ y i
  exact ⟨x, hx, by simp only [cubAB_lo, h, ↓reduceDIte, he]⟩

/-- The maximum is attained at a support vertex. -/
theorem cubAB_exists_hi {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hν : ν ≠ 0) (i : Fin d) :
    ∃ x ∈ cubAB_verts ν, x i = cubAB_hi ν i := by
  have h := cubAB_verts_nonempty hν
  obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup' h fun y : Fin d → ℤ ↦ y i
  exact ⟨x, hx, by simp only [cubAB_hi, h, ↓reduceDIte, he]⟩

/-- Characterisation of the minimum: a lower bound attained at a support vertex. -/
theorem cubAB_lo_eq_of {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} {i : Fin d} {m : ℤ}
    (h₁ : ∀ x ∈ cubAB_verts ν, m ≤ x i) (h₂ : ∃ x ∈ cubAB_verts ν, x i = m) :
    cubAB_lo ν i = m := by
  obtain ⟨x, hx, rfl⟩ := h₂
  exact le_antisymm (cubAB_lo_le hx i) (by
    obtain ⟨y, hy, he⟩ := cubAB_exists_lo (cubAB_verts_nonempty_iff.1 ⟨x, hx⟩) i
    rw [← he]
    exact h₁ y hy)

/-- Characterisation of the maximum: an upper bound attained at a support vertex. -/
theorem cubAB_hi_eq_of {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} {i : Fin d} {m : ℤ}
    (h₁ : ∀ x ∈ cubAB_verts ν, x i ≤ m) (h₂ : ∃ x ∈ cubAB_verts ν, x i = m) :
    cubAB_hi ν i = m := by
  obtain ⟨x, hx, rfl⟩ := h₂
  exact le_antisymm (by
    obtain ⟨y, hy, he⟩ := cubAB_exists_hi (cubAB_verts_nonempty_iff.1 ⟨x, hx⟩) i
    rw [← he]
    exact h₁ y hy) (cubAB_le_hi hx i)

/-- `min ≤ max`. -/
theorem cubAB_lo_le_hi {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (i : Fin d) :
    cubAB_lo ν i ≤ cubAB_hi ν i := by
  by_cases hν : ν = 0
  · have h : ¬ (cubAB_verts ν).Nonempty := fun h ↦ cubAB_verts_nonempty_iff.1 h hν
    simp [cubAB_lo, cubAB_hi, h]
  · obtain ⟨x, hx, -⟩ := cubAB_exists_lo hν i
    exact (cubAB_lo_le hx i).trans (cubAB_le_hi hx i)

/-- The span as an integer: `s_i(ν) = max_{V(ν)} v_i - min_{V(ν)} v_i`. -/
theorem cubAB_span_eq {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (i : Fin d) :
    (cubAB_span ν i : ℤ) = cubAB_hi ν i - cubAB_lo ν i := by
  rw [cubAB_span, Int.toNat_of_nonneg (sub_nonneg.2 (cubAB_lo_le_hi ν i))]

/-- The minimal coordinate of a nonzero translate is shifted by `w_i`. -/
theorem cubAB_lo_translate {d : ℕ} (w : Fin d → ℤ) {ν : cubAB_Bond d →₀ ℕ} (hν : ν ≠ 0)
    (i : Fin d) : cubAB_lo (cubAB_translate w ν) i = cubAB_lo ν i + w i := by
  refine cubAB_lo_eq_of (fun x hx ↦ ?_) ?_
  · rw [cubAB_verts_translate, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using cubAB_lo_le hy i
  · obtain ⟨y, hy, he⟩ := cubAB_exists_lo hν i
    exact ⟨y + w, by rw [cubAB_verts_translate]; exact Finset.mem_image_of_mem _ hy,
      by simp [he]⟩

/-- The maximal coordinate of a nonzero translate is shifted by `w_i`. -/
theorem cubAB_hi_translate {d : ℕ} (w : Fin d → ℤ) {ν : cubAB_Bond d →₀ ℕ} (hν : ν ≠ 0)
    (i : Fin d) : cubAB_hi (cubAB_translate w ν) i = cubAB_hi ν i + w i := by
  refine cubAB_hi_eq_of (fun x hx ↦ ?_) ?_
  · rw [cubAB_verts_translate, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using cubAB_le_hi hy i
  · obtain ⟨y, hy, he⟩ := cubAB_exists_hi hν i
    exact ⟨y + w, by rw [cubAB_verts_translate]; exact Finset.mem_image_of_mem _ hy,
      by simp [he]⟩

/-- Translation preserves the spans `s_i(ν)`. -/
theorem cubAB_span_translate {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) (i : Fin d) :
    cubAB_span (cubAB_translate w ν) i = cubAB_span ν i := by
  by_cases hν : ν = 0
  · rw [hν, (cubAB_translate_eq_zero_iff w 0).2 rfl]
  · rw [cubAB_span, cubAB_span, cubAB_lo_translate w hν, cubAB_hi_translate w hν]
    congr 1
    ring

/-- A nonzero finite multiplicity has no nonzero translational stabiliser. -/
theorem cubAB_eq_zero_of_translate_eq {d : ℕ} {w : Fin d → ℤ} {ν : cubAB_Bond d →₀ ℕ}
    (hν : ν ≠ 0) (h : cubAB_translate w ν = ν) : w = 0 := by
  funext i
  have := cubAB_lo_translate w hν i
  rw [h] at this
  simp only [Pi.zero_apply]
  omega

/-! ### Relabelling finite graphs by an injective vertex map -/

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Relabelling the vertices by an injective map `f` relabels the even-subgraph polynomial:
`P_{f(E)} = P_E(x ∘ f)`. -/
theorem cubAB_P_image (f : V → W) (hf : Function.Injective f) (E : Finset (Sym2 V)) :
    cubAA_P (E.image (Sym2.map f)) = MvPolynomial.rename (Sym2.map f) (cubAA_P E) := by
  classical
  have hinj : Set.InjOn (Sym2.map f) (E : Set (Sym2 V)) := (Sym2.map.injective hf).injOn
  rw [cubAA_P, cubAA_P, Finset.powerset_image, Finset.filter_image, Finset.sum_image
    ((Finset.image_injOn_powerset_of_injOn hinj).mono fun S hS ↦ (Finset.mem_filter.1 hS).1),
    map_sum]
  refine Finset.sum_congr (Finset.filter_congr fun A hA ↦ ?_) fun A _ ↦ ?_
  · rw [cubAA_bdry_eq_empty_iff, cubAA_bdry_eq_empty_iff]
    exact torusHtIsEven_image f E A (Finset.mem_powerset.1 hA)
      fun _ _ _ _ _ _ _ _ h ↦ hf h
  · rw [map_prod, Finset.prod_image fun _ _ _ _ h ↦ Sym2.map.injective hf h]
    simp [MvPolynomial.rename_X]

/-- Evaluating a polynomial at the variables `X (g s)` is renaming it by `g`. -/
theorem cubAB_aeval_X_comp {σ τ : Type*} (g : σ → τ) (q : MvPolynomial σ ℚ) :
    MvPolynomial.aeval (fun s ↦ (MvPowerSeries.X (g s) : MvPowerSeries τ ℚ)) q =
      ((MvPolynomial.rename g q : MvPolynomial τ ℚ) : MvPowerSeries τ ℚ) := by
  have h : (MvPolynomial.aeval fun s ↦ (MvPowerSeries.X (g s) : MvPowerSeries τ ℚ)) =
      (MvPolynomial.coeToMvPowerSeries.algHom (σ := τ) (R := ℚ) ℚ).comp
        (MvPolynomial.rename g) := by
    refine MvPolynomial.algHom_ext fun s ↦ ?_
    simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]
  rw [h]
  simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]

/-- The constant coefficient of `log P_G` is `0`. -/
theorem cubAB_coeff_zero_logP (E : Finset (Sym2 V)) :
    MvPowerSeries.coeff 0 (cubAA_logP E) = 0 := by
  rw [cubAA_logP, cubAA_coeff_log_subst
    (by rw [map_sub, map_one, cubAA_constantCoeff_coe_map_P, sub_self])]
  simp

/-- `λ(0) = 0`. -/
theorem cubAB_cubAA_lam_zero : cubAA_lam (0 : Sym2 V →₀ ℕ) = 0 :=
  cubAB_coeff_zero_logP _

/-- **Relabelling invariance of the connected coefficient**: for an injective vertex map `f`,
`λ(f_* μ) = λ(μ)`. -/
theorem cubAB_lam_mapDomain (f : V → W) (hf : Function.Injective f) (μ : Sym2 V →₀ ℕ) :
    cubAA_lam (μ.mapDomain (Sym2.map f)) = cubAA_lam μ := by
  classical
  have hg : Function.Injective (Sym2.map f) := Sym2.map.injective hf
  have hsupp : (μ.mapDomain (Sym2.map f)).support = μ.support.image (Sym2.map f) :=
    Finsupp.mapDomain_support_of_injective hg μ
  have ha := cubAA_hasSubst_restrict μ.support
    (fun e ↦ (MvPowerSeries.X (Sym2.map f e) : MvPowerSeries (Sym2 W) ℚ))
    fun _ ↦ MvPowerSeries.constantCoeff_X _
  have hlog : cubAA_logP (μ.support.image (Sym2.map f)) = MvPowerSeries.subst
      (fun e ↦ if e ∈ μ.support then
        (MvPowerSeries.X (Sym2.map f e) : MvPowerSeries (Sym2 W) ℚ) else 0)
      (cubAA_logP μ.support) := by
    rw [cubAA_subst_logP _ ha, cubAA_aeval_map_P_congr _
      (b := fun e ↦ (MvPowerSeries.X (Sym2.map f e) : MvPowerSeries (Sym2 W) ℚ))
      fun e he ↦ by simp only [he, ↓reduceIte], cubAB_aeval_X_comp, ← MvPolynomial.map_rename,
      ← cubAB_P_image f hf, cubAA_logP]
  rw [cubAA_lam, hsupp, hlog, cubAA_coeff_subst_restrict]
  rw [Finset.sum_eq_single_of_mem μ]
  · rfl
  · refine Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, subset_refl _⟩, rfl⟩
    rw [Finsupp.degree_mapDomain]
    rfl
  · intro ν hν hne
    exact absurd (Finsupp.mapDomain_injective hg (Finset.mem_filter.1 hν).2) hne

/-- **Translation invariance** of the connected coefficient: `λ(τ_w ν) = λ(ν)` (used in the
proof of Lemma 2.5, tex 300-310). -/
theorem cubAB_lam_translate {d : ℕ} (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_lam (cubAB_translate w ν) = cubAB_lam ν := by
  rw [cubAB_lam, cubAB_toEdge_translate, cubAB_lam_mapDomain _ (add_left_injective w),
    cubAB_lam]

/-- `λ(0) = 0` for lattice multiplicities. -/
theorem cubAB_lam_zero {d : ℕ} : cubAB_lam (0 : cubAB_Bond d →₀ ℕ) = 0 := by
  rw [cubAB_lam, cubAB_toEdge, Finsupp.mapDomain_zero, cubAB_cubAA_lam_zero]

/-- A multiplicity with `λ(ν) ≠ 0` is nonzero, connected and even (Lemma 2.2, stage AA). -/
theorem cubAB_conn_even_of_lam_ne_zero {d : ℕ} {ν : cubAB_Bond d →₀ ℕ}
    (h : cubAB_lam ν ≠ 0) : ν ≠ 0 ∧ cubAB_IsConn ν ∧ cubAB_IsEven ν := by
  refine ⟨fun h0 ↦ h (by rw [h0, cubAB_lam_zero]), ?_⟩
  exact cubAA_isConn_and_isEvenMult_of_lam_ne_zero h

end

end Ising3D
