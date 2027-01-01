import Ising.PaperII.Cubic.Correlations.Torus

/-!
# Stage ExAI (first part): placing lattice multiplicities on the torus, for general weights

`cubic_ising_onsager.tex`, tex l.4000: "Rooted connected supports lift uniquely to the infinite
cubic lattice on tori of side `L > 2m + 2`". This file states the counting behind that sentence
for an arbitrary weight on edge multiplicities, generalising `cubAC_sum_torusMults` (stage AC),
which is the same statement for the zero-field connected coefficient `λ`.

Let `wT` be a weight on the edge multiplicities of the torus `(ℤ/L)^d` and `wZ` a weight on
those of `ℤ^d` such that `wZ` is invariant under translations, `wZ (f_* μ) = wT μ` for every
injective vertex map `f` from the torus to the lattice, and `wZ` vanishes on the multiplicities
of `𝕃_d` that are zero or have a disconnected support. Then, for `L ≥ 3`:

* `exAI_pl_sum_torusMults`: the sum of `wT` over the torus multiplicities with directional
  degrees `α`, `|α| < L`, is `L^d` times the sum of `wZ` over the normal representatives
  `cubAB_normReps d α`;
* `exAI_pl_sum_infraEdges`: for `d = 3`, the sum of `wT` over all multiplicities of total degree
  `m < L` on the edges of the torus is `L³` times the sum of `wZ` over the normal representatives
  of total degree `m`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- **Torus placement for general weights** (generalises `cubAC_sum_torusMults`): for `L ≥ 3`
and `|α| < L`, the sum of `wT` over the torus multiplicities with directional degrees `α` is
`L^d` times the sum of `wZ` over the normal representatives of the translation classes. -/
theorem exAI_pl_sum_torusMults {d : ℕ} [NeZero d] {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (α : Fin d →₀ ℕ) (hα : α.degree < L)
    (wT : (Sym2 (Fin d → ZMod L) →₀ ℕ) → ℚ) (wZ : (Sym2 (Fin d → ℤ) →₀ ℕ) → ℚ)
    (hinj : ∀ f : (Fin d → ZMod L) → (Fin d → ℤ), Function.Injective f →
      ∀ μ : Sym2 (Fin d → ZMod L) →₀ ℕ, wZ (μ.mapDomain (Sym2.map f)) = wT μ)
    (htr : ∀ (w : Fin d → ℤ) (μ : Sym2 (Fin d → ℤ) →₀ ℕ),
      wZ (μ.mapDomain (Sym2.map (· + w))) = wZ μ)
    (hconn : ∀ ν : cubAB_Bond d →₀ ℕ, wZ (cubAB_toEdge ν) ≠ 0 → ν ≠ 0 ∧ cubAB_IsConn ν) :
    ∑ μ ∈ cubAC_torusMults d L α, wT μ =
      (L : ℚ) ^ d * ∑ ρ ∈ cubAB_normReps d α, wZ (cubAB_toEdge ρ) := by
  classical
  have htrB : ∀ (w : Fin d → ℤ) (ν : cubAB_Bond d →₀ ℕ),
      wZ (cubAB_toEdge (cubAB_translate w ν)) = wZ (cubAB_toEdge ν) := by
    intro w ν
    rw [cubAB_toEdge_translate]
    exact htr w _
  have hR : (L : ℚ) ^ d * ∑ ρ ∈ cubAB_normReps d α, wZ (cubAB_toEdge ρ) =
      ∑ x ∈ cubAB_normReps d α ×ˢ (Finset.univ : Finset (Fin d → ZMod L)),
        wZ (cubAB_toEdge x.1) := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    dsimp only
    rw [Finset.sum_const, cubAC_card_torus, nsmul_eq_mul]
    push_cast
    ring
  -- the degree of a placement
  have hdeg : ∀ ρ : cubAB_Bond d →₀ ℕ, ∀ a : Fin d → ZMod L,
      (cubAC_place d L ρ a).degree = ρ.degree := by
    intro ρ a
    rw [cubAC_place, Finsupp.degree_mapDomain, cubAB_toEdge, Finsupp.degree_mapDomain]
  -- a gap for a placement of a normal representative
  have hgap : ∀ ρ ∈ cubAB_normReps d α, ∀ a : Fin d → ZMod L,
      ∃ c : Fin d → ZMod L, cubAC_IsGap c (cubAC_place d L ρ a) := by
    intro ρ hρ a
    refine cubAC_exists_gap _ ?_
    refine (cubAA_card_support_le_degree _).trans_lt ?_
    rw [hdeg, (cubAB_mem_normReps.1 hρ).2.1]
    exact hα
  -- the weight of a placement
  have hlam : ∀ ρ ∈ cubAB_normReps d α, cubAB_IsConn ρ → ∀ a : Fin d → ZMod L,
      wZ (cubAB_toEdge ρ) = wT (cubAC_place d L ρ a) := by
    intro ρ hρ hc a
    obtain ⟨c, hc2⟩ := hgap ρ hρ a
    obtain ⟨w, -, hmap⟩ := cubAC_lift_place hL hc a hc2
    rw [← hinj _ (cubAC_lift_injective c), hmap, htrB]
  rw [hR]
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ ↦ cubAC_place d L x.1 x.2) ?_ ?_ ?_ ?_
  · -- placements lie in `torusMults α`
    rintro ⟨ρ, a⟩ hx hl
    obtain ⟨hρ, -⟩ := Finset.mem_product.1 hx
    obtain ⟨-, hdρ, -, hαρ⟩ := cubAB_mem_normReps.1 hρ
    refine cubAC_mem_torusMults.2 ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support he)
      rw [cubAB_support_toEdge] at he2
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he2
      rw [cubAC_map_edge]
      exact cubAC_mem_torusEdges.2 ⟨(cubAC_shiftProj d L a b.1, b.2), rfl⟩
    · rw [hdeg, hdρ]
    · rw [cubAC_place, cubAB_toEdge, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp, ← hαρ,
        cubAB_alpha]
      congr 1
      funext b
      simp only [Function.comp_apply]
      rw [cubAC_map_edge, cubAC_torusDir_edge hL]
  · -- injectivity
    rintro ⟨ρ, a⟩ hx hl ⟨ρ2, a2⟩ hx2 hl2 h
    simp only at h hl hl2
    obtain ⟨hρ, -⟩ := Finset.mem_product.1 hx
    obtain ⟨hρ2, -⟩ := Finset.mem_product.1 hx2
    obtain ⟨h0, hc⟩ := hconn ρ hl
    obtain ⟨-, hc2⟩ := hconn ρ2 hl2
    obtain ⟨c, hgc⟩ := hgap ρ hρ a
    have hgc2 : cubAC_IsGap c (cubAC_place d L ρ2 a2) := h ▸ hgc
    obtain ⟨w, hw, hmap⟩ := cubAC_lift_place hL hc a hgc
    obtain ⟨w2, hw2, hmap2⟩ := cubAC_lift_place hL hc2 a2 hgc2
    rw [h, hmap2] at hmap
    have ht : cubAB_translate w2 ρ2 = cubAB_translate w ρ :=
      Finsupp.mapDomain_injective (cubAB_edge_injective d) hmap
    have hcls : (⟦ρ⟧ : cubAB_Orbit d) = ⟦ρ2⟧ := by
      refine (cubAB_mk_eq_mk_iff _ _).2 ⟨w + -w2, ?_⟩
      rw [cubAB_translate_add, ← ht, ← cubAB_translate_add, add_neg_cancel, cubAB_translate_zero]
    have hρρ : ρ = ρ2 := cubAB_normal_eq_of_mk_eq (cubAB_isNormal_of_mem_normReps hρ)
      (cubAB_isNormal_of_mem_normReps hρ2) hcls
    subst hρρ
    have hww : w = w2 := by
      have h2 : cubAB_translate (w + -w2) ρ = ρ := by
        rw [cubAB_translate_add, ← ht, ← cubAB_translate_add, add_neg_cancel,
          cubAB_translate_zero]
      have := cubAB_eq_zero_of_translate_eq h0 h2
      rw [← sub_eq_add_neg, sub_eq_zero] at this
      exact this
    subst hww
    obtain ⟨v, hv⟩ := cubAB_verts_nonempty h0
    have h3 : cubAC_lift c (cubAC_shiftProj d L a v) = cubAC_lift c (cubAC_shiftProj d L a2 v) := by
      rw [hw v hv, hw2 v hv]
    have h4 := cubAC_lift_injective c h3
    simp only [cubAC_shiftProj, add_right_inj] at h4
    rw [h4]
  · -- surjectivity
    intro μ hμ hl
    obtain ⟨hμE, hμd, hμα⟩ := cubAC_mem_torusMults.1 hμ
    obtain ⟨c, hgc⟩ := cubAC_exists_gap μ ((cubAA_card_support_le_degree μ).trans_lt
      (by rw [hμd]; exact hα))
    set ν := μ.mapDomain (cubAC_liftBond c) with hνdef
    have hνE := cubAC_toEdge_lift hL hμE hgc
    have hlν : wZ (cubAB_toEdge ν) = wT μ := by
      rw [hνE, hinj _ (cubAC_lift_injective c)]
    have hlν0 : wZ (cubAB_toEdge ν) ≠ 0 := by rwa [hlν]
    obtain ⟨h0, hc⟩ := hconn ν hlν0
    have hαν : cubAB_alpha ν = α := by rw [cubAC_alpha_lift, hμα]
    refine ⟨(cubAB_normalize ν, cubAC_proj d L (cubAB_corner ν)), ?_, ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
      rw [← hαν]
      exact cubAB_normalize_mem_normReps h0 hc
    · simp only
      rw [cubAB_normalize, htrB]
      exact hlν0
    · simp only
      have hsp : cubAC_shiftProj d L (cubAC_proj d L (cubAB_corner ν)) =
          cubAC_proj d L ∘ (· + cubAB_corner ν) := by
        funext v
        simp only [cubAC_shiftProj, Function.comp_apply, cubAC_proj_add]
      rw [cubAC_place, hsp, Sym2.map_comp, Finsupp.mapDomain_comp, ← cubAB_toEdge_translate,
        cubAB_translate_corner_normalize, hνE, ← Finsupp.mapDomain_comp, ← Sym2.map_comp]
      have hid : cubAC_proj d L ∘ cubAC_lift c = id := funext (cubAC_proj_lift c)
      rw [hid, Sym2.map_id, Finsupp.mapDomain_id]
  · -- the weight is preserved
    rintro ⟨ρ, a⟩ hx hl
    obtain ⟨hρ, -⟩ := Finset.mem_product.1 hx
    exact hlam ρ hρ (hconn ρ hl).2 a

/-- **Torus placement, all directions together**: for `L ≥ 3` and `m < L`, the sum of `wT` over
the multiplicities of total degree `m` on the edges of the torus `(ℤ/L)³` is `L³` times the sum
of `wZ` over the normal representatives of total degree `m` of `𝕃_3`. -/
theorem exAI_pl_sum_infraEdges {L : ℕ} [NeZero L] (hL : 3 ≤ L) (m : ℕ) (hm : m < L)
    (wT : (Sym2 (InfraSite L) →₀ ℕ) → ℚ) (wZ : (Sym2 (Fin 3 → ℤ) →₀ ℕ) → ℚ)
    (hinj : ∀ f : InfraSite L → (Fin 3 → ℤ), Function.Injective f →
      ∀ μ : Sym2 (InfraSite L) →₀ ℕ, wZ (μ.mapDomain (Sym2.map f)) = wT μ)
    (htr : ∀ (w : Fin 3 → ℤ) (μ : Sym2 (Fin 3 → ℤ) →₀ ℕ),
      wZ (μ.mapDomain (Sym2.map (· + w))) = wZ μ)
    (hconn : ∀ ν : cubAB_Bond 3 →₀ ℕ, wZ (cubAB_toEdge ν) ≠ 0 → ν ≠ 0 ∧ cubAB_IsConn ν) :
    ∑ μ ∈ (infraEdges L).finsuppAntidiag m, wT μ =
      (L : ℚ) ^ 3 * ∑ α ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag m,
        ∑ ρ ∈ cubAB_normReps 3 α, wZ (cubAB_toEdge ρ) := by
  classical
  rw [← cubAB_torusEdges_three L]
  have hmaps : ∀ μ ∈ (cubAB_torusEdges 3 L).finsuppAntidiag m,
      μ.mapDomain cubAC_torusDir ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag m := by
    intro μ hμ
    obtain ⟨hs, hsupp⟩ := Finset.mem_finsuppAntidiag.1 hμ
    refine Finset.mem_finsuppAntidiag.2 ⟨?_, Finset.subset_univ _⟩
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_mapDomain, ← hs]
    exact (Finset.sum_subset hsupp fun _ _ he ↦ Finsupp.notMem_support_iff.1 he)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαdeg : α.degree = m := by
    rw [Finsupp.degree_eq_sum]
    exact (Finset.mem_finsuppAntidiag.1 hα).1
  rw [← exAI_pl_sum_torusMults hL α (by omega) wT wZ hinj htr hconn, cubAC_torusMults, hαdeg]

end

end Ising3D
