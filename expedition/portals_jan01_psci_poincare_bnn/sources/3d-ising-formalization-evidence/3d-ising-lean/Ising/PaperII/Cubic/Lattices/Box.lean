import Ising.PaperII.Cubic.Lattices.Normal

/-!
# Exact box placement and the cube limit (stage AB, Lemma 2.5)

`manuscript/cubic_ising_ams.tex`, Lemma 2.5 (`lem:box-placement`, tex 283-318).

* `cubAB_coeff_logBox`: `[t^α] log P_{C_ℓ}(t) = Σ λ(ν)` over the multiplicities `ν` supported on the
  edges of the box with `α(ν) = α` (the directional specialisation of the per-edge logarithm).
* `cubAB_sum_boxMults`: grouping these `ν` by translation class, each class contributes
  `λ(ν) ∏_i (ℓ_i - s_i(ν))_+` (the number of its translates inside the box).
* `cubAB_box_placement`: the identity `(eq:box-placement)` as a class sum.
* `cubAB_tendsto_cube`: `L^{-d} log P_{C_L}(t) → Φ_d(t)` coefficientwise.
* For `d = 3` the box logarithm is the library's `htLog (box ℓ)` (`cubAB_logBox_three`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-- The multiplicities supported on the bonds of the box `C_ℓ` with directional degrees `α`. -/
def cubAB_boxMults (d : ℕ) (ℓ : Fin d → ℕ) (α : Fin d →₀ ℕ) : Finset (cubAB_Bond d →₀ ℕ) :=
  ((cubAB_boxBonds d ℓ).finsuppAntidiag α.degree).filter fun ν ↦ cubAB_alpha ν = α

/-- Membership in `cubAB_boxMults d ℓ α`. -/
theorem cubAB_mem_boxMults {d : ℕ} {ℓ : Fin d → ℕ} {α : Fin d →₀ ℕ} {ν : cubAB_Bond d →₀ ℕ} :
    ν ∈ cubAB_boxMults d ℓ α ↔
      ν.support ⊆ cubAB_boxBonds d ℓ ∧ ν.degree = α.degree ∧ cubAB_alpha ν = α := by
  simp only [cubAB_boxMults, Finset.mem_filter, Finset.mem_finsuppAntidiag]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h2, by rw [cubAB_degree_eq_sum h2, h1], h3⟩
  · rintro ⟨h2, h1, h3⟩
    exact ⟨⟨by rw [← cubAB_degree_eq_sum h2, h1], h2⟩, h3⟩

/-! ### Directions -/

/-- The direction of the edge `{v, v + e_i}` is `i`. -/
theorem cubAB_dir_edge {d : ℕ} [NeZero d] (b : cubAB_Bond d) : cubAB_dir (cubAB_edge b) = b.2 := by
  unfold cubAB_dir
  split_ifs with h
  · exact congrArg Prod.snd (cubAB_edge_injective d h.choose_spec)
  · exact absurd ⟨b, rfl⟩ h

/-- The directional degrees of `ν` are those of `ν` viewed on edges, read through `cubAB_dir`. -/
theorem cubAB_mapDomain_dir_toEdge {d : ℕ} [NeZero d] (ν : cubAB_Bond d →₀ ℕ) :
    (cubAB_toEdge ν).mapDomain cubAB_dir = cubAB_alpha ν := by
  rw [cubAB_toEdge, ← Finsupp.mapDomain_comp, cubAB_alpha]
  congr 1
  funext b
  exact cubAB_dir_edge b

/-- The support of `ν` on edges is the image of its support on bonds. -/
theorem cubAB_support_toEdge {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) :
    (cubAB_toEdge ν).support = ν.support.image cubAB_edge :=
  Finsupp.mapDomain_support_of_injective (cubAB_edge_injective d) ν

/-- Renaming the variables of `P_E` only depends on the renaming on the edges of `E`. -/
theorem cubAB_rename_P_congr {V τ : Type*} [DecidableEq V] {E : Finset (Sym2 V)}
    {f g : Sym2 V → τ} (h : ∀ e ∈ E, f e = g e) :
    MvPolynomial.rename f (cubAA_P E) = MvPolynomial.rename g (cubAA_P E) := by
  rw [cubAA_P, map_sum, map_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [MvPolynomial.rename_X, MvPolynomial.rename_X,
    h e (Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1 he)]

/-! ### The box logarithm as a sum of connected coefficients -/

/-- `log P_{C_ℓ}(t)` is the directional specialisation `x_e = t_{dir e}` (edges of the box;
`0` for the other variables) of the per-edge logarithm `log P_{C_ℓ}(x)`. -/
theorem cubAB_logBox_eq_subst {d : ℕ} [NeZero d] (ℓ : Fin d → ℕ) :
    cubAB_logBox d ℓ = MvPowerSeries.subst (fun e ↦ if e ∈ cubAB_boxEdges d ℓ then
      (MvPowerSeries.X (cubAB_dir e) : MvPowerSeries (Fin d) ℚ) else 0)
      (cubAA_logP (cubAB_boxEdges d ℓ)) := by
  have ha := cubAA_hasSubst_restrict (cubAB_boxEdges d ℓ)
    (fun e ↦ (MvPowerSeries.X (cubAB_dir e) : MvPowerSeries (Fin d) ℚ))
    fun _ ↦ MvPowerSeries.constantCoeff_X _
  rw [cubAA_subst_logP _ ha, cubAA_aeval_map_P_congr _
    (b := fun e ↦ (MvPowerSeries.X (cubAB_dir e) : MvPowerSeries (Fin d) ℚ))
    fun e he ↦ by simp only [he, ↓reduceIte], cubAB_aeval_X_comp, ← MvPolynomial.map_rename]
  rfl

/-- `[t^α] log P_{C_ℓ}(t) = Σ λ(ν)` over the multiplicities `ν` supported on the bonds of the box
with directional degrees `α`. -/
theorem cubAB_coeff_logBox {d : ℕ} [NeZero d] (ℓ : Fin d → ℕ) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (cubAB_logBox d ℓ) = ∑ ν ∈ cubAB_boxMults d ℓ α, cubAB_lam ν := by
  rw [cubAB_logBox_eq_subst, cubAA_coeff_subst_restrict]
  symm
  refine Finset.sum_nbij' cubAB_toEdge
    (fun μ ↦ Finsupp.comapDomain cubAB_edge μ (cubAB_edge_injective d).injOn) ?_ ?_ ?_ ?_ ?_
  · intro ν hν
    obtain ⟨h1, h2, h3⟩ := cubAB_mem_boxMults.1 (Finset.mem_coe.1 hν)
    have hs : (cubAB_toEdge ν).support ⊆ cubAB_boxEdges d ℓ := by
      rw [cubAB_support_toEdge]
      exact Finset.image_subset_image h1
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_finsuppAntidiag.2 ⟨?_, hs⟩, ?_⟩)
    · rw [← Finset.sum_subset hs fun _ _ he ↦ Finsupp.notMem_support_iff.1 he, ← h2]
      exact Finsupp.degree_mapDomain _ _
    · rw [cubAB_mapDomain_dir_toEdge, h3]
  · intro μ hμ
    obtain ⟨hμ1, hμ2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hμ)
    obtain ⟨hμs, hμsub⟩ := Finset.mem_finsuppAntidiag.1 hμ1
    have hrange : (μ.support : Set (Sym2 (Fin d → ℤ))) ⊆ Set.range cubAB_edge := by
      intro e he
      obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (hμsub he)
      exact ⟨b, rfl⟩
    have hback : cubAB_toEdge (Finsupp.comapDomain cubAB_edge μ
        (cubAB_edge_injective d).injOn) = μ :=
      Finsupp.mapDomain_comapDomain _ (cubAB_edge_injective d) μ hrange
    refine Finset.mem_coe.2 (cubAB_mem_boxMults.2 ⟨?_, ?_, ?_⟩)
    · intro b hb
      rw [Finsupp.comapDomain_support, Finset.mem_preimage] at hb
      obtain ⟨b', hb', hbe⟩ := Finset.mem_image.1 (hμsub hb)
      rwa [← cubAB_edge_injective d hbe]
    · rw [← Finsupp.degree_mapDomain cubAB_edge, ← cubAB_toEdge, hback,
        ← Finset.sum_subset hμsub fun _ _ he ↦ Finsupp.notMem_support_iff.1 he] at *
      rw [← hμs]
      rfl
    · rw [← cubAB_mapDomain_dir_toEdge, hback, hμ2]
  · intro ν _
    exact Finsupp.comapDomain_mapDomain _ (cubAB_edge_injective d) ν
  · intro μ hμ
    obtain ⟨hμ1, -⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hμ)
    obtain ⟨-, hμsub⟩ := Finset.mem_finsuppAntidiag.1 hμ1
    refine Finsupp.mapDomain_comapDomain _ (cubAB_edge_injective d) μ fun e he ↦ ?_
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (hμsub he)
    exact ⟨b, rfl⟩
  · intro ν hν
    obtain ⟨h1, -, -⟩ := cubAB_mem_boxMults.1 (Finset.mem_coe.1 hν)
    refine (cubAA_coeff_logP_eq_lam ?_).symm
    rw [cubAB_support_toEdge]
    exact Finset.image_subset_image h1

/-! ### Counting translates -/

/-- **Grouping by translation class**: `Σ_{ν ⊆ C_ℓ, α(ν) = α} λ(ν) =
Σ_{ρ ∈ normReps α} λ(ρ) ∏_i (ℓ_i - s_i(ρ))_+`; a class with normal representative `ρ` has
exactly `∏_i (ℓ_i - s_i(ρ))_+` translates inside `C_ℓ`, all distinct. -/
theorem cubAB_sum_boxMults {d : ℕ} (ℓ : Fin d → ℕ) (α : Fin d →₀ ℕ) :
    ∑ ν ∈ cubAB_boxMults d ℓ α, cubAB_lam ν =
      ∑ ρ ∈ cubAB_normReps d α, cubAB_lam ρ * ∏ i, ((ℓ i - cubAB_span ρ i : ℕ) : ℚ) := by
  have hR : ∀ ρ ∈ cubAB_normReps d α, cubAB_lam ρ * ∏ i, ((ℓ i - cubAB_span ρ i : ℕ) : ℚ) =
      ∑ v ∈ cubAB_box d (fun i ↦ ℓ i - cubAB_span ρ i), cubAB_lam (cubAB_translate v ρ) := by
    intro ρ _
    simp_rw [cubAB_lam_translate]
    rw [Finset.sum_const, cubAB_card_box, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl hR]
  rw [show (∑ ρ ∈ cubAB_normReps d α, ∑ v ∈ cubAB_box d (fun i ↦ ℓ i - cubAB_span ρ i),
      cubAB_lam (cubAB_translate v ρ)) = ∑ x ∈ (cubAB_normReps d α).sigma
        (fun ρ ↦ cubAB_box d (fun i ↦ ℓ i - cubAB_span ρ i)),
      cubAB_lam (cubAB_translate x.2 x.1) from (Finset.sum_sigma (cubAB_normReps d α)
        (fun ρ ↦ cubAB_box d (fun i ↦ ℓ i - cubAB_span ρ i))
        (fun x ↦ cubAB_lam (cubAB_translate x.2 x.1))).symm]
  refine Finset.sum_bij_ne_zero (fun ν _ _ ↦ ⟨cubAB_normalize ν, cubAB_corner ν⟩) ?_ ?_ ?_ ?_
  · intro ν h1 h2
    obtain ⟨h0, hc, -⟩ := cubAB_conn_even_of_lam_ne_zero h2
    obtain ⟨hs, -, hα⟩ := cubAB_mem_boxMults.1 h1
    refine Finset.mem_sigma.2 ⟨hα ▸ cubAB_normalize_mem_normReps h0 hc, ?_⟩
    rw [← cubAB_translate_subset_boxBonds_iff (cubAB_isNormal_normalize h0)
      (cubAB_normalize_ne_zero h0), cubAB_translate_corner_normalize]
    exact hs
  · intro ν₁ _ _ ν₂ _ _ h
    simp only [Sigma.mk.injEq] at h
    rw [← cubAB_translate_corner_normalize ν₁, ← cubAB_translate_corner_normalize ν₂, h.1,
      eq_of_heq h.2]
  · rintro ⟨ρ, v⟩ hx hl
    obtain ⟨hρ, hv⟩ := Finset.mem_sigma.1 hx
    rw [cubAB_lam_translate] at hl
    have h0 : ρ ≠ 0 := (cubAB_conn_even_of_lam_ne_zero hl).1
    obtain ⟨-, hdeg, hn, hα⟩ := cubAB_mem_normReps.1 hρ
    refine ⟨cubAB_translate v ρ, cubAB_mem_boxMults.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact (cubAB_translate_subset_boxBonds_iff hn h0 ℓ v).2 hv
    · rw [cubAB_degree_translate, hdeg]
    · rw [cubAB_alpha_translate, hα]
    · rwa [cubAB_lam_translate]
    · simp only [cubAB_normalize_translate_normal hn h0, cubAB_corner_translate_normal hn h0]
  · intro ν _ _
    simp only [cubAB_translate_corner_normalize]

open Classical in
/-- **Exact box placement** (Lemma 2.5, eq. `(eq:box-placement)`, tex 283-292): for every box
`C_ℓ`, `log P_{C_ℓ}(t) = Σ_{[ν]} λ(ν) ∏_i (ℓ_i - s_i(ν))_+ ∏_i t_i^{α_i(ν)}`, the sum over the
translation classes of nonempty connected even multiplicities, coefficientwise. -/
theorem cubAB_box_placement {d : ℕ} [NeZero d] (ℓ : Fin d → ℕ) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (cubAB_logBox d ℓ) =
      ∑ᶠ c : cubAB_Orbit d, if cubAB_IsCEClass c ∧ cubAB_orbitAlpha c = α then
        cubAB_orbitLam c * ∏ i, ((ℓ i - cubAB_orbitSpan c i : ℕ) : ℚ) else 0 := by
  rw [cubAB_coeff_logBox, cubAB_sum_boxMults,
    cubAB_finsum_classes α fun s ↦ ∏ i, ((ℓ i - s i : ℕ) : ℚ)]

/-- The box logarithm through the normal representatives:
`[t^α] log P_{C_ℓ}(t) = Σ_{ρ ∈ normReps α} λ(ρ) ∏_i (ℓ_i - s_i(ρ))_+`. -/
theorem cubAB_coeff_logBox_eq_normReps {d : ℕ} [NeZero d] (ℓ : Fin d → ℕ) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (cubAB_logBox d ℓ) =
      ∑ ρ ∈ cubAB_normReps d α, cubAB_lam ρ * ∏ i, ((ℓ i - cubAB_span ρ i : ℕ) : ℚ) := by
  rw [cubAB_coeff_logBox, cubAB_sum_boxMults]

/-- `∏_i (L - s_i)_+ / L^d → 1` as `L → ∞`. -/
theorem cubAB_tendsto_prod_div {d : ℕ} (s : Fin d → ℕ) :
    Tendsto (fun L : ℕ ↦ (∏ i, ((L - s i : ℕ) : ℚ)) / (L : ℚ) ^ d) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℕ ↦ ∏ i, ((L - s i : ℕ) : ℚ) / (L : ℚ)) atTop
      (𝓝 (∏ _i : Fin d, (1 : ℚ))) :=
    tendsto_finsetProd _ fun i _ ↦ tendsto_natSub_div_self (s i)
  rw [Finset.prod_const_one] at h
  refine h.congr fun L ↦ ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Cube limit** (Lemma 2.5, tex 293-297): `lim_{L → ∞} L^{-d} log P_{C_L}(t) = Φ_d(t)`
coefficientwise over `ℚ`. -/
theorem cubAB_tendsto_cube {d : ℕ} [NeZero d] (α : Fin d →₀ ℕ) :
    Tendsto (fun L : ℕ ↦ MvPowerSeries.coeff α (cubAB_logBox d (cubAB_cube d L)) / (L : ℚ) ^ d)
      atTop (𝓝 (MvPowerSeries.coeff α (cubAB_Phi d))) := by
  rw [cubAB_coeff_Phi]
  have h : Tendsto (fun L : ℕ ↦ ∑ ρ ∈ cubAB_normReps d α, cubAB_lam ρ *
      ((∏ i, ((L - cubAB_span ρ i : ℕ) : ℚ)) / (L : ℚ) ^ d)) atTop
      (𝓝 (∑ ρ ∈ cubAB_normReps d α, cubAB_lam ρ * 1)) :=
    tendsto_finsetSum _ fun ρ _ ↦
      (cubAB_tendsto_prod_div fun i ↦ cubAB_span ρ i).const_mul (cubAB_lam ρ)
  simp only [mul_one] at h
  refine h.congr fun L ↦ ?_
  rw [cubAB_coeff_logBox_eq_normReps, Finset.sum_div]
  simp only [mul_div_assoc]
  rfl

/-! ### The cubic lattice: agreement with the library -/

/-- For `d = 3` the box edges are the library's `latticeEdges (box ℓ)`. -/
theorem cubAB_boxEdges_three (ℓ : Fin 3 → ℕ) : cubAB_boxEdges 3 ℓ = latticeEdges (box ℓ) := rfl

/-- For `d = 3` the box sites are the library's `box ℓ`. -/
theorem cubAB_box_three (ℓ : Fin 3 → ℕ) : cubAB_box 3 ℓ = box ℓ := rfl

/-- For `d = 3` the directional box polynomial is the library's `htPolynomial (box ℓ)`. -/
theorem cubAB_boxPoly_three (ℓ : Fin 3 → ℕ) : cubAB_boxPoly 3 ℓ = htPolynomial (box ℓ) := by
  rw [cubAB_boxPoly, ← cubAA_dirSpec_P_eq_htPolynomial, cubAB_boxEdges_three]
  refine cubAB_rename_P_congr fun e he ↦ ?_
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 he
  rw [show s(b.1, b.1 + unitVec b.2) = cubAB_edge b from rfl, cubAB_dir_edge]
  exact (cubAA_dir_bond b.1 b.2).symm

/-- For `d = 3` the box logarithm `log P_{C_ℓ}(t)` is the library's `htLog (box ℓ)`. -/
theorem cubAB_logBox_three (ℓ : Fin 3 → ℕ) : cubAB_logBox 3 ℓ = htLog (box ℓ) := by
  rw [cubAB_logBox, cubAB_boxPoly_three, htLog]

end

end Ising3D
