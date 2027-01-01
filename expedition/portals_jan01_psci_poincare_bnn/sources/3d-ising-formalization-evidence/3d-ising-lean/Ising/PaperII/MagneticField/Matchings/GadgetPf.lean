import Ising.PaperII.MagneticField.Matchings.GadgetMatch
import Ising.PaperII.MagneticField.Matchings.GadgetEntries

/-!
# Stage ExAL (local gadget): unimodularity of the seven-port gadget (tex l.4031)

The eleven consecutive pairs `(0,1), (2,3), …, (20,21)` form the unique perfect matching of the
local graph of the gadget (the local completion of the empty set of active stubs); they are
consecutive in the local ordering and positively oriented. Hence

* `Pf A₀ = 1` and `det A₀ = 1` over every commutative ring (`exAL_Pf_A0`, `exAL_det_A0`);
* `A₀⁻¹` is integral: `A₀` is invertible over `ℤ` with inverse its adjugate, and the inverse
  over any commutative ring (e.g. `ℚ`) is the image of the integer inverse (`exAL_A0_inv`,
  `exAL_A0_inv_map`);
* on the torus, the full skew matrix at `v = q = 0` is the block-diagonal copy of `A₀`, the
  reference matching (the consecutive pairs of every cell) is its unique matching of nonzero
  weight, and `Pf A_L(0, 0) = 1` for every `L ≥ 1` (`exAL_Pf_AL_zero`);
* consequently `Pf A_L` has constant term `1` (`exAL_constantCoeff_Pf_A` over `ℤ[v, q]`,
  `exAL_constantCoeff_Pf_AL` over `R⟦v, q⟧`), and `A_L` is invertible over the two-variable
  formal power series ring `R⟦v, q⟧` of any commutative ring `R` (`exAL_AL_isUnit`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The local matrix `A₀` -/

/-- The entry of `A₀` at a local edge `e`, read upwards, is `1`. -/
theorem exAL_A0_inf_sup (R : Type*) [CommRing R] {e : Sym2 (Fin 22)}
    (he : e ∈ exAL_localEdges) : exAL_A0 R e.inf e.sup = 1 := by
  have hlt : e.inf < e.sup := by
    rcases lt_or_eq_of_le (cubAK_inf_le_sup e) with h | h
    · exact h
    · exfalso
      rw [← cubAI_mk_inf_sup e, h] at he
      exact exAL_diag_notMem _ he
  simp [exAL_A0, cubAI_mk_inf_sup, he, hlt]

/-- The entry of `A₀` at a pair that is not a local edge vanishes. -/
theorem exAL_A0_inf_sup_notMem (R : Type*) [CommRing R] {e : Sym2 (Fin 22)}
    (he : e ∉ exAL_localEdges) : exAL_A0 R e.inf e.sup = 0 := by
  simp [exAL_A0, cubAI_mk_inf_sup, he]

/-- The eleven consecutive pairs form a perfect matching of the twenty-two labels. -/
theorem exAL_refEdges_mem : exAL_refEdges ∈ evenDetMatchings (Fin 22) := by
  have h := (exAL_local_exists ∅ (Finset.empty_subset _) ⟨0, rfl⟩).2
  rw [exAL_localMatch_empty] at h
  refine cubAK_matching_of (fun e he hd ↦ ?_) fun i ↦ ?_
  · exact exAL_localEdges_not_diag e (exAL_refEdges_subset he) hd
  · have := h i
    simpa using this

/-- **The reference matching of the local graph is unique**: a perfect matching of the
twenty-two labels by local edges is the set of the eleven consecutive pairs. -/
theorem exAL_refEdges_unique (M : Finset (Sym2 (Fin 22)))
    (hM : M ∈ evenDetMatchings (Fin 22)) (hsub : M ⊆ exAL_localEdges) : M = exAL_refEdges := by
  have hdeg : ∀ α : Fin 22, (M.filter (fun e ↦ α ∈ e)).card +
      (if α ∈ (∅ : Finset (Fin 22)) then 1 else 0) = 1 := by
    intro α
    rw [cubAK_matching_card hM α]
    rfl
  rw [(exAL_local_unique ∅ (Finset.empty_subset _) M hsub hdeg).1, exAL_localMatch_empty]

/-- The consecutive pairs do not cross. -/
theorem exAL_cr_refEdges : cubAI_cr exAL_refEdges = 0 := by
  decide

/-- **`Pf A₀ = 1`** over every commutative ring (tex l.4031): the consecutive pairs are the
unique perfect matching of the local graph. -/
theorem exAL_Pf_A0 (R : Type*) [CommRing R] : cubAI_Pf (exAL_A0 R) = 1 := by
  rw [cubAK_Pf_eq_single _ exAL_refEdges exAL_refEdges_mem, exAL_cr_refEdges, pow_zero,
    one_mul]
  · exact Finset.prod_eq_one fun e he ↦ exAL_A0_inf_sup R (exAL_refEdges_subset he)
  · intro M hM hne
    by_cases hsub : M ⊆ exAL_localEdges
    · exact absurd (exAL_refEdges_unique M hM hsub) hne
    · obtain ⟨e, he, hne2⟩ := Finset.not_subset.mp hsub
      exact Finset.prod_eq_zero he (exAL_A0_inf_sup_notMem R hne2)

/-- `det A₀ = 1` over every commutative ring. -/
theorem exAL_det_A0 (R : Type*) [CommRing R] : (exAL_A0 R).det = 1 := by
  rw [cubAI_det_eq_Pf_sq _ (exAL_A0_isAlt R), exAL_Pf_A0, one_pow]

/-- `A₀` is invertible over `ℤ`, with inverse its adjugate. -/
theorem exAL_A0_inv :
    IsUnit (exAL_A0 ℤ) ∧ exAL_A0 ℤ * (exAL_A0 ℤ)⁻¹ = 1 ∧ (exAL_A0 ℤ)⁻¹ * exAL_A0 ℤ = 1 ∧
      (exAL_A0 ℤ)⁻¹ = (exAL_A0 ℤ).adjugate := by
  have hd : IsUnit (exAL_A0 ℤ).det := by
    rw [exAL_det_A0]
    exact isUnit_one
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hd, Matrix.mul_nonsing_inv _ hd,
    Matrix.nonsing_inv_mul _ hd, ?_⟩
  rw [Matrix.inv_def, exAL_det_A0, Ring.inverse_one, one_smul]

/-- **`A₀⁻¹` is integral**: over every commutative ring `R` (e.g. `ℚ`) the inverse of `A₀` is
the image of the integer matrix `A₀⁻¹`. -/
theorem exAL_A0_inv_map (R : Type*) [CommRing R] :
    (exAL_A0 R)⁻¹ = ((exAL_A0 ℤ)⁻¹).map (Int.castRingHom R) := by
  apply Matrix.inv_eq_right_inv
  rw [← exAL_A0_map (Int.castRingHom R), ← Matrix.map_mul, exAL_A0_inv.2.1,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-! ### The full matrix at `v = q = 0` -/

/-- `A_L(0, 0)` vanishes on the pairs that are not local edges. -/
theorem exAL_AL_zero_notMem (R : Type*) [CommRing R] {L : ℕ} [NeZero L]
    {e : Sym2 (exAL_Vtx L)} (he : e ∉ exAL_localSet L) :
    exAL_AL R L 0 0 e.inf e.sup = 0 := by
  rw [exAL_AL_zero_apply]
  split_ifs with hs
  · exact exAL_en_A0_notMem R fun hl ↦
      he (by rw [← cubAI_mk_inf_sup e]; exact (exAL_mk_mem_localSet _ _).mpr ⟨hs, hl⟩)
  · rfl

/-- The second label of every consecutive pair is the successor of the first. -/
theorem exAL_refPair_succ : ∀ j : Fin 11,
    ((exAL_refPair j).2 : ℕ) = ((exAL_refPair j).1 : ℕ) + 1 := by
  decide

/-- An element of the reference matching is a pair `{(u, a), (u, b)}` of consecutive labels
`b = a + 1` forming one of the eleven consecutive pairs. -/
theorem exAL_refMatching_elem {L : ℕ} [NeZero L] {e : Sym2 (exAL_Vtx L)}
    (he : e ∈ exAL_refMatching L) :
    ∃ (u : InfraSite L) (a b : Fin 22), s(a, b) ∈ exAL_refEdges ∧ (b : ℕ) = (a : ℕ) + 1 ∧
      e = s(exAL_cell L u a, exAL_cell L u b) := by
  unfold exAL_refMatching at he
  obtain ⟨⟨u, f⟩, hf, rfl⟩ := Finset.mem_image.mp he
  have hf2 := (Finset.mem_product.mp hf).2
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hf2
  exact ⟨u, (exAL_refPair j).1, (exAL_refPair j).2, hf2, exAL_refPair_succ j, rfl⟩

/-- The endpoints of a pair of the reference matching, read upwards: `(u, a) < (u, b)` with
`b = a + 1`. -/
theorem exAL_refMatching_inf_sup {L : ℕ} [NeZero L] {e : Sym2 (exAL_Vtx L)}
    (he : e ∈ exAL_refMatching L) :
    ∃ (u : InfraSite L) (a b : Fin 22), s(a, b) ∈ exAL_refEdges ∧ (b : ℕ) = (a : ℕ) + 1 ∧
      e.inf = exAL_cell L u a ∧ e.sup = exAL_cell L u b := by
  obtain ⟨u, a, b, hab, hb, rfl⟩ := exAL_refMatching_elem he
  have hlt : exAL_cell L u a < exAL_cell L u b := by
    rw [exAL_cell_lt_cell_iff, Fin.lt_def]
    omega
  refine ⟨u, a, b, hab, hb, ?_, ?_⟩
  · rw [Sym2.inf_mk]
    exact min_eq_left hlt.le
  · rw [Sym2.sup_mk]
    exact max_eq_right hlt.le

/-- In the reference matching the two endpoints of a pair have consecutive keys. -/
theorem exAL_refMatching_key {L : ℕ} [NeZero L] {e : Sym2 (exAL_Vtx L)}
    (he : e ∈ exAL_refMatching L) : exAL_key L e.sup = exAL_key L e.inf + 1 := by
  obtain ⟨u, a, b, -, hb, h1, h2⟩ := exAL_refMatching_inf_sup he
  rw [h1, h2]
  simp only [exAL_key, exAL_site_cell, exAL_label_cell]
  omega

/-- On a pair of the reference matching (read upwards) `A_L(0, 0)` has entry `1`. -/
theorem exAL_refMatching_AL (R : Type*) [CommRing R] {L : ℕ} [NeZero L]
    {e : Sym2 (exAL_Vtx L)} (he : e ∈ exAL_refMatching L) :
    exAL_AL R L 0 0 e.inf e.sup = 1 := by
  obtain ⟨u, a, b, hab, hb, h1, h2⟩ := exAL_refMatching_inf_sup he
  rw [h1, h2, exAL_AL_zero_apply]
  simp only [exAL_site_cell, exAL_label_cell, ↓reduceIte]
  have := exAL_A0_inf_sup R (exAL_refEdges_subset hab)
  have hab2 : a < b := by rw [Fin.lt_def]; omega
  rwa [Sym2.inf_mk, Sym2.sup_mk, min_eq_left hab2.le, max_eq_right hab2.le] at this

/-- The pairs of the reference matching do not cross. -/
theorem exAL_cr_refMatching (L : ℕ) [NeZero L] : cubAI_cr (exAL_refMatching L) = 0 := by
  unfold cubAI_cr
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨e, f⟩ hp ⟨h1, h2, -⟩
  have he := exAL_refMatching_key (Finset.mem_product.mp hp).1
  rw [exAL_lt_iff_key] at h1 h2
  omega

/-- **`Pf A_L(0, 0) = 1`** over every commutative ring, for every `L ≥ 1`: the reference
matching is the unique perfect matching of nonzero weight. -/
theorem exAL_Pf_AL_zero (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    cubAI_Pf (exAL_AL R L 0 0) = 1 := by
  have href : exAL_refMatching L ∈ evenDetMatchings (exAL_Vtx L) :=
    (Finset.mem_filter.mp exAL_refMatching_mem_pm).1
  rw [cubAK_Pf_eq_single _ _ href, exAL_cr_refMatching, pow_zero, one_mul]
  · exact Finset.prod_eq_one fun e he ↦ exAL_refMatching_AL R he
  · intro M hM hne
    by_cases hsub : M ⊆ exAL_localSet L
    · exact absurd (exAL_eq_refMatching M hM hsub) hne
    · obtain ⟨e, he, hne2⟩ := Finset.not_subset.mp hsub
      exact Finset.prod_eq_zero he (exAL_AL_zero_notMem R hne2)

/-! ### Invertibility over two-variable formal power series -/

/-- A ring homomorphism killing the weights `v` and `q` sends `Pf A_L(v, q)` to `1`. -/
theorem exAL_Pf_AL_map_zero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (L : ℕ)
    [NeZero L] {v q : R} (hv : f v = 0) (hq : f q = 0) :
    f (cubAI_Pf (exAL_AL R L v q)) = 1 := by
  rw [cubAI_Pf_map, exAL_AL_map, hv, hq, exAL_Pf_AL_zero]

/-- Over `ℤ[v, q]`, `Pf A_L` has constant term `1` (every `L ≥ 1`). -/
theorem exAL_constantCoeff_Pf_A (L : ℕ) [NeZero L] :
    MvPolynomial.constantCoeff (cubAI_Pf (exAL_A L)) = 1 :=
  exAL_Pf_AL_map_zero (MvPolynomial.constantCoeff (R := ℤ) (σ := Fin 2)) L
    (MvPolynomial.constantCoeff_X ℤ 0) (MvPolynomial.constantCoeff_X ℤ 1)

/-- Over the two-variable formal power series ring `R⟦v, q⟧` of a commutative ring `R`,
`Pf A_L(v, q)` has constant term `1` (every `L ≥ 1`). -/
theorem exAL_constantCoeff_Pf_AL (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    MvPowerSeries.constantCoeff (cubAI_Pf (exAL_AL (MvPowerSeries (Fin 2) R) L
      (MvPowerSeries.X 0) (MvPowerSeries.X 1))) = 1 :=
  exAL_Pf_AL_map_zero (MvPowerSeries.constantCoeff (R := R) (σ := Fin 2)) L
    (MvPowerSeries.constantCoeff_X 0) (MvPowerSeries.constantCoeff_X 1)

/-- **Invertibility of `A_L`** over the two-variable formal power series ring `R⟦v, q⟧` of a
commutative ring `R` (every `L ≥ 1`): `Pf A_L` is a unit, `A_L` is invertible, and Mathlib's
`A_L⁻¹` is a two-sided inverse. -/
theorem exAL_AL_isUnit (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    IsUnit (cubAI_Pf (exAL_AL (MvPowerSeries (Fin 2) R) L
      (MvPowerSeries.X 0) (MvPowerSeries.X 1))) ∧
    IsUnit (exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1)) ∧
    exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1) *
      (exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ = 1 ∧
    (exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ *
      exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1) = 1 := by
  have hPf : IsUnit (cubAI_Pf (exAL_AL (MvPowerSeries (Fin 2) R) L
      (MvPowerSeries.X 0) (MvPowerSeries.X 1))) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, exAL_constantCoeff_Pf_AL]
    exact isUnit_one
  have hd : IsUnit (exAL_AL (MvPowerSeries (Fin 2) R) L
      (MvPowerSeries.X 0) (MvPowerSeries.X 1)).det := by
    rw [cubAI_det_eq_Pf_sq _ (exAL_AL_isAlt _ _ _)]
    exact hPf.pow 2
  exact ⟨hPf, (Matrix.isUnit_iff_isUnit_det _).mpr hd, Matrix.mul_nonsing_inv _ hd,
    Matrix.nonsing_inv_mul _ hd⟩

end Ising3D
