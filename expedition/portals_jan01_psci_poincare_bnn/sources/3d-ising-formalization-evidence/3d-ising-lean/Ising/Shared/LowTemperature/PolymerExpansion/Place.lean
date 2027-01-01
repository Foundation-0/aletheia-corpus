import Ising.Shared.LowTemperature.PolymerExpansion.Definitions

/-!
# The exact placement count of a translation class (audit entry COp3, first part)

Lines 1140-1146 and 1151 of `manuscript/ising_obstructions_combined.tex`: for a translation
class `C` of tuples of polymers whose union `U` has coordinate spans `s_x, s_y, s_z`, the exact
placement count in the cube is `N_L(C) = (L - s_x)₊ (L - s_y)₊ (L - s_z)₊`, and
`N_L(C)/L³ → 1`.

* `combQL_place_exact`: for a nonempty finite `U ⊆ ℤ³`, the number of translation vectors
  `a ∈ ℤ³` with `U + a ⊆ Λ_L` is `combQL_placeCount U L = ∏_d (L - s_d)₊` (two distinct
  vectors give distinct translates: there is no nonzero translational stabiliser of a finite
  nonempty support, `combQL_translate_injective`).
* `combQL_place_exact_tuple`: the same for the translates of a tuple of sets.
* `combQL_place_eq_lowTM_place`: for a normalised cluster this is the number `lowTM_place` used
  in `LowTGasLimit.lean` (where only `(L - n)³ ≤ N_L ≤ L³` was stated).
* `combQL_tendsto_placeCount`: `N_L / L³ → 1`.

The grouped formula for `[V^m] log Ξ_L` is stated in `CombQLGroup.lean`.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

/-- The span is the difference of the largest and the smallest coordinate. -/
theorem combQL_span_eq (d : Fin 3) {U : Finset Site} (hU : U.Nonempty) :
    (combQL_span d U : ℤ) = U.sup' hU (fun v ↦ v d) - U.inf' hU (fun v ↦ v d) := by
  obtain ⟨v, hv⟩ := hU
  have h1 : U.inf' ⟨v, hv⟩ (fun v ↦ v d) ≤ v d := Finset.inf'_le (fun v : Site ↦ v d) hv
  have h2 : v d ≤ U.sup' ⟨v, hv⟩ (fun v ↦ v d) := Finset.le_sup' (fun v : Site ↦ v d) hv
  have hne : U.Nonempty := ⟨v, hv⟩
  simp only [combQL_span, hne, ↓reduceDIte]
  omega

/-- A translate of a nonempty finite set lies in `Λ_L` iff the translation vector lies in the
box `∏_d [-min_d, L - max_d)`. -/
theorem combQL_image_add_subset_cube_iff {U : Finset Site} (hU : U.Nonempty) {L : ℕ}
    {a : Site} : U.image (· + a) ⊆ lowT_cube L ↔
      ∀ d : Fin 3, -(U.inf' hU fun v ↦ v d) ≤ a d ∧ a d < L - U.sup' hU fun v ↦ v d := by
  constructor
  · intro h d
    obtain ⟨x, hx, hxinf⟩ := Finset.exists_mem_eq_inf' hU fun v : Site ↦ v d
    obtain ⟨y, hy, hysup⟩ := Finset.exists_mem_eq_sup' hU fun v : Site ↦ v d
    have h1 := lowTA_mem_cube.1 (h (Finset.mem_image_of_mem _ hx)) d
    have h2 := lowTA_mem_cube.1 (h (Finset.mem_image_of_mem _ hy)) d
    simp only [Pi.add_apply] at h1 h2
    rw [hxinf, hysup]
    omega
  · intro h w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    refine lowTA_mem_cube.2 fun d ↦ ?_
    have h1 : U.inf' hU (fun v ↦ v d) ≤ v d := Finset.inf'_le (fun v : Site ↦ v d) hv
    have h2 : v d ≤ U.sup' hU (fun v ↦ v d) := Finset.le_sup' (fun v : Site ↦ v d) hv
    have := h d
    simp only [Pi.add_apply]
    omega

/-- **No translational stabiliser** (l.1146): distinct translation vectors give distinct
translates of a nonempty finite set. -/
theorem combQL_translate_injective {U : Finset Site} (hU : U.Nonempty) :
    Function.Injective fun a : Site ↦ U.image (· + a) := by
  intro a a' h
  funext d
  have key : ∀ b b' : Site, U.image (· + b) = U.image (· + b') → b' d ≤ b d := by
    intro b b' hb
    obtain ⟨x, hx, hxinf⟩ := Finset.exists_mem_eq_inf' hU fun v : Site ↦ v d
    have hmem : x + b ∈ U.image (· + b') := hb ▸ Finset.mem_image_of_mem _ hx
    obtain ⟨y, hy, hyb⟩ := Finset.mem_image.1 hmem
    have h1 : U.inf' hU (fun v ↦ v d) ≤ y d := Finset.inf'_le (fun v : Site ↦ v d) hy
    rw [hxinf] at h1
    have h2 := congrFun hyb d
    simp only [Pi.add_apply] at h2
    omega
  exact le_antisymm (key a' a h.symm) (key a a' h)

/-- **The exact placement count** (l.1142-1145). For a nonempty finite set `U` of sites with
coordinate spans `s_x, s_y, s_z`, the number of translation vectors `a` with `U + a ⊆ Λ_L` is
`(L - s_x)₊ (L - s_y)₊ (L - s_z)₊`. -/
theorem combQL_place_exact (U : Finset Site) (hU : U.Nonempty) (L : ℕ) :
    {a : Site | U.image (· + a) ⊆ lowT_cube L}.ncard = combQL_placeCount U L := by
  have hset : {a : Site | U.image (· + a) ⊆ lowT_cube L} =
      ((Fintype.piFinset fun d : Fin 3 ↦ Finset.Ico (-(U.inf' hU fun v ↦ v d))
        ((L : ℤ) - U.sup' hU fun v ↦ v d) : Finset Site) : Set Site) := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Ico]
    exact combQL_image_add_subset_cube_iff hU
  rw [hset, Set.ncard_coe_finset, Fintype.card_piFinset, combQL_placeCount]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  have hs := combQL_span_eq d hU
  rw [Int.card_Ico]
  omega

/-- **The exact placement count of a tuple** (l.1142-1145): the number of translation vectors
`a` moving every member of the tuple `γ` into `Λ_L` is `(L - s_x)₊ (L - s_y)₊ (L - s_z)₊`, with
the coordinate spans of the union of the tuple. -/
theorem combQL_place_exact_tuple {n : ℕ} (γ : Fin n → Finset Site)
    (hU : (Finset.univ.biUnion γ).Nonempty) (L : ℕ) :
    {a : Site | ∀ i, (γ i).image (· + a) ⊆ lowT_cube L}.ncard =
      combQL_placeCount (Finset.univ.biUnion γ) L := by
  rw [← combQL_place_exact _ hU L]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.1 hv
    exact h i (Finset.mem_image_of_mem _ hvi)
  · intro h i w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
    exact h (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hv⟩))

/-- For a normalised cluster the exact placement count is the number of translates inside the
cube used in `LowTGasLimit.lean`. -/
theorem combQL_place_eq_lowTM_place {n : ℕ} {T₀ : Finset Site} (hT₀ : T₀ ∈ normClusters n)
    (L : ℕ) : lowTM_place T₀ L = combQL_placeCount T₀ L := by
  obtain ⟨-, hzero⟩ := Finset.mem_filter.1 hT₀
  have hU : T₀.Nonempty := by
    obtain ⟨x, hx, -⟩ := hzero 0
    exact ⟨x, hx⟩
  rw [← combQL_place_exact T₀ hU L, lowTM_place, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro h
  refine lowTA_mem_cube.2 fun d ↦ ?_
  obtain ⟨x, hx, hx0⟩ := hzero d
  have := lowTA_mem_cube.1 (h (Finset.mem_image_of_mem _ hx)) d
  simp only [Pi.add_apply, hx0, zero_add] at this
  exact this

/-- **`N_L / L³ → 1`** (l.1151): the normalised placement count of every finite set tends to
`1`. -/
theorem combQL_tendsto_placeCount (U : Finset Site) :
    Tendsto (fun L : ℕ ↦ (combQL_placeCount U L : ℝ) / (L : ℝ) ^ 3) atTop (𝓝 1) := by
  have hfac : ∀ s : ℕ, Tendsto (fun L : ℕ ↦ ((L - s : ℕ) : ℝ) / (L : ℝ)) atTop (𝓝 1) := by
    intro s
    have h1 : Tendsto (fun L : ℕ ↦ 1 - (s : ℝ) / L) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (s : ℝ)).const_sub 1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (s + 1)] with L hL
    have hL0 : (L : ℝ) ≠ 0 := by
      have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      exact this.ne'
    rw [one_sub_div hL0, Nat.cast_sub (by omega)]
  have hprod : Tendsto (fun L : ℕ ↦ ∏ d : Fin 3, ((L - combQL_span d U : ℕ) : ℝ) / (L : ℝ))
      atTop (𝓝 (∏ _d : Fin 3, (1 : ℝ))) :=
    tendsto_finsetProd _ fun d _ ↦ hfac (combQL_span d U)
  rw [Finset.prod_const_one] at hprod
  refine hprod.congr fun L ↦ ?_
  rw [combQL_placeCount, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

end Ising3D
