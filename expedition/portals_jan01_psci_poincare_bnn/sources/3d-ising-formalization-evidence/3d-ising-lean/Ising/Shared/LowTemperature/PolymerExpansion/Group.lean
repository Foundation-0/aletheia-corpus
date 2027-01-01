import Ising.Shared.LowTemperature.PolymerExpansion.GroupGeom

/-!
# The connected-graph series grouped by translation classes (audit entry COp3, second part)

Lines 1140-1151 of `manuscript/ising_obstructions_combined.tex`: grouping `lt:eq:mayer` into the
finite list of translation classes `C` of contributing tuples,

`[V^m] log Ξ_L / L³ = Σ_C (N_L(C)/L³) (φ(C)/n(C)!) Q^{Σ_i A(γ_i)}`,
`N_L(C) = (L - s_x)₊ (L - s_y)₊ (L - s_z)₊`, and `N_L(C)/L³ → 1`.

A translation class is represented by its normalised member (`combQL_classes n e`: the
`n`-tuples of polymers inside `[0, d(m))³` whose union touches the three coordinate planes, with
exponent `e = (a, m)`); tuples with `φ = 0` are kept in the index set and contribute `0`.

* `combQL_grp_card_place`: the translation vectors moving a normalised representative `γ₀`
  into `Λ_L` form a subset of `Λ_L` with `N_L(γ₀)` elements (`combQL_place_exact_tuple`).
* `combQL_grp_mayerTerm_eq`: for each tuple length `n`, the `n`-th term of `lt:eq:mayer` is
  `Σ_{γ₀ ∈ classes} N_L(γ₀) φ(γ₀)/n!`.
* `combQL_grouped` (proved from `combQL_mayer`, `CombQLMayerLT.lean`, and the previous item):
  `[Q^a V^m] log Ξ_L = Σ_{1 ≤ n ≤ m/2} Σ_{γ ∈ classes} N_L(γ) φ(γ)/n!`; dividing by `L³` gives
  the displayed formula of the tex.
* `combQL_freeEnergy_coeff` (proved from it and `combQL_tendsto_placeCount`): the limit
  `[Q^a V^m] 𝓕_LT = Σ_{1 ≤ n ≤ m/2} Σ_{γ ∈ classes} φ(γ)/n!`, i.e.
  `A_m(Q) = Σ_C (φ(C)/n(C)!) Q^{Σ_i A(γ_i)}`.

**Proof of `combQL_grouped`.** For fixed `n`, the sum over the tuples of polymers of `Λ_L` with
exponent `e` is regrouped exactly as `lowTM_sum_powerset_box` (`LowTGasLimit.lean`) regroups
subsets of the box, by `Finset.sum_bij_ne_zero` from the pairs `(γ₀, a)`, `γ₀ ∈ combQL_classes n e`
and `a ∈ Λ_L` with `γ₀ + a ⊆ Λ_L`, to the tuple `i ↦ (γ₀ i).image (· + a)`; the geometric
ingredients are in `CombQLGroupGeom.lean`.
1. Translation invariance of `combQL_inc`, `combQL_ursell`, `lowTM_expo` and of connectedness.
2. Injectivity: every representative touches the three coordinate planes and lies in the
   positive octant, so the translated tuple determines `a` and then `γ₀`.
3. Surjectivity on tuples with `φ ≠ 0`: a connected graph on the indices with incompatible
   members on its edges makes the union `U` nearest-neighbour connected; `|U| ≤ d(m)` by
   `lowT_allSet_bounds` and superadditivity of `d`, and a connected set of `k` sites has
   coordinate spans `< k` (a shortest path), so the tuple translated by minus the minimal
   coordinates of `U` is a representative.
4. The fibre over `γ₀` has `combQL_placeCount (⋃ γ₀) L` elements.

Classes whose span exceeds `L` have `N_L = 0` (truncated subtraction) and an empty fibre; the
tuple length `0` contributes nothing on either side.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

/-- For a normalised representative `γ₀` of a translation class, the translation vectors moving
every member of `γ₀` into `Λ_L` form a subset of `Λ_L` with `N_L(γ₀)` elements. -/
theorem combQL_grp_card_place {n : ℕ} {e : Fin 2 →₀ ℕ} {γ₀ : Fin n → Finset Site}
    (hγ₀ : γ₀ ∈ combQL_classes n e) (L : ℕ) :
    ((lowT_cube L).filter fun a ↦ ∀ i, (γ₀ i).image (· + a) ⊆ lowT_cube L).card =
      combQL_placeCount (Finset.univ.biUnion γ₀) L := by
  have hmem := Finset.mem_filter.1 hγ₀
  obtain ⟨i, v, hv, -⟩ := hmem.2.2 0
  have hU : (Finset.univ.biUnion γ₀).Nonempty :=
    ⟨v, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hv⟩⟩
  rw [← combQL_place_exact_tuple γ₀ hU L, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro h
  refine lowTA_mem_cube.2 fun d ↦ ?_
  obtain ⟨j, x, hx, hx0⟩ := hmem.2.2 d
  have := lowTA_mem_cube.1 (h j (Finset.mem_image_of_mem _ hx)) d
  simp only [Pi.add_apply, hx0, zero_add] at this
  exact this

/-- **The `n`-th term of the connected-graph series grouped by translation classes**:
`(1/n!) Σ_{γ ⊆ Λ_L} φ(γ) = Σ_{γ₀} N_L(γ₀) φ(γ₀)/n!`, the sums over the ordered `n`-tuples of
polymers of `Λ_L` with exponent `e` and over their normalised translation representatives. -/
theorem combQL_grp_mayerTerm_eq (L n : ℕ) (e : Fin 2 →₀ ℕ) :
    combQL_mayerTerm L n e = ∑ γ ∈ combQL_classes n e,
      (combQL_placeCount (Finset.univ.biUnion γ) L : ℚ) *
        ((combQL_ursell combQL_inc γ : ℚ) / n.factorial) := by
  classical
  have hrhs : ∑ γ ∈ combQL_classes n e, (combQL_placeCount (Finset.univ.biUnion γ) L : ℚ) *
      ((combQL_ursell combQL_inc γ : ℚ) / n.factorial) =
      1 / (n.factorial : ℚ) * ∑ γ ∈ combQL_classes n e,
        (combQL_placeCount (Finset.univ.biUnion γ) L : ℚ) * (combQL_ursell combQL_inc γ : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by ring
  rw [hrhs, combQL_mayerTerm]
  congr 1
  have hsig : ∑ γ₀ ∈ combQL_classes n e,
      (combQL_placeCount (Finset.univ.biUnion γ₀) L : ℚ) * (combQL_ursell combQL_inc γ₀ : ℚ) =
      ∑ p ∈ (combQL_classes n e).sigma fun γ₀ ↦
        (lowT_cube L).filter fun a ↦ ∀ i, (γ₀ i).image (· + a) ⊆ lowT_cube L,
        (combQL_ursell combQL_inc (fun i ↦ (p.1 i).image (· + p.2)) : ℚ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun γ₀ hγ₀ ↦ ?_
    simp only [combQL_grp_ursell_image_add]
    rw [Finset.sum_const, nsmul_eq_mul, combQL_grp_card_place hγ₀ L]
  rw [hsig]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ fun i ↦ (p.1 i).image (· + p.2)) ?_ ?_ ?_
    fun _ _ _ ↦ rfl
  · rintro ⟨γ₀, a⟩ hp -
    obtain ⟨hγ₀, ha⟩ := Finset.mem_sigma.1 hp
    have hγ₀' := Finset.mem_filter.1 hγ₀
    have ha' := (Finset.mem_filter.1 ha).2
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ ?_, ?_⟩
    · exact combQL_grp_image_add_mem_polymers a (Fintype.mem_piFinset.1 hγ₀'.1 i) (ha' i)
    · simp only [lowTM_expo_image_add]
      exact hγ₀'.2.1
  · rintro ⟨γ₁, a₁⟩ h₁ - ⟨γ₂, a₂⟩ h₂ - h
    simp only [Finset.mem_sigma] at h₁ h₂
    dsimp only at h
    have hmin : ∀ T T' : Fin n → Finset Site, T ∈ combQL_classes n e →
        T' ∈ combQL_classes n e → ∀ b b' : Site,
        (fun i ↦ (T i).image (· + b)) = (fun i ↦ (T' i).image (· + b')) → ∀ d, b' d ≤ b d := by
      intro T T' hT hT' b b' hb d
      obtain ⟨i, x, hx, hx0⟩ := (Finset.mem_filter.1 hT).2.2 d
      have hx' : x + b - b' ∈ T' i := by
        rw [← mem_image_add_iff, ← congrFun hb i, mem_image_add_iff, add_sub_cancel_right]
        exact hx
      have := (lowTA_mem_cube.1 ((combQL_mem_polymers.1
        (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hT').1 i)).1 hx') d).1
      simp only [Pi.sub_apply, Pi.add_apply] at this
      omega
    have ha : a₁ = a₂ := funext fun d ↦
      le_antisymm (hmin _ _ h₂.1 h₁.1 _ _ h.symm d) (hmin _ _ h₁.1 h₂.1 _ _ h d)
    subst ha
    have hT : γ₁ = γ₂ := funext fun i ↦
      Finset.image_injective (add_left_injective a₁) (congrFun h i)
    subst hT
    rfl
  · intro γ hγ hw
    obtain ⟨hγL, he⟩ := Finset.mem_filter.1 hγ
    have hpoly : ∀ i, γ i ⊆ lowT_cube L ∧
        (blockRed_cubicGraph.induce (γ i : Set Site)).Connected := fun i ↦
      combQL_mem_polymers.1 (Fintype.mem_piFinset.1 hγL i)
    have hφ : combQL_ursell combQL_inc γ ≠ 0 := fun h0 ↦ hw (by rw [h0, Int.cast_zero])
    obtain ⟨H, hH, hinc⟩ := combQL_grp_exists_graph hφ
    have hU := combQL_grp_connected_biUnion γ H hH (fun i ↦ (hpoly i).2) hinc
    have hUne := magGerm_nonempty_of_connected hU
    have hcard := combQL_grp_card_biUnion_le γ
      (fun i ↦ magGerm_nonempty_of_connected (hpoly i).2) he
    have hmemU : ∀ i, ∀ y ∈ γ i, y ∈ Finset.univ.biUnion γ := fun i y hy ↦
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hy⟩
    obtain ⟨a, ha_le, ha_mem⟩ : ∃ a : Site, (∀ y ∈ Finset.univ.biUnion γ, ∀ d, a d ≤ y d) ∧
        ∀ d, ∃ z ∈ Finset.univ.biUnion γ, z d = a d := by
      refine ⟨fun d ↦ (Finset.univ.biUnion γ).inf' hUne fun x ↦ x d, fun y hy d ↦
        Finset.inf'_le (fun x : Site ↦ x d) hy, fun d ↦ ?_⟩
      obtain ⟨z, hz, h⟩ := Finset.exists_mem_eq_inf' hUne fun x : Site ↦ x d
      exact ⟨z, hz, h.symm⟩
    have hback : ∀ i, ((γ i).image (· + -a)).image (· + a) = γ i := fun i ↦ by
      rw [Finset.image_image]
      simp [Function.comp_def]
    have hγ₀ : (fun i ↦ (γ i).image (· + -a)) ∈ combQL_classes n e := by
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ combQL_mem_polymers.2
        ⟨?_, combQL_grp_connected_image_add _ (hpoly i).2⟩, ?_, fun d ↦ ?_⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
        refine lowTA_mem_cube.2 fun d ↦ ?_
        obtain ⟨z, hz, hza⟩ := ha_mem d
        have h1 := ha_le x (hmemU i x hx) d
        have h2 := combQL_grp_coord_lt_card hU (hmemU i x hx) hz d
        simp only [Pi.add_apply, Pi.neg_apply]
        omega
      · simp only [lowTM_expo_image_add]
        exact he
      · obtain ⟨z, hz, hza⟩ := ha_mem d
        obtain ⟨i, -, hzi⟩ := Finset.mem_biUnion.1 hz
        exact ⟨i, z + -a, Finset.mem_image_of_mem _ hzi, by simp [hza]⟩
    refine ⟨⟨fun i ↦ (γ i).image (· + -a), a⟩,
      Finset.mem_sigma.2 ⟨hγ₀, Finset.mem_filter.2 ⟨?_, fun i ↦ ?_⟩⟩, ?_, ?_⟩
    · refine lowTA_mem_cube.2 fun d ↦ ?_
      obtain ⟨z, hz, hza⟩ := ha_mem d
      have hzL := lowTA_mem_cube.1 ((Finset.biUnion_subset.2 fun i _ ↦ (hpoly i).1) hz) d
      rw [hza] at hzL
      exact hzL
    · rw [hback]
      exact (hpoly i).1
    · dsimp only
      simp only [hback]
      exact_mod_cast hφ
    · funext i
      exact hback i

/-- **The connected-graph series grouped by translation classes** (l.1147-1150): the
coefficient of `Q^a V^m` in `log Ξ_L` is `Σ_C N_L(C) φ(C)/n(C)!` over the translation classes
`C` of ordered tuples of polymers with `Σ_i A(γ_i) = a`, `Σ_i B(γ_i) = m`, with the exact
placement count `N_L(C) = (L - s_x)₊ (L - s_y)₊ (L - s_z)₊` of the union of the tuple. -/
theorem combQL_grouped (L : ℕ) (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (lowT_logXi L) =
      ∑ n ∈ Finset.Icc 1 (e 1 / 2), ∑ γ ∈ combQL_classes n e,
        (combQL_placeCount (Finset.univ.biUnion γ) L : ℚ) *
          ((combQL_ursell combQL_inc γ : ℚ) / n.factorial) := by
  rw [combQL_mayer]
  exact Finset.sum_congr rfl fun n _ ↦ combQL_grp_mayerTerm_eq L n e

/-- **The limit of the grouped formula** (l.1151: "this proves the polynomial limit"): the
coefficient of `Q^a V^m` of the formal reduced pressure is `Σ_C φ(C)/n(C)!` over the translation
classes of ordered tuples of polymers with exponent `(a, m)`. -/
theorem combQL_freeEnergy_coeff (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e lowT_freeEnergy =
      ∑ n ∈ Finset.Icc 1 (e 1 / 2), ∑ γ ∈ combQL_classes n e,
        (combQL_ursell combQL_inc γ : ℚ) / n.factorial := by
  have h1 := lowT_coeff_tendsto e
  have h3 : Tendsto (fun L : ℕ ↦ ∑ n ∈ Finset.Icc 1 (e 1 / 2), ∑ γ ∈ combQL_classes n e,
      (combQL_placeCount (Finset.univ.biUnion γ) L : ℝ) / (L : ℝ) ^ 3 *
        ((combQL_ursell combQL_inc γ : ℝ) / n.factorial)) atTop
      (𝓝 (∑ n ∈ Finset.Icc 1 (e 1 / 2), ∑ γ ∈ combQL_classes n e,
        1 * ((combQL_ursell combQL_inc γ : ℝ) / n.factorial))) :=
    tendsto_finsetSum _ fun n _ ↦ tendsto_finsetSum _ fun γ _ ↦
      (combQL_tendsto_placeCount _).mul_const _
  simp only [one_mul] at h3
  have h2 : Tendsto (fun L : ℕ ↦
      ((MvPowerSeries.coeff e (lowT_logXi L) / (L : ℚ) ^ 3 : ℚ) : ℝ)) atTop
      (𝓝 (∑ n ∈ Finset.Icc 1 (e 1 / 2), ∑ γ ∈ combQL_classes n e,
        (combQL_ursell combQL_inc γ : ℝ) / n.factorial)) := by
    refine h3.congr fun L ↦ ?_
    rw [combQL_grouped]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun γ _ ↦ by ring
  have h := tendsto_nhds_unique h1 h2
  have hcast : ((∑ n ∈ Finset.Icc 1 (e 1 / 2), ∑ γ ∈ combQL_classes n e,
      (combQL_ursell combQL_inc γ : ℚ) / n.factorial : ℚ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 (e 1 / 2), ∑ γ ∈ combQL_classes n e,
        (combQL_ursell combQL_inc γ : ℝ) / n.factorial := by
    push_cast
    rfl
  exact_mod_cast h.trans hcast.symm

end Ising3D
