import Ising.Shared.Lattice.GibbsStates.GibbsInfContinuity
import Ising.Shared.Pressure.Convergence.PressureExists
import Ising.Shared.Foundations.EnergyShells
import Ising.Shared.Foundations.BondsDensity

/-!
# The derivative of the pressure below the critical coupling is the energy density
-/

open Filter Topology

namespace Ising3D

/-- The spin product across the bond `(x, d)` is the spin product over the translate by `x` of
the pair `{0, e_d}`. -/
theorem bondSpin_eq_prod_image (x : Site) (d : Fin 3) :
    bondSpin (x, d) = fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site).image (· + x), spin S y := by
  funext S
  have hne : (0 : Site) + x ≠ unitVec d + x := fun h ↦ by
    simpa [unitVec] using congrFun (add_right_cancel h) d
  rw [Finset.image_insert, Finset.image_singleton, Finset.prod_pair hne, zero_add,
    add_comm (unitVec d) x]
  rfl

/-- The translate by `x` of the pair `{0, e_d}` lies in any region containing both ends of the
bond `(x, d)`. -/
theorem image_pair_subset_of_mem {Λ : Finset Site} {x : Site} {d : Fin 3} (hx : x ∈ Λ)
    (hxd : x + unitVec d ∈ Λ) : ({0, unitVec d} : Finset Site).image (· + x) ⊆ Λ := by
  intro y hy
  simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
    Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · simpa using hx
  · simpa [add_comm] using hxd

/-- Ferromagnetic finite-volume correlations are nonnegative. -/
theorem gibbs_prod_spin_nonneg_of_subset {β : ℝ} (hβ : 0 ≤ β) {Λ A : Finset Site}
    (hA : A ⊆ Λ) : 0 ≤ gibbs Λ (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x) := by
  rw [gibbs_eq_graphGibbs]
  exact graphGibbs_prod_spin_nonneg _ _ _ (latticeEdges_valid Λ) (fun _ _ ↦ hβ) A hA

/-- Finite-volume correlations are bounded by `1` in absolute value. -/
theorem abs_gibbs_prod_spin_le_one (Λ A : Finset Site) (β : ℝ) :
    |gibbs Λ (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x)| ≤ 1 := by
  rw [gibbs_eq_graphGibbs]
  exact abs_graphGibbs_prod_spin_le_one _ _ _ A

/-- A finite-volume correlation on a region inside a centred cube is at most the
infinite-volume one. -/
theorem gibbs_le_gibbsInf_of_subset_cube {β : ℝ} (hβ : 0 ≤ β) {Λ A : Finset Site} {n : ℕ}
    (hΛ : Λ ⊆ cube n) (hA : A ⊆ Λ) :
    gibbs Λ (fun _ ↦ β) 0 (fun S ↦ ∏ x ∈ A, spin S x) ≤
      gibbsInf β (fun S ↦ ∏ x ∈ A, spin S x) :=
  ge_of_tendsto (tendsto_gibbs_cube β hβ A) <| (eventually_ge_atTop n).mono fun _ hm ↦
    gibbs_mono_region β hβ (hΛ.trans (cube_subset_cube hm)) A hA

/-- The pair `{0, e_d}` lies in every centred cube of positive side. -/
theorem pair_subset_cube {R : ℕ} (hR : 1 ≤ R) (d : Fin 3) :
    ({0, unitVec d} : Finset Site) ⊆ cube R := by
  intro y hy
  rw [mem_cube_iff_abs_le]
  intro i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · simp
  · simp only [unitVec, Pi.single_apply]
    split_ifs
    · simpa using hR
    · simp

/-- The infinite-volume nearest-neighbour correlation is nonnegative. -/
theorem gibbsInf_pair_nonneg {β : ℝ} (hβ : 0 ≤ β) (d : Fin 3) :
    0 ≤ gibbsInf β (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y) :=
  (gibbs_prod_spin_nonneg_of_subset hβ (pair_subset_cube le_rfl d)).trans
    (gibbs_le_gibbsInf_of_subset_cube hβ subset_rfl (pair_subset_cube le_rfl d))

/-- A bond expectation in a finite region is at most the infinite-volume correlation across a
bond of the same direction. -/
theorem gibbs_bondSpin_le_gibbsInf {β : ℝ} (hβ : 0 ≤ β) {Λ : Finset Site} {x : Site}
    {d : Fin 3} (hx : x ∈ Λ) (hxd : x + unitVec d ∈ Λ) :
    gibbs Λ (fun _ ↦ β) 0 (bondSpin (x, d)) ≤
      gibbsInf β (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y) := by
  obtain ⟨n, hn⟩ := exists_subset_cube Λ
  rw [bondSpin_eq_prod_image, ← gibbsInf_image_add β hβ _ x]
  exact gibbs_le_gibbsInf_of_subset_cube hβ hn (image_pair_subset_of_mem hx hxd)

/-- A bond expectation in a box dominates the cube correlation across a bond of the same
direction when the cube translated to the bond fits into the box. -/
theorem gibbs_cube_le_gibbs_box_bondSpin {β : ℝ} (hβ : 0 ≤ β) {L : Fin 3 → ℕ} {R : ℕ}
    (hR : 1 ≤ R) {x : Site} (hx : (cube R).image (· + x) ⊆ box L) (d : Fin 3) :
    gibbs (cube R) (fun _ ↦ β) 0 (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y) ≤
      gibbs (box L) (fun _ ↦ β) 0 (bondSpin (x, d)) := by
  rw [bondSpin_eq_prod_image, ← gibbs_image_add (cube R) β _ x]
  exact gibbs_mono_region β hβ hx _ (Finset.image_subset_image (pair_subset_cube hR d))

/-- A cube of radius `R` centred at a site at distance more than `R` from the boundary of a
box lies in the box. -/
theorem cube_image_add_subset_box {L : Fin 3 → ℕ} {R : ℕ} {x : Site}
    (hx : x ∈ Fintype.piFinset fun i ↦ Finset.Ico (R : ℤ) (L i - R)) :
    (cube R).image (· + x) ⊆ box L := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
  rw [mem_cube_iff_abs_le] at hz
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hx ⊢
  intro i
  have h1 := hx i
  have h2 := abs_le.1 (hz i)
  simp only [Pi.add_apply]
  omega

/-- A sum over the bonds of a box, split by direction. -/
theorem sum_bonds_box_eq_sum_dir (L : Fin 3 → ℕ) (g : Bond → ℝ) :
    ∑ b ∈ bonds (box L), g b =
      ∑ d : Fin 3, ∑ x ∈ (box L).filter (fun x ↦ x + unitVec d ∈ box L), g (x, d) := by
  rw [bonds, Finset.sum_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_filter]

/-- In direction `d`, the bond expectations of a box add up to at most `|box L|` times the
infinite-volume correlation across a bond. -/
theorem sum_dir_le_mul_card {β : ℝ} (hβ : 0 ≤ β) (L : Fin 3 → ℕ) (d : Fin 3) :
    ∑ x ∈ (box L).filter (fun x ↦ x + unitVec d ∈ box L),
        gibbs (box L) (fun _ ↦ β) 0 (bondSpin (x, d)) ≤
      gibbsInf β (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y) *
        ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
  set e := gibbsInf β (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y)
  calc _ ≤ ∑ _x ∈ (box L).filter (fun x ↦ x + unitVec d ∈ box L), e :=
        Finset.sum_le_sum fun x hx ↦
          gibbs_bondSpin_le_gibbsInf hβ (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
    _ = ((box L).filter (fun x ↦ x + unitVec d ∈ box L)).card * e := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((box L).card : ℝ) * e :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _)
          (gibbsInf_pair_nonneg hβ d)
    _ = _ := by rw [card_box, mul_comm]

/-- In direction `d`, the bond expectations of a box add up to at least the number
`∏ i (L i - 2R)` of sites at distance more than `R` from the boundary, times the cube
correlation across a bond. -/
theorem mul_card_le_sum_dir {β : ℝ} (hβ : 0 ≤ β) (L : Fin 3 → ℕ) {R : ℕ} (hR : 1 ≤ R)
    (d : Fin 3) :
    gibbs (cube R) (fun _ ↦ β) 0 (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y) *
        ((∏ i, (L i - 2 * R) : ℕ) : ℝ) ≤
      ∑ x ∈ (box L).filter (fun x ↦ x + unitVec d ∈ box L),
        gibbs (box L) (fun _ ↦ β) 0 (bondSpin (x, d)) := by
  set G : Finset Site := Fintype.piFinset fun i ↦ Finset.Ico (R : ℤ) (L i - R)
  have hcard : G.card = ∏ i, (L i - 2 * R) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Int.card_Ico]
    omega
  have hsub : G ⊆ (box L).filter (fun x ↦ x + unitVec d ∈ box L) := by
    intro x hx
    have h := cube_image_add_subset_box hx
    have h0 : (0 : Site) ∈ cube R := pair_subset_cube hR d (by simp)
    have h1 : unitVec d ∈ cube R := pair_subset_cube hR d (by simp)
    refine Finset.mem_filter.2 ⟨?_, ?_⟩
    · simpa using h (Finset.mem_image_of_mem (· + x) h0)
    · simpa [add_comm] using h (Finset.mem_image_of_mem (· + x) h1)
  calc _ = ∑ _x ∈ G, gibbs (cube R) (fun _ ↦ β) 0
        (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
    _ ≤ ∑ x ∈ G, gibbs (box L) (fun _ ↦ β) 0 (bondSpin (x, d)) :=
        Finset.sum_le_sum fun x hx ↦
          gibbs_cube_le_gibbs_box_bondSpin hβ hR (cube_image_add_subset_box hx) d
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ ?_
        rw [bondSpin_eq_prod_image]
        exact gibbs_prod_spin_nonneg_of_subset hβ
          (image_pair_subset_of_mem (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2)

/-- The fraction `∏ i (L i - k) / |box L|` of sites far from the boundary tends to `1`. -/
theorem tendsto_prod_sub_div_card_box (k : ℕ) :
    Tendsto (fun L : Fin 3 → ℕ ↦
      ((∏ i, (L i - k) : ℕ) : ℝ) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h : ∀ i : Fin 3, Tendsto (fun L : Fin 3 → ℕ ↦ ((L i - k : ℕ) : ℝ) / (L i : ℝ)) atTop
      (𝓝 1) := fun i ↦ (tendsto_natSub_div_self_real k).comp
    (tendsto_atTop_atTop.2 fun n ↦ ⟨fun _ ↦ n, fun _ hL ↦ hL i⟩)
  have h3 := tendsto_finsetProd Finset.univ fun i _ ↦ h i
  rw [Finset.prod_const_one] at h3
  refine h3.congr fun L ↦ ?_
  rw [← card_box L, card_box_eq_prod, Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]

/-- In each direction, the bond expectations of a box per site converge to the
infinite-volume correlation across a bond. -/
theorem tendsto_sum_dir_box_div {β : ℝ} (hβ : 0 ≤ β) (d : Fin 3) :
    Tendsto (fun L : Fin 3 → ℕ ↦
        (∑ x ∈ (box L).filter (fun x ↦ x + unitVec d ∈ box L),
          gibbs (box L) (fun _ ↦ β) 0 (bondSpin (x, d))) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (gibbsInf β (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y))) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ Eventually.of_forall fun L ↦ ?_⟩
  · obtain ⟨R, hR1, hRa⟩ := ((eventually_ge_atTop 1).and
      ((tendsto_order.1 (tendsto_gibbs_cube β hβ _)).1 a ha)).exists
    have ht := (tendsto_prod_sub_div_card_box (2 * R)).const_mul (gibbs (cube R) (fun _ ↦ β) 0
      (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y))
    rw [mul_one] at ht
    filter_upwards [(tendsto_order.1 ht).1 a hRa] with L hL
    refine hL.trans_le ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_card_le_sum_dir hβ L hR1 d) (Nat.cast_nonneg _)
  · exact (div_le_of_le_mul₀ (Nat.cast_nonneg _) (gibbsInf_pair_nonneg hβ d)
      (sum_dir_le_mul_card hβ L d)).trans_lt ha

/-- The infinite-volume energy density is the sum of the three nearest-neighbour
correlations. -/
theorem gibbsInf_energyAt_zero_eq_sum {β : ℝ} (hβ : 0 ≤ β) :
    gibbsInf β (energyAt 0) =
      ∑ d : Fin 3, gibbsInf β (fun S ↦ ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y) := by
  have e : energyAt 0 = fun S ↦ ∑ d : Fin 3, ∏ y ∈ ({0, unitVec d} : Finset Site), spin S y := by
    funext S
    simp only [energyAt, zero_add]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.prod_pair fun h ↦ by simpa [unitVec] using congrFun h.symm d]
  rw [e]
  exact gibbsInf_eq_of_tendsto
    (tendsto_gibbs_cube_finset_sum β Finset.univ _ _ fun d _ ↦ tendsto_gibbs_cube β hβ _)

/-- The derivative of the finite-volume pressure converges to the infinite-volume energy
density. -/
theorem tendsto_sum_bonds_gibbs_box_div {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun L : Fin 3 → ℕ ↦
        (∑ b ∈ bonds (box L), gibbs (box L) (fun _ ↦ β) 0 (bondSpin b)) /
          ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (gibbsInf β (energyAt 0))) := by
  rw [gibbsInf_energyAt_zero_eq_sum hβ]
  refine (tendsto_finsetSum Finset.univ fun d _ ↦ tendsto_sum_dir_box_div hβ d).congr
    fun L ↦ ?_
  rw [← Finset.sum_div, sum_bonds_box_eq_sum_dir]

/-- The derivative in `β` of the finite-volume pressure of a box is continuous. -/
theorem continuous_sum_bonds_gibbs_box_div (L : Fin 3 → ℕ) :
    Continuous fun s : ℝ ↦ (∑ b ∈ bonds (box L), gibbs (box L) (fun _ ↦ s) 0 (bondSpin b)) /
      ((L 0 * L 1 * L 2 : ℕ) : ℝ) :=
  (continuous_finsetSum _ fun b _ ↦ continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_gibbs (box L) (bondSpin b) s).continuousAt).div_const _

/-- The derivative in `β` of the finite-volume pressure of a box is bounded by `3`. -/
theorem abs_sum_bonds_gibbs_box_div_le (L : Fin 3 → ℕ) (s : ℝ) :
    |(∑ b ∈ bonds (box L), gibbs (box L) (fun _ ↦ s) 0 (bondSpin b)) /
      ((L 0 * L 1 * L 2 : ℕ) : ℝ)| ≤ 3 := by
  rw [abs_div, Nat.abs_cast]
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) ?_
  calc |∑ b ∈ bonds (box L), gibbs (box L) (fun _ ↦ s) 0 (bondSpin b)|
      ≤ ∑ b ∈ bonds (box L), |gibbs (box L) (fun _ ↦ s) 0 (bondSpin b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ bonds (box L), (1 : ℝ) := Finset.sum_le_sum fun b _ ↦ by
        rw [bondSpin_eq_prod_image]
        exact abs_gibbs_prod_spin_le_one _ _ _
    _ = (bonds (box L)).card := by simp
    _ ≤ 3 * ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by exact_mod_cast card_bonds_box_le_three_mul L

/-- The fundamental theorem of calculus for the finite-volume pressure of a box. -/
theorem log_partitionFn_box_div_sub_eq_integral (L : Fin 3 → ℕ) (a b : ℝ) :
    Real.log (partitionFn (box L) (fun _ ↦ b) 0) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) -
        Real.log (partitionFn (box L) (fun _ ↦ a) 0) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) =
      ∫ s in a..b, (∑ c ∈ bonds (box L), gibbs (box L) (fun _ ↦ s) 0 (bondSpin c)) /
        ((L 0 * L 1 * L 2 : ℕ) : ℝ) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hasDerivAt_log_partitionFn (box L) s).div_const _)
    ((continuous_sum_bonds_gibbs_box_div L).intervalIntegrable a b)).symm

/-- For nonnegative couplings, the increment of the pressure is the integral of the
infinite-volume energy density. -/
theorem isoPressure_sub_eq_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    isoPressure b - isoPressure a = ∫ s in a..b, gibbsInf s (energyAt 0) := by
  have h1 := ((tendsto_pressure (fun _ ↦ b) 0).sub (tendsto_pressure (fun _ ↦ a) 0)).congr
    fun L ↦ log_partitionFn_box_div_sub_eq_integral L a b
  have h2 := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 3)
    (Eventually.of_forall fun L ↦ (continuous_sum_bonds_gibbs_box_div L).aestronglyMeasurable)
    (Eventually.of_forall fun L ↦ Eventually.of_forall fun s _ ↦ by
      rw [Real.norm_eq_abs]
      exact abs_sum_bonds_gibbs_box_div_le L s)
    intervalIntegrable_const
    (Eventually.of_forall fun s hs ↦ tendsto_sum_bonds_gibbs_box_div (by
      rcases Set.mem_uIoc.1 hs with h | h <;> linarith [h.1]))
    (l := atTop) (μ := MeasureTheory.volume) (a := a) (b := b)
  exact tendsto_nhds_unique h1 h2

/-- The infinite-volume energy density is continuous in `β` on `[0, β_c)`. -/
theorem continuousOn_gibbsInf_energyAt :
    ContinuousOn (fun s : ℝ ↦ gibbsInf s (energyAt 0)) (Set.Ico 0 criticalCoupling) :=
  (continuousOn_finsetSum Finset.univ fun d _ ↦
    continuousOn_gibbsInf_prod_spin {0, unitVec d}).congr fun _ hs ↦
      gibbsInf_energyAt_zero_eq_sum hs.1

/-- Below the critical coupling the pressure is differentiable, with derivative the energy
density `⟨ε₀⟩_β`. -/
theorem hasDerivAt_isoPressure {β : ℝ} (hβ : 0 < β) (h : β < criticalCoupling) :
    HasDerivAt isoPressure (gibbsInf β (energyAt 0)) β := by
  have hcont := continuousOn_gibbsInf_energyAt
  have hβ₁ : (0 : ℝ) ≤ β / 2 := by positivity
  have hint : IntervalIntegrable (fun s ↦ gibbsInf s (energyAt 0)) MeasureTheory.volume
      (β / 2) β := by
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Ico hβ₁ h
  have hd := intervalIntegral.integral_hasDerivAt_right hint
    ((hcont.mono Set.Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo β ⟨hβ, h⟩)
    (hcont.continuousAt (mem_of_superset (Ioo_mem_nhds hβ h) Set.Ioo_subset_Ico_self))
  refine (hd.const_add (isoPressure (β / 2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hβ] with b hb
  rw [← isoPressure_sub_eq_integral hβ₁ (le_of_lt hb)]
  ring

end Ising3D
