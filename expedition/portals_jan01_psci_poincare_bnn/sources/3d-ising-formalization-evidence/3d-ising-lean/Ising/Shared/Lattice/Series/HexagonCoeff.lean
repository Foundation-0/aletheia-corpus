import Ising.Shared.Lattice.Series.LowOrder
import Ising.Shared.Lattice.Coefficients.MixedDifference
import Ising.Shared.Foundations.ShiftInvariance

/-!
# A lower bound for the coefficient of `q_x q_y q_z` in the free energy

Every unit cube `x + {0, 1}³` of the lattice carries (at least) four even bond sets with exactly
two bonds in each direction: the skew hexagon `000 → 100 → 110 → 111 → 011 → 001 → 000` and the
three bent rectangles obtained from the two faces at `x` containing the edge `(x, d)` by removing
that edge. Their translates are pairwise distinct, so a box contains at least
`4 ∏ (L i - 1)` even sub-bond-sets with half-monomial `q_x q_y q_z`, and dividing by the volume
gives `4 ≤ [q_x q_y q_z] f`.
-/

open Filter Topology

namespace Ising3D

/-- Four hexagons in the unit cube `{0, 1}³`, each with two bonds in every direction: the skew
hexagon `000 → 100 → 110 → 111 → 011 → 001 → 000` and the three bent rectangles
`plaquette 0 d' d ∆ plaquette 0 d'' d` (the union of the two faces at the origin containing the
edge `(0, d)`, minus that edge), for `d = 2, 0, 1`. -/
def cubeHexagon : Fin 4 → Finset Bond :=
  ![{(![0, 0, 0], 0), (![1, 0, 0], 1), (![1, 1, 0], 2), (![0, 1, 1], 0), (![0, 0, 1], 1),
      (![0, 0, 0], 2)},
    {(![0, 0, 0], 0), (![0, 0, 1], 0), (![1, 0, 0], 2), (![0, 0, 0], 1), (![0, 0, 1], 1),
      (![0, 1, 0], 2)},
    {(![0, 0, 0], 1), (![1, 0, 0], 1), (![0, 1, 0], 0), (![0, 0, 0], 2), (![1, 0, 0], 2),
      (![0, 0, 1], 0)},
    {(![0, 0, 0], 0), (![0, 1, 0], 0), (![1, 0, 0], 1), (![0, 0, 0], 2), (![0, 1, 0], 2),
      (![0, 0, 1], 1)}]

/-- The cube hexagons are even bond sets. -/
theorem isEvenSet_cubeHexagon (j : Fin 4) : IsEvenSet (cubeHexagon j) := by
  have h : ∀ j, ∀ y ∈ sitesOf (cubeHexagon j), Even (bondDegree (cubeHexagon j) y) := by
    decide +kernel
  intro y
  by_cases hy : y ∈ sitesOf (cubeHexagon j)
  · exact h j y hy
  · have h0 : bondDegree (cubeHexagon j) y = 0 := by
      rw [bondDegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro b hb (rfl | rfl)
      · exact hy (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
      · exact hy (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
    rw [h0]
    exact ⟨0, rfl⟩

/-- Each cube hexagon has two bonds in each direction: its half-monomial is `q_x q_y q_z`. -/
theorem halfMonomial_cubeHexagon (j : Fin 4) :
    halfMonomial (cubeHexagon j) =
      Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 := by
  have h : ∀ j i, dirCount (cubeHexagon j) i = 2 := by decide +kernel
  ext i
  simp only [halfMonomial, Finsupp.coe_equivFunOnFinite_symm, h, Finsupp.add_apply,
    Finsupp.single_apply]
  fin_cases i <;> simp

/-- Both endpoints of every bond of a cube hexagon lie in the unit cube `{0, 1}³`. -/
theorem mem_cubeHexagon_bounds {j : Fin 4} {b : Bond} (hb : b ∈ cubeHexagon j) (i : Fin 3) :
    0 ≤ b.1 i ∧ b.1 i ≤ 1 ∧ 0 ≤ (b.1 + unitVec b.2) i ∧ (b.1 + unitVec b.2) i ≤ 1 := by
  have h : ∀ j, ∀ b ∈ cubeHexagon j, ∀ i, 0 ≤ b.1 i ∧ b.1 i ≤ 1 ∧
      0 ≤ (b.1 + unitVec b.2) i ∧ (b.1 + unitVec b.2) i ≤ 1 := by
    decide +kernel
  exact h j b hb i

/-- If two translates of cube hexagons coincide, the translation vectors are ordered: each cube
hexagon has a bond based at coordinate `1` in every direction. -/
theorem le_of_shift_cubeHexagon_eq {j k : Fin 4} {x x' : Site}
    (h : shift x (cubeHexagon j) = shift x' (cubeHexagon k)) (i : Fin 3) : x i ≤ x' i := by
  have hone : ∀ j i, ∃ b ∈ cubeHexagon j, b.1 i = 1 := by decide +kernel
  obtain ⟨c, hc, hci⟩ := hone j i
  have hmem : (c.1 + x, c.2) ∈ shift x' (cubeHexagon k) := by
    rw [← h]
    exact Finset.mem_image_of_mem _ hc
  obtain ⟨c', hc', hcc⟩ := Finset.mem_image.mp hmem
  have h1 := (mem_cubeHexagon_bounds hc' i).2.1
  have h2 := congrFun (congrArg Prod.fst hcc) i
  simp only [Pi.add_apply] at h2
  omega

/-- The translates of the four cube hexagons are pairwise distinct. -/
theorem shift_cubeHexagon_injective :
    Function.Injective fun p : Fin 4 × Site ↦ shift p.2 (cubeHexagon p.1) := by
  rintro ⟨j, x⟩ ⟨k, x'⟩ h
  have h' : shift x (cubeHexagon j) = shift x' (cubeHexagon k) := h
  have hx : x = x' := funext fun i ↦
    le_antisymm (le_of_shift_cubeHexagon_eq h' i) (le_of_shift_cubeHexagon_eq h'.symm i)
  subst hx
  have hdist : ∀ j k, cubeHexagon j = cubeHexagon k → j = k := by decide +kernel
  rw [hdist j k (shift_injective x h')]

/-- A translate `x + cube hexagon` lies in the box as soon as `0 ≤ x i` and `x i + 1 < L i`. -/
theorem shift_cubeHexagon_subset_bonds_box (L : Fin 3 → ℕ) (j : Fin 4) {x : Site}
    (hx : ∀ i, 0 ≤ x i ∧ x i < ((L i - 1 : ℕ) : ℤ)) :
    shift x (cubeHexagon j) ⊆ bonds (box L) := by
  intro b hb
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
  simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, mem_box]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have h1 := mem_cubeHexagon_bounds hc i
    have h2 := hx i
    simp only [Pi.add_apply]
    omega
  · have h1 := mem_cubeHexagon_bounds hc i
    have h2 := hx i
    simp only [Pi.add_apply] at h1 ⊢
    omega

/-- A box contains at least `4 ∏ (L i - 1)` even sub-bond-sets with half-monomial `q_x q_y q_z`:
the translates of the four cube hexagons by the sites `x` with `0 ≤ x i < L i - 1`. -/
theorem four_mul_prod_le_card_filter_hex (L : Fin 3 → ℕ) :
    4 * ∏ i, (L i - 1) ≤ ((evenSubsets (bonds (box L))).filter
      (halfMonomial · = Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1)).card := by
  set T : Finset Site := Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) ((L i - 1 : ℕ) : ℤ)
    with hT
  have hcard : ((Finset.univ : Finset (Fin 4)) ×ˢ T).card = 4 * ∏ i, (L i - 1) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hT, Fintype.card_piFinset]
    simp
  rw [← hcard, ← Finset.card_image_of_injective _ shift_cubeHexagon_injective]
  refine Finset.card_le_card fun E hE ↦ ?_
  obtain ⟨⟨j, x⟩, hx, rfl⟩ := Finset.mem_image.mp hE
  have hxT : ∀ i, 0 ≤ x i ∧ x i < ((L i - 1 : ℕ) : ℤ) := by
    have := (Finset.mem_product.mp hx).2
    rw [hT, Fintype.mem_piFinset] at this
    simpa only [Finset.mem_Ico] using this
  refine Finset.mem_filter.mpr ⟨mem_evenSubsets.mpr ⟨shift_cubeHexagon_subset_bonds_box L j hxT,
    (isEvenSet_shift x _).mpr (isEvenSet_cubeHexagon j)⟩, ?_⟩
  rw [halfMonomial_shift, halfMonomial_cubeHexagon]

/-- The coefficient of `q_x q_y q_z` in `f` is at least `4`: each unit cube carries (at least)
four hexagons with two bonds in each direction. -/
theorem four_le_coeff_hex_htFreeEnergy :
    (4 : ℚ) ≤ MvPowerSeries.coeff
      (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) htFreeEnergy := by
  set m : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 with hm
  have hm0 : m ≠ 0 := fun h ↦ by simpa [hm] using DFunLike.congr_fun h 0
  have hdeg : m.degree ≤ 3 := by simp [hm]
  obtain ⟨s, w, -, hsw⟩ := coeff_logSeries_box m
  have ha := tendsto_coeff_htLog_box m s w hsw
  rw [coeff_htFreeEnergy_eq_sum m s w hsw]
  have hb : Tendsto (fun L : Fin 3 → ℕ ↦
      4 * ((∏ d, ((L d - 1 : ℕ) : ℚ)) / ((L 0 * L 1 * L 2 : ℕ) : ℚ))) atTop (𝓝 (4 * 1)) :=
    (tendsto_prod_sub_div_box fun _ ↦ 1).const_mul 4
  rw [mul_one] at hb
  refine le_of_tendsto_of_tendsto' hb ha fun L ↦ ?_
  rw [coeff_two_smul_htLog, coeff_logSeries_eq_coeff_halfSeries _ hm0 hdeg, coeff_halfSeries,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast four_mul_prod_le_card_filter_hex L

end Ising3D
