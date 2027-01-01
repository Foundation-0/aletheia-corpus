import Ising.Shared.Criticality.Peierls.Separate

/-!
# Peierls argument, part 4: the two-point function of a cube is at least `1/2` for `β ≥ 5`

`peierlsContours n k` is the finite family of the connected edge boundaries, inside the cube of
radius `n`, of the sets of sites separating `0` from `k e₀`.

* `peierls_sum_disagree_le` (union bound + flip bound): the total weight of the configurations
  with `σ₀ ≠ σ_{k e₀}` is at most `Σ_F exp (-2 β |F|)` times the partition function, the sum
  running over the contours.
* `card_peierlsContours_le` (localisation + lattice-animal bound): there are at most
  `2 ℓ · 81 ^ (2 (ℓ - 1))` contours of size `ℓ`, uniformly in `n` and `k`.
* `peierls_sum_contours_le`: for `β ≥ 5` the contour sum is at most `1/4`.
* `peierls_gibbs_ge_half`: hence `⟨σ₀ σ_{k e₀}⟩ ≥ 1/2` in every cube of radius `n ≥ k`.
-/

namespace Ising3D

open Classical in
/-- The contours of the cube of radius `n` for the pair of sites `0`, `k e₀`: the bond sets which
are connected in the proximity graph and are the edge boundary of a set of sites separating `0`
from `k e₀`. -/
noncomputable def peierlsContours (n k : ℕ) : Finset (Finset (Site × Fin 3)) :=
  (bonds (cube n)).powerset.filter fun F ↦
    (peierlsGraph.induce (F : Set (Site × Fin 3))).Connected ∧
      ∃ A ⊆ cube n, peierlsCut (cube n) A = F ∧ ¬ ((0 : Site) ∈ A ↔ k • unitVec 0 ∈ A)

/-- Membership in the family of contours. -/
theorem mem_peierlsContours {n k : ℕ} {F : Finset (Site × Fin 3)} :
    F ∈ peierlsContours n k ↔ (peierlsGraph.induce (F : Set (Site × Fin 3))).Connected ∧
      ∃ A ⊆ cube n, peierlsCut (cube n) A = F ∧ ¬ ((0 : Site) ∈ A ↔ k • unitVec 0 ∈ A) := by
  classical
  simp only [peierlsContours, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨-, A, -, rfl, -⟩
  exact peierlsCut_subset_bonds _ _

/-- **Counting contours.** There are at most `2 ℓ · 81 ^ (2 (ℓ - 1))` contours of size `ℓ`,
uniformly in the cube and in the distance `k`. -/
theorem card_peierlsContours_le {n k : ℕ} (hk : k ≤ n) (ℓ : ℕ) :
    ((peierlsContours n k).filter fun F ↦ F.card = ℓ).card ≤ 2 * ℓ * 81 ^ (2 * (ℓ - 1)) := by
  classical
  have hsub : ((peierlsContours n k).filter fun F ↦ F.card = ℓ) ⊆
      (peierlsLocal n k ℓ).biUnion fun b ↦
        ((peierlsContours n k).filter fun F ↦ F.card = ℓ).filter fun F ↦ b ∈ F := by
    intro F hF
    obtain ⟨hF1, hF2⟩ := Finset.mem_filter.1 hF
    obtain ⟨-, A, -, rfl, hsep⟩ := mem_peierlsContours.1 hF1
    obtain ⟨b, hb, hbF⟩ := peierls_exists_mem_local hk hsep
    rw [hF2] at hb
    exact Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_filter.2 ⟨hF, hbF⟩⟩
  calc ((peierlsContours n k).filter fun F ↦ F.card = ℓ).card
      ≤ ((peierlsLocal n k ℓ).biUnion fun b ↦
          ((peierlsContours n k).filter fun F ↦ F.card = ℓ).filter fun F ↦ b ∈ F).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ b ∈ peierlsLocal n k ℓ,
          (((peierlsContours n k).filter fun F ↦ F.card = ℓ).filter fun F ↦ b ∈ F).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ peierlsLocal n k ℓ, 81 ^ (2 * (ℓ - 1)) := Finset.sum_le_sum fun b _ ↦
        ottPolymer_card_animals_le_of_degree peierlsGraph peierlsGraph_degree_le b ℓ _
          fun γ hγ ↦ by
            obtain ⟨hγ1, hbγ⟩ := Finset.mem_filter.1 hγ
            obtain ⟨hγ2, hcard⟩ := Finset.mem_filter.1 hγ1
            exact ⟨hbγ, hcard, (mem_peierlsContours.1 hγ2).1⟩
    _ = (peierlsLocal n k ℓ).card * 81 ^ (2 * (ℓ - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * ℓ * 81 ^ (2 * (ℓ - 1)) := Nat.mul_le_mul_right _ (card_peierlsLocal_le hk ℓ)

/-- **Union bound.** The total weight of the configurations of the cube with different spins at
`0` and at `k e₀` is at most the contour sum `Σ_F exp (-2 β |F|)` times the partition
function. -/
theorem peierls_sum_disagree_le {n k : ℕ} (hk : k ≤ n) (β : ℝ) :
    ∑ S ∈ (cube n).powerset.filter (fun S ↦ ¬ ((0 : Site) ∈ S ↔ k • unitVec 0 ∈ S)),
        boltzmann (cube n) (fun _ ↦ β) 0 S ≤
      (∑ F ∈ peierlsContours n k, Real.exp (-2 * β * F.card)) *
        partitionFn (cube n) (fun _ ↦ β) 0 := by
  classical
  have hpos : ∀ T : Finset Site, 0 ≤ boltzmann (cube n) (fun _ ↦ β) 0 T := fun T ↦
    (Real.exp_pos _).le
  have hite : ∀ (S : Finset Site) (F : Finset (Site × Fin 3)),
      0 ≤ if F ⊆ peierlsCut (cube n) S then boltzmann (cube n) (fun _ ↦ β) 0 S else 0 :=
    fun S F ↦ by
      split_ifs
      · exact hpos S
      · exact le_rfl
  calc ∑ S ∈ (cube n).powerset.filter (fun S ↦ ¬ ((0 : Site) ∈ S ↔ k • unitVec 0 ∈ S)),
        boltzmann (cube n) (fun _ ↦ β) 0 S
      ≤ ∑ S ∈ (cube n).powerset.filter (fun S ↦ ¬ ((0 : Site) ∈ S ↔ k • unitVec 0 ∈ S)),
          ∑ F ∈ peierlsContours n k,
            if F ⊆ peierlsCut (cube n) S then boltzmann (cube n) (fun _ ↦ β) 0 S else 0 := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        obtain ⟨hSΛ, hsep⟩ := Finset.mem_filter.1 hS
        obtain ⟨A, hA, hAS, hsepA, hconn⟩ :=
          peierls_exists_separating_cut hk _ S (Finset.mem_powerset.1 hSΛ) le_rfl hsep
        have hmem : peierlsCut (cube n) A ∈ peierlsContours n k :=
          mem_peierlsContours.2 ⟨hconn, A, hA, rfl, hsepA⟩
        calc boltzmann (cube n) (fun _ ↦ β) 0 S
            = if peierlsCut (cube n) A ⊆ peierlsCut (cube n) S then
                boltzmann (cube n) (fun _ ↦ β) 0 S else 0 := by
              simp only [hAS, ↓reduceIte]
          _ ≤ _ := Finset.single_le_sum
              (f := fun F ↦ if F ⊆ peierlsCut (cube n) S then
                boltzmann (cube n) (fun _ ↦ β) 0 S else 0)
              (fun F _ ↦ hite S F) hmem
    _ ≤ ∑ S ∈ (cube n).powerset, ∑ F ∈ peierlsContours n k,
          if F ⊆ peierlsCut (cube n) S then boltzmann (cube n) (fun _ ↦ β) 0 S else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ ↦
          Finset.sum_nonneg fun F _ ↦ hite S F
    _ = ∑ F ∈ peierlsContours n k,
          ∑ S ∈ (cube n).powerset.filter (fun S ↦ F ⊆ peierlsCut (cube n) S),
            boltzmann (cube n) (fun _ ↦ β) 0 S := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun F _ ↦ (Finset.sum_filter _ _).symm
    _ ≤ ∑ F ∈ peierlsContours n k,
          Real.exp (-2 * β * F.card) * partitionFn (cube n) (fun _ ↦ β) 0 := by
        refine Finset.sum_le_sum fun F hF ↦ ?_
        obtain ⟨-, A, hA, rfl, -⟩ := mem_peierlsContours.1 hF
        exact peierls_flip_bound (cube n) A hA β
    _ = (∑ F ∈ peierlsContours n k, Real.exp (-2 * β * F.card)) *
          partitionFn (cube n) (fun _ ↦ β) 0 := (Finset.sum_mul _ _ _).symm

/-- A finite geometric sum of ratio `2/3`. -/
theorem peierls_geom_sum (N : ℕ) :
    ∑ m ∈ Finset.range N, (2 / 3 : ℝ) ^ m = 3 - 3 * (2 / 3) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- **The Peierls series.** If `3⁹ r ≤ 1`, then `Σ_ℓ 2 ℓ · 81 ^ (2 (ℓ - 1)) · r ^ ℓ ≤ 1/4`. -/
theorem peierls_series_le {r : ℝ} (hr0 : 0 ≤ r) (hr : 19683 * r ≤ 1) (N : ℕ) :
    ∑ ℓ ∈ Finset.range N, ((2 * ℓ * 81 ^ (2 * (ℓ - 1)) : ℕ) : ℝ) * r ^ ℓ ≤ 1 / 4 := by
  have hterm : ∀ m : ℕ, ((2 * (m + 1) * 81 ^ (2 * (m + 1 - 1)) : ℕ) : ℝ) * r ^ (m + 1) ≤
      2 * r * (2 / 3) ^ m := by
    intro m
    have h1 : ((m : ℝ) + 1) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have e1 : (81 : ℝ) ^ (2 * m) = 6561 ^ m := by
      rw [pow_mul]
      norm_num
    have h2 : ((m : ℝ) + 1) * (6561 * r) ^ m ≤ 2 ^ m * (6561 * r) ^ m :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (2 : ℝ) ^ m * (6561 * r) ^ m = (13122 * r) ^ m := by
      rw [← mul_pow]
      ring_nf
    have h4 : (13122 * r) ^ m ≤ (2 / 3 : ℝ) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    calc ((2 * (m + 1) * 81 ^ (2 * (m + 1 - 1)) : ℕ) : ℝ) * r ^ (m + 1)
        = 2 * r * (((m : ℝ) + 1) * (6561 * r) ^ m) := by
          rw [Nat.add_sub_cancel]
          push_cast
          rw [e1, mul_pow, pow_succ]
          ring
      _ ≤ 2 * r * (2 / 3) ^ m :=
          mul_le_mul_of_nonneg_left (h2.trans (h3.trans_le h4)) (by positivity)
  calc ∑ ℓ ∈ Finset.range N, ((2 * ℓ * 81 ^ (2 * (ℓ - 1)) : ℕ) : ℝ) * r ^ ℓ
      ≤ ∑ ℓ ∈ Finset.range (N + 1), ((2 * ℓ * 81 ^ (2 * (ℓ - 1)) : ℕ) : ℝ) * r ^ ℓ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
          fun ℓ _ _ ↦ by positivity
    _ = ∑ m ∈ Finset.range N,
          ((2 * (m + 1) * 81 ^ (2 * (m + 1 - 1)) : ℕ) : ℝ) * r ^ (m + 1) := by
        rw [Finset.sum_range_succ']
        simp
    _ ≤ ∑ m ∈ Finset.range N, 2 * r * (2 / 3) ^ m := Finset.sum_le_sum fun m _ ↦ hterm m
    _ = 2 * r * (3 - 3 * (2 / 3) ^ N) := by rw [← Finset.mul_sum, peierls_geom_sum]
    _ ≤ 2 * r * 3 := mul_le_mul_of_nonneg_left (by
        have : (0 : ℝ) ≤ (2 / 3) ^ N := by positivity
        linarith) (by positivity)
    _ ≤ 1 / 4 := by linarith

/-- `e¹⁰ ≥ 3⁹`. -/
theorem peierls_exp_ten_ge : (19683 : ℝ) ≤ Real.exp 10 := by
  have h1 : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h2 : (2.7 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
  rw [h1]
  refine le_trans ?_ h2
  norm_num

/-- **The contour sum is small.** For `β ≥ 5` the sum of `exp (-2 β |F|)` over the contours is at
most `1/4`, uniformly in the cube and in the distance `k`. -/
theorem peierls_sum_contours_le {n k : ℕ} (hk : k ≤ n) {β : ℝ} (hβ : 5 ≤ β) :
    ∑ F ∈ peierlsContours n k, Real.exp (-2 * β * F.card) ≤ 1 / 4 := by
  classical
  set r : ℝ := Real.exp (-2 * β) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : 19683 * r ≤ 1 := by
    have h1 : r ≤ Real.exp (-10) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-10) * Real.exp 10 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have h3 := peierls_exp_ten_ge
    have h4 : 0 < Real.exp (-10) := Real.exp_pos _
    nlinarith
  have hexp : ∀ F : Finset (Site × Fin 3), Real.exp (-2 * β * F.card) = r ^ F.card := by
    intro F
    rw [hr, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hmaps : ∀ F ∈ peierlsContours n k, F.card ∈ Finset.range ((bonds (cube n)).card + 1) := by
    intro F hF
    obtain ⟨-, A, -, rfl, -⟩ := mem_peierlsContours.1 hF
    exact Finset.mem_range.2 (Nat.lt_succ_of_le
      (Finset.card_le_card (peierlsCut_subset_bonds _ _)))
  calc ∑ F ∈ peierlsContours n k, Real.exp (-2 * β * F.card)
      = ∑ F ∈ peierlsContours n k, r ^ F.card := Finset.sum_congr rfl fun F _ ↦ hexp F
    _ = ∑ ℓ ∈ Finset.range ((bonds (cube n)).card + 1),
          ∑ F ∈ (peierlsContours n k).filter (fun F ↦ F.card = ℓ), r ^ F.card :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ ℓ ∈ Finset.range ((bonds (cube n)).card + 1),
          (((peierlsContours n k).filter fun F ↦ F.card = ℓ).card : ℝ) * r ^ ℓ := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_congr rfl fun F hF ↦ by rw [(Finset.mem_filter.1 hF).2],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ℓ ∈ Finset.range ((bonds (cube n)).card + 1),
          ((2 * ℓ * 81 ^ (2 * (ℓ - 1)) : ℕ) : ℝ) * r ^ ℓ :=
        Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_peierlsContours_le hk ℓ) (pow_nonneg hr0 _)
    _ ≤ 1 / 4 := peierls_series_le hr0 hr1 _

/-- **Peierls bound in finite volume.** For `β ≥ 5` and `k ≤ n`, the free-boundary two-point
function `⟨σ₀ σ_{k e₀}⟩` of the cube of radius `n` is at least `1/2`. -/
theorem peierls_gibbs_ge_half {n k : ℕ} (hk : k ≤ n) {β : ℝ} (hβ : 5 ≤ β) :
    1 / 2 ≤ gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S (k • unitVec 0)) := by
  have hZ := partitionFn_pos (cube n) (fun _ ↦ β) 0
  have hspin : ∀ (S : Finset Site) (x : Site), spin S 0 * spin S x =
      1 - 2 * (if ¬ ((0 : Site) ∈ S ↔ x ∈ S) then 1 else 0) := by
    intro S x
    by_cases h1 : (0 : Site) ∈ S <;> by_cases h2 : x ∈ S <;>
      simp [spin, h1, h2] <;> norm_num
  have hnum : ∑ S ∈ (cube n).powerset, spin S 0 * spin S (k • unitVec 0) *
      boltzmann (cube n) (fun _ ↦ β) 0 S = partitionFn (cube n) (fun _ ↦ β) 0 -
      2 * ∑ S ∈ (cube n).powerset.filter (fun S ↦ ¬ ((0 : Site) ∈ S ↔ k • unitVec 0 ∈ S)),
        boltzmann (cube n) (fun _ ↦ β) 0 S := by
    rw [Finset.sum_filter, partitionFn, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hspin]
    split_ifs <;> ring
  have hbad := (peierls_sum_disagree_le hk β).trans
    (mul_le_mul_of_nonneg_right (peierls_sum_contours_le hk hβ) hZ.le)
  unfold gibbs
  rw [le_div_iff₀ hZ, hnum]
  linarith

end Ising3D
