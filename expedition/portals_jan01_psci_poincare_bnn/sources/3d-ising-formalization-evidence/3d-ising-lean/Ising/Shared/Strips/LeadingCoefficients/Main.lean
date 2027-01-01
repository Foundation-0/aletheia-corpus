import Ising.Shared.Strips.LeadingCoefficients.Anchor
import Ising.Shared.Anisotropic.Poles.SeedBound

/-!
# The leading coefficient of the slices as a count of hard-core hop paths in the plane

Let `ζ` be a primitive `r`-th root of unity, `r ≥ 2`, `j + k = (2r - 1) + l`, and `R` a rational
function whose expansion at `q = 0` is the slice `R_{j,k}` of the free energy. The value at `ζ`
of `(1 - q^r)^(2l + 1) R` is

* `slice_htFreeEnergy_hopLead_paths` (path form): the sum over the canonical seeds `A`
  (`hopLead_seeds r`) and the hard-core paths `ms` of length `2l` from `A` of the coefficient of
  `t^{2k}` in `hopLead_pathPoly ζ A ms`;
* `slice_htFreeEnergy_hopLead` (count form): for every finite set `𝒯` of states that contains
  the final states of these paths (those with an all-odd spanning tree suffice),
  `Σ_{A, J} Σ_{B ∈ 𝒯, J'} a_J(ζ) a_{J'}(ζ) · hopHardCount h v A B`
  with `J`, `J'` all-odd spanning trees of `A`, `B`, `h = 2j - n₁(J) - n₁(J')` and
  `v = 2k - n₂(J) - n₂(J')` (terms with a negative `h` or `v` are absent);
* `slice_htFreeEnergy_hopLead_ends`, `slice_htFreeEnergy_hopLead_window`: the same with the
  explicit finite sets `hopLead_ends r (2l)` (the final states themselves) and
  `hopLead_window r (2l)` (the `2r`-subsets of `[-2l, 2r - 1 + 2l]²`);
* `slice_htFreeEnergy_hopLead_eq_zero`, `slice_htFreeEnergy_hopLead_eq_zero'`: the value is `0`
  for `r ≥ 2k + 2` and for `r ≥ 2j + 2` (seed bound);
* `slice_htFreeEnergy_hopLead_zero`: for `l = 0` the value is `Σ_A treePairAmp ζ A (2k)` over
  the canonical seeds.

Nothing here depends on a box or on `N`.
-/

open Finset
open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### The path form -/

/-- **The leading coefficient of the slices, path form.** For a primitive `r`-th root of unity
`ζ`, `r ≥ 2`, `j + k = (2r - 1) + l` and every rational function `R` whose expansion at `q = 0`
is `R_{j,k}`: the value at `ζ` of `(1 - q^r)^(2l + 1) R` is the sum over the canonical seeds
`A` and the hard-core paths `ms` of length `2l` from `A` in the plane of the coefficient of
`t^{2k}` in the path weight `treePoly(A) · t^{#vertical moves} · treePoly(end)`. -/
theorem slice_htFreeEnergy_hopLead_paths {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 2 ≤ r) {j k l : ℕ} (hjk : j + k = 2 * r - 1 + l) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) * R) =
      ∑ A ∈ hopLead_seeds r, ∑ ms ∈ hopHardPaths (2 * l) A,
        (hopLead_pathPoly ζ A ms).coeff (2 * k) := by
  rw [slice_htFreeEnergy_lead hζ hr hjk (N := 4 * r + 4 * l) (by omega) (by omega) R hR,
    hopLead_mixedDifference_bondDirLead r ζ (n := 2 * l) (M := 2 * j + 2 * k) (by omega),
    hopLead_sum_boxHistories r ζ (2 * l) (2 * k) (by omega) (by omega)]

/-! ### Coefficients of the path weight -/

/-- The coefficient of `t^K` in the path weight: the pairs of trees of the initial and of the
final state with `K` vertical bonds in total, the vertical moves included. -/
theorem hopLead_coeff_pathPoly (z : ℂ) (A : Finset (ℤ × ℤ)) (ms : List ((ℤ × ℤ) × HopDir))
    (K : ℕ) :
    (hopLead_pathPoly z A ms).coeff K =
      ∑ J ∈ hopLead_trees A, ∑ J' ∈ hopLead_trees (hopHardEnd A ms),
        if dirCount J 2 + hopVNum (ms.map Prod.snd) + dirCount J' 2 = K then
          ratEval z (bondAmp J) * ratEval z (bondAmp J') else 0 := by
  rw [hopLead_pathPoly, hopLead_treePoly, hopLead_treePoly, Finset.sum_mul, Finset.sum_mul,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun J' _ ↦ ?_
  have h : Polynomial.C (ratEval z (bondAmp J)) * Polynomial.X ^ dirCount J 2 *
      Polynomial.X ^ hopVNum (ms.map Prod.snd) *
        (Polynomial.C (ratEval z (bondAmp J')) * Polynomial.X ^ dirCount J' 2) =
      Polynomial.C (ratEval z (bondAmp J) * ratEval z (bondAmp J')) *
        Polynomial.X ^ (dirCount J 2 + hopVNum (ms.map Prod.snd) + dirCount J' 2) := by
    rw [map_mul]
    ring
  rw [h, Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

/-- The sum of the path weights over the hard-core paths from `A`, sorted by the final state
`B ∈ 𝒯` and the pair of trees: each pair is weighted by the number of paths from `A` to `B` with
the right number of vertical moves. The set `𝒯` has to contain the final states that have an
all-odd spanning tree. -/
theorem hopLead_sum_paths_eq_sum_ends (z : ℂ) (A : Finset (ℤ × ℤ)) (n K : ℕ)
    (𝒯 : Finset (Finset (ℤ × ℤ)))
    (h𝒯 : ∀ ms ∈ hopHardPaths n A, (hopLead_trees (hopHardEnd A ms)).Nonempty →
      hopHardEnd A ms ∈ 𝒯) :
    ∑ ms ∈ hopHardPaths n A, (hopLead_pathPoly z A ms).coeff K =
      ∑ J ∈ hopLead_trees A, ∑ B ∈ 𝒯, ∑ J' ∈ hopLead_trees B,
        ratEval z (bondAmp J) * ratEval z (bondAmp J') *
          (((hopHardPaths n A).filter fun ms ↦ hopHardEnd A ms = B ∧
            dirCount J 2 + hopVNum (ms.map Prod.snd) + dirCount J' 2 = K).card : ℂ) := by
  simp only [hopLead_coeff_pathPoly]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [← Finset.sum_filter_of_ne (p := fun ms ↦ (hopLead_trees (hopHardEnd A ms)).Nonempty)
    fun ms _ hne ↦ Finset.nonempty_of_sum_ne_zero hne,
    ← Finset.sum_fiberwise_of_maps_to (t := 𝒯) (g := hopHardEnd A) fun ms hms ↦
      h𝒯 ms (Finset.mem_filter.mp hms).1 (Finset.mem_filter.mp hms).2]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hend : ∀ ms ∈ ((hopHardPaths n A).filter
        (fun ms ↦ (hopLead_trees (hopHardEnd A ms)).Nonempty)).filter
          (fun ms ↦ hopHardEnd A ms = B),
      (∑ J' ∈ hopLead_trees (hopHardEnd A ms),
        if dirCount J 2 + hopVNum (ms.map Prod.snd) + dirCount J' 2 = K then
          ratEval z (bondAmp J) * ratEval z (bondAmp J') else 0) =
      ∑ J' ∈ hopLead_trees B,
        if dirCount J 2 + hopVNum (ms.map Prod.snd) + dirCount J' 2 = K then
          ratEval z (bondAmp J) * ratEval z (bondAmp J') else 0 := fun ms hms ↦ by
    rw [(Finset.mem_filter.mp hms).2]
  rw [Finset.sum_congr rfl hend, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J' hJ' ↦ ?_
  have hfilter : ((hopHardPaths n A).filter
      (fun ms ↦ (hopLead_trees (hopHardEnd A ms)).Nonempty)).filter
        (fun ms ↦ hopHardEnd A ms = B) =
      (hopHardPaths n A).filter (fun ms ↦ hopHardEnd A ms = B) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun ms _ ↦ ⟨And.right, fun h ↦ ⟨h ▸ ⟨J', hJ'⟩, h⟩⟩
  rw [hfilter, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, nsmul_eq_mul,
    mul_comm]

/-! ### Counting paths by their numbers of horizontal and vertical moves -/

/-- Every letter of a direction word is horizontal or vertical. -/
theorem hopLead_hNum_add_vNum (ds : List HopDir) : hopHNum ds + hopVNum ds = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases d <;> simp [hopHNum, hopVNum, hopDirVert, List.countP_cons] at ih ⊢ <;> omega

/-- No hard-core path joins two states with different numbers of particles. -/
theorem hopLead_hopHardCount_eq_zero_of_card_ne {A B : Finset (ℤ × ℤ)} (hAB : B.card ≠ A.card)
    (h v : ℕ) : hopHardCount h v A B = 0 := by
  rw [hopHardCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ms hms ⟨-, -, rfl⟩
  exact hAB (hopLead_card_end (hopLead_mem_paths.mp hms).2)

/-- An all-odd spanning tree of a planar state with `m` sites has `m - 1` bonds, all of
direction `1` or `2`. -/
theorem hopLead_dirCount_add {A : Finset (ℤ × ℤ)} {J : Finset Bond} (hJ : J ∈ hopLead_trees A) :
    dirCount J 1 + dirCount J 2 + 1 = A.card := by
  rw [hopLead_mem_trees] at hJ
  have hS := sitesOf_eq_of_isOddSpanTree hJ
  have hne : ∀ b ∈ J, b.2 ≠ 0 := fun b hb ↦
    seedBound_dir_ne_zero (fun x hx ↦ hopLead_plane_of_mem_map (hS ▸ hx)) hb
  have hc0 : dirCount J 0 = 0 := by
    rw [dirCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun b hb ↦ hne b hb
  have hc : J.card = dirCount J 0 + dirCount J 1 + dirCount J 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Bond ↦ b.2) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Fin.sum_univ_three]
    rfl
  have hcard := hJ.2.1
  rw [Finset.card_map] at hcard
  omega

/-- **The number of paths with a given total number of vertical bonds.** For trees `J`, `J'` of
a `2r`-state `A` and of a state `B`, and `j + k = (2r - 1) + l`: the number of hard-core paths
of length `2l` from `A` to `B` with `n₂(J) + #vertical moves + n₂(J') = 2k` is
`hopHardCount (2j - n₁(J) - n₁(J')) (2k - n₂(J) - n₂(J')) A B` if both differences are
non-negative, and `0` otherwise. -/
theorem hopLead_card_filter_paths {r j k l : ℕ} (hr : 0 < r) (hjk : j + k = 2 * r - 1 + l)
    {A B : Finset (ℤ × ℤ)} (hA : A.card = 2 * r) {J J' : Finset Bond}
    (hJ : J ∈ hopLead_trees A) (hJ' : J' ∈ hopLead_trees B) :
    ((hopHardPaths (2 * l) A).filter fun ms ↦ hopHardEnd A ms = B ∧
        dirCount J 2 + hopVNum (ms.map Prod.snd) + dirCount J' 2 = 2 * k).card =
      if dirCount J 1 + dirCount J' 1 ≤ 2 * j ∧ dirCount J 2 + dirCount J' 2 ≤ 2 * k then
        hopHardCount (2 * j - (dirCount J 1 + dirCount J' 1))
          (2 * k - (dirCount J 2 + dirCount J' 2)) A B
      else 0 := by
  have h1 := hopLead_dirCount_add hJ
  have h2 := hopLead_dirCount_add hJ'
  by_cases hB : B.card = A.card
  · have hlen : ∀ ms ∈ hopHardPaths (2 * l) A,
        hopHNum (ms.map Prod.snd) + hopVNum (ms.map Prod.snd) = 2 * l := fun ms hms ↦ by
      rw [hopLead_hNum_add_vNum, List.length_map, (hopLead_mem_paths.mp hms).1]
    split_ifs with hc
    · have hl : 2 * j - (dirCount J 1 + dirCount J' 1) +
          (2 * k - (dirCount J 2 + dirCount J' 2)) = 2 * l := by omega
      rw [hopHardCount, hl]
      congr 1
      refine Finset.filter_congr fun ms hms ↦ ?_
      have := hlen ms hms
      constructor
      · rintro ⟨hE, hv⟩
        exact ⟨by omega, by omega, hE⟩
      · rintro ⟨-, hv, hE⟩
        exact ⟨hE, by omega⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ms hms ⟨-, hv⟩
      have := hlen ms hms
      omega
  · have hz : ((hopHardPaths (2 * l) A).filter fun ms ↦ hopHardEnd A ms = B ∧
        dirCount J 2 + hopVNum (ms.map Prod.snd) + dirCount J' 2 = 2 * k).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ms hms ⟨rfl, -⟩
      exact hB (hopLead_card_end (hopLead_mem_paths.mp hms).2)
    rw [hz, hopLead_hopHardCount_eq_zero_of_card_ne hB, ite_self]

/-! ### The count form -/

/-- **The leading coefficient of the slices at the maximal pole order, as a count of hard-core
hop paths in the plane.** Let `ζ` be a primitive `r`-th root of unity, `r ≥ 2`,
`j + k = (2r - 1) + l`, `R` a rational function whose expansion at `q = 0` is `R_{j,k}`, and
`𝒯` any finite set of states that contains the final states of the hard-core paths of length
`2l` from the canonical seeds (those that have an all-odd spanning tree suffice). Then

`((1 - q^r)^(2l + 1) R)(ζ) = Σ_{A, J} Σ_{B ∈ 𝒯, J'} a_J(ζ) a_{J'}(ζ) · hopHardCount h v A B`,

the sum over the canonical seeds `A` (one representative of every translation class of
`2r`-subsets of the plane), the states `B ∈ 𝒯` and the all-odd spanning trees `J` of `A` and
`J'` of `B`, with `h = 2j - n₁(J) - n₁(J')` horizontal and `v = 2k - n₂(J) - n₂(J')` vertical
moves (`h + v = 2l`); the pairs of trees with `n₁(J) + n₁(J') > 2j` or `n₂(J) + n₂(J') > 2k` do
not contribute. -/
theorem slice_htFreeEnergy_hopLead {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r)
    {j k l : ℕ} (hjk : j + k = 2 * r - 1 + l) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩))
    (𝒯 : Finset (Finset (ℤ × ℤ)))
    (h𝒯 : ∀ A ∈ hopLead_seeds r, ∀ ms ∈ hopHardPaths (2 * l) A,
      (hopLead_trees (hopHardEnd A ms)).Nonempty → hopHardEnd A ms ∈ 𝒯) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) * R) =
      ∑ A ∈ hopLead_seeds r, ∑ J ∈ hopLead_trees A, ∑ B ∈ 𝒯, ∑ J' ∈ hopLead_trees B,
        if dirCount J 1 + dirCount J' 1 ≤ 2 * j ∧ dirCount J 2 + dirCount J' 2 ≤ 2 * k then
          ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') *
            (hopHardCount (2 * j - (dirCount J 1 + dirCount J' 1))
              (2 * k - (dirCount J 2 + dirCount J' 2)) A B : ℂ)
        else 0 := by
  rw [slice_htFreeEnergy_hopLead_paths hζ hr hjk R hR]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [hopLead_sum_paths_eq_sum_ends ζ A (2 * l) (2 * k) 𝒯 (h𝒯 A hA)]
  refine Finset.sum_congr rfl fun J hJ ↦ Finset.sum_congr rfl fun B _ ↦
    Finset.sum_congr rfl fun J' hJ' ↦ ?_
  rw [hopLead_card_filter_paths (by omega) hjk (hopLead_mem_seeds.mp hA).2.1 hJ hJ']
  split_ifs
  · rfl
  · rw [Nat.cast_zero, mul_zero]

/-! ### Explicit index sets for the final states -/

/-- The final states of the hard-core paths of length `n` from the canonical seeds. -/
def hopLead_ends (r n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (hopLead_seeds r).biUnion fun A ↦ (hopHardPaths n A).image (hopHardEnd A)

/-- The `2r`-subsets of the window `[-n, 2r - 1 + n]²`, which contains every state reached from
a canonical seed by `n` moves. -/
def hopLead_window (r n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Finset.Icc (-(n : ℤ)) (2 * r - 1 + n) ×ˢ Finset.Icc (-(n : ℤ)) (2 * r - 1 + n)).powersetCard
    (2 * r)

/-- The final state of a path from a canonical seed lies in `hopLead_ends`. -/
theorem hopLead_end_mem_ends {r n : ℕ} {A : Finset (ℤ × ℤ)} (hA : A ∈ hopLead_seeds r)
    {ms : List ((ℤ × ℤ) × HopDir)} (hms : ms ∈ hopHardPaths n A) :
    hopHardEnd A ms ∈ hopLead_ends r n :=
  Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_image_of_mem _ hms⟩

/-- The final state of a path of length `n` from a canonical seed lies in the window. -/
theorem hopLead_end_mem_window {r n : ℕ} {A : Finset (ℤ × ℤ)} (hA : A ∈ hopLead_seeds r)
    {ms : List ((ℤ × ℤ) × HopDir)} (hms : ms ∈ hopHardPaths n A) :
    hopHardEnd A ms ∈ hopLead_window r n := by
  obtain ⟨hAr, hc, -, -⟩ := hopLead_mem_seeds.mp hA
  obtain ⟨hlen, hok⟩ := hopLead_mem_paths.mp hms
  refine Finset.mem_powersetCard.mpr ⟨fun p hp ↦ ?_, (hopLead_card_end hok).trans hc⟩
  obtain ⟨a, ha, hb⟩ := hopLead_visited_near hok p (hopLead_end_subset_visited A ms hp)
  have := hopLead_mem_rect.mp (hAr ha)
  rw [hlen] at hb
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  omega

/-- The count form with the final states themselves as index set. -/
theorem slice_htFreeEnergy_hopLead_ends {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 2 ≤ r) {j k l : ℕ} (hjk : j + k = 2 * r - 1 + l) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) * R) =
      ∑ A ∈ hopLead_seeds r, ∑ J ∈ hopLead_trees A,
        ∑ B ∈ hopLead_ends r (2 * l), ∑ J' ∈ hopLead_trees B,
          if dirCount J 1 + dirCount J' 1 ≤ 2 * j ∧ dirCount J 2 + dirCount J' 2 ≤ 2 * k then
            ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') *
              (hopHardCount (2 * j - (dirCount J 1 + dirCount J' 1))
                (2 * k - (dirCount J 2 + dirCount J' 2)) A B : ℂ)
          else 0 :=
  slice_htFreeEnergy_hopLead hζ hr hjk R hR _ fun _ hA _ hms _ ↦ hopLead_end_mem_ends hA hms

/-- The count form with the `2r`-subsets of the window `[-2l, 2r - 1 + 2l]²` as final
states. -/
theorem slice_htFreeEnergy_hopLead_window {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 2 ≤ r) {j k l : ℕ} (hjk : j + k = 2 * r - 1 + l) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) * R) =
      ∑ A ∈ hopLead_seeds r, ∑ J ∈ hopLead_trees A,
        ∑ B ∈ hopLead_window r (2 * l), ∑ J' ∈ hopLead_trees B,
          if dirCount J 1 + dirCount J' 1 ≤ 2 * j ∧ dirCount J 2 + dirCount J' 2 ≤ 2 * k then
            ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') *
              (hopHardCount (2 * j - (dirCount J 1 + dirCount J' 1))
                (2 * k - (dirCount J 2 + dirCount J' 2)) A B : ℂ)
          else 0 :=
  slice_htFreeEnergy_hopLead hζ hr hjk R hR _ fun _ hA _ hms _ ↦ hopLead_end_mem_window hA hms

/-! ### Vanishing below the seed bound, and the case `l = 0` -/

/-- A pair of trees of two planar `2r`-states: the hypotheses of the seed bound. -/
theorem hopLead_seedBound {r : ℕ} {A B : Finset (ℤ × ℤ)} (hA : A.card = 2 * r)
    (hB : B.card = 2 * r) {J J' : Finset Bond} (hJ : J ∈ hopLead_trees A)
    (hJ' : J' ∈ hopLead_trees B) :
    r ≤ 2 * dirCount J 1 + 1 ∧ r ≤ 2 * dirCount J 2 + 1 ∧
      r ≤ 2 * dirCount J' 1 + 1 ∧ r ≤ 2 * dirCount J' 2 + 1 := by
  have h := seedBound_dirCount (fun x hx ↦ hopLead_plane_of_mem_map hx)
    ((Finset.card_map _).trans hA) (hopLead_mem_trees.mp hJ)
  have h' := seedBound_dirCount (fun x hx ↦ hopLead_plane_of_mem_map hx)
    ((Finset.card_map _).trans hB) (hopLead_mem_trees.mp hJ')
  exact ⟨h.1, h.2, h'.1, h'.2⟩

/-- **Vanishing below the seed bound, vertical direction.** For `r ≥ 2k + 2` the leading
coefficient of `R_{j,k}` at the maximal pole order `2l + 1` vanishes: two all-odd spanning
trees of planar `2r`-sets have more than `2k` vertical bonds. -/
theorem slice_htFreeEnergy_hopLead_eq_zero {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    {j k l : ℕ} (hjk : j + k = 2 * r - 1 + l) (hk : 2 * k + 2 ≤ r) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) * R) = 0 := by
  rw [slice_htFreeEnergy_hopLead_window hζ (by omega) hjk R hR]
  refine Finset.sum_eq_zero fun A hA ↦ Finset.sum_eq_zero fun J hJ ↦
    Finset.sum_eq_zero fun B hB ↦ Finset.sum_eq_zero fun J' hJ' ↦ ?_
  have h := hopLead_seedBound (hopLead_mem_seeds.mp hA).2.1 (Finset.mem_powersetCard.mp hB).2
    hJ hJ'
  have hc : ¬ (dirCount J 1 + dirCount J' 1 ≤ 2 * j ∧ dirCount J 2 + dirCount J' 2 ≤ 2 * k) :=
    fun hc ↦ by omega
  simp only [hc, ↓reduceIte]

/-- **Vanishing below the seed bound, horizontal direction.** For `r ≥ 2j + 2` the leading
coefficient of `R_{j,k}` at the maximal pole order `2l + 1` vanishes. -/
theorem slice_htFreeEnergy_hopLead_eq_zero' {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    {j k l : ℕ} (hjk : j + k = 2 * r - 1 + l) (hj : 2 * j + 2 ≤ r) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) * R) = 0 := by
  rw [slice_htFreeEnergy_hopLead_window hζ (by omega) hjk R hR]
  refine Finset.sum_eq_zero fun A hA ↦ Finset.sum_eq_zero fun J hJ ↦
    Finset.sum_eq_zero fun B hB ↦ Finset.sum_eq_zero fun J' hJ' ↦ ?_
  have h := hopLead_seedBound (hopLead_mem_seeds.mp hA).2.1 (Finset.mem_powersetCard.mp hB).2
    hJ hJ'
  have hc : ¬ (dirCount J 1 + dirCount J' 1 ≤ 2 * j ∧ dirCount J 2 + dirCount J' 2 ≤ 2 * k) :=
    fun hc ↦ by omega
  simp only [hc, ↓reduceIte]

/-- **The case `l = 0`.** For `j + k = 2r - 1` the residue `((1 - q^r) R_{j,k})(ζ)` is the sum
of the pair amplitudes `treePairAmp ζ S (2k)` over the canonical seeds: the statement of
`slice_htFreeEnergy_residue` with the canonical representatives of the translation classes
instead of the sets anchored at the far faces of a box. -/
theorem slice_htFreeEnergy_hopLead_zero {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 2 ≤ r) {j k : ℕ} (hjk : j + k + 1 = 2 * r) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * R) =
      ∑ A ∈ hopLead_seeds r, treePairAmp ζ (A.map hopLead_lift) (2 * k) := by
  have h := slice_htFreeEnergy_hopLead_paths hζ hr (l := 0) (by omega) R hR
  rw [mul_zero, zero_add, pow_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [show hopHardPaths 0 A = {[]} from rfl, Finset.sum_singleton, hopLead_coeff_pathPoly,
    treePairAmp]
  rfl

end Ising3D
