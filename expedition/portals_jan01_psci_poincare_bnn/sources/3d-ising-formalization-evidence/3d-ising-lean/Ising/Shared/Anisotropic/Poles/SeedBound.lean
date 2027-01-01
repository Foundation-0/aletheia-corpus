import Ising.Shared.Strips.Bonds.BondTrees
import Ising.Shared.Foundations.AxisRotation

/-!
# The seed bound: all-odd spanning trees in a plane need bonds of both directions

Lemma C of the notes on the leading coefficient. Let `S` be a set of `2r` sites of the plane
`x 0 = 0` and `J` an all-odd spanning tree of `S`. Then `J` has at least `⌈(r - 1) / 2⌉` bonds
of direction `2`, and as many of direction `1`; free of division,
`r ≤ 2 * dirCount J 2 + 1` (`seedBound_dir_two`) and `r ≤ 2 * dirCount J 1 + 1`
(`seedBound_dir_one`).

The proof is a degree count. Write `deg_d x ≤ 2` for the number of bonds of `J` of direction `d`
at the site `x` (`seedBound_dirDeg`). A tree in the plane has no bond of direction `0`, so
`deg_1 x + deg_2 x` is the degree of `x`, which is odd for every `x ∈ S`. Hence a site with
`deg_d x = 2` has `deg_{d'} x ≥ 1` for the other direction `d'`, and in all cases
`deg_d x ≤ deg_{d'} x + 1`. Summing over the `2r` sites of `S` gives `2 n_d ≤ 2 n_{d'} + 2r`
for the numbers `n_d = dirCount J d` of bonds of each direction
(`seedBound_two_mul_dirCount_le`), and `n_1 + n_2 = 2r - 1` gives `r ≤ 2 n_{d'} + 1`.

Consequence (`seedBound_pair_dir_two`): for `r ≥ 2k + 2`, two all-odd spanning trees of
`2r`-sets of the plane have more than `2k` bonds of direction `2` in total, so no pair of seed
trees contributes to the slice `2k`.
-/

open Finset

namespace Ising3D

/-- The directional degree: the number of bonds of `J` of direction `d` that meet the site `x`.
These can only be the two bonds `(x, d)` and `(x - e_d, d)`. -/
def seedBound_dirDeg (J : Finset Bond) (d : Fin 3) (x : Site) : ℕ :=
  (if (x, d) ∈ J then 1 else 0) + (if (x - unitVec d, d) ∈ J then 1 else 0)

/-- A site meets at most two bonds of a given direction. -/
theorem seedBound_dirDeg_le_two (J : Finset Bond) (d : Fin 3) (x : Site) :
    seedBound_dirDeg J d x ≤ 2 := by
  unfold seedBound_dirDeg
  split_ifs <;> omega

/-- The degree of a site is the sum of its three directional degrees. -/
theorem seedBound_bondDegree_eq (J : Finset Bond) (x : Site) :
    bondDegree J x =
      seedBound_dirDeg J 0 x + seedBound_dirDeg J 1 x + seedBound_dirDeg J 2 x := by
  rw [bondDegree_eq_sum_dir, Fin.sum_univ_three]
  rfl

/-- Double counting: over a set of sites containing all sites of `J`, the directional degrees
of direction `d` add up to twice the number of bonds of direction `d`. -/
theorem seedBound_sum_dirDeg {J : Finset Bond} {S : Finset Site} (hJS : sitesOf J ⊆ S)
    (d : Fin 3) : ∑ x ∈ S, seedBound_dirDeg J d x = 2 * dirCount J d := by
  have h1 : ∑ x ∈ S, (if (x, d) ∈ J then 1 else 0) = dirCount J d := by
    rw [← Finset.card_filter, dirCount]
    refine Finset.card_bij (fun x _ ↦ (x, d)) (fun x hx ↦ ?_) (fun x _ y _ h ↦ ?_)
      (fun b hb ↦ ?_)
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).2, rfl⟩
    · exact (Prod.mk.inj h).1
    · obtain ⟨hbJ, hbd⟩ := Finset.mem_filter.1 hb
      have hb' : (b.1, d) = b := Prod.ext rfl hbd.symm
      exact ⟨b.1, Finset.mem_filter.2
        ⟨hJS ((mem_sitesOf_iff J _).2 ⟨b, hbJ, Or.inl rfl⟩), by rw [hb']; exact hbJ⟩, hb'⟩
  have h2 : ∑ x ∈ S, (if (x - unitVec d, d) ∈ J then 1 else 0) = dirCount J d := by
    rw [← Finset.card_filter, dirCount]
    refine Finset.card_bij (fun x _ ↦ (x - unitVec d, d)) (fun x hx ↦ ?_) (fun x _ y _ h ↦ ?_)
      (fun b hb ↦ ?_)
    · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).2, rfl⟩
    · exact sub_left_injective (Prod.mk.inj h).1
    · obtain ⟨hbJ, hbd⟩ := Finset.mem_filter.1 hb
      have hb' : (b.1 + unitVec b.2 - unitVec d, d) = b :=
        Prod.ext (by rw [hbd, add_sub_cancel_right]) hbd.symm
      exact ⟨b.1 + unitVec b.2, Finset.mem_filter.2
        ⟨hJS ((mem_sitesOf_iff J _).2 ⟨b, hbJ, Or.inr rfl⟩), by rw [hb']; exact hbJ⟩, hb'⟩
  simp only [seedBound_dirDeg, Finset.sum_add_distrib, h1, h2]
  omega

/-- A bond set all of whose sites lie in the plane `x 0 = 0` has no bond of direction `0`. -/
theorem seedBound_dir_ne_zero {J : Finset Bond} (hJ : ∀ x ∈ sitesOf J, x 0 = 0) {b : Bond}
    (hb : b ∈ J) : b.2 ≠ 0 := by
  intro h0
  have h1 := hJ b.1 ((mem_sitesOf_iff J _).2 ⟨b, hb, Or.inl rfl⟩)
  have h2 := hJ (b.1 + unitVec b.2) ((mem_sitesOf_iff J _).2 ⟨b, hb, Or.inr rfl⟩)
  rw [Pi.add_apply, h1, h0] at h2
  simp [unitVec] at h2

/-- The counting inequality behind the seed bound. If every site of `S` has odd degree with
respect to the bonds of the two directions `d`, `d'` of `J` (and `J` lives on `S`), then
`2 n_d ≤ 2 n_{d'} + |S|`: a site with two bonds of direction `d` has a bond of direction `d'`,
so `deg_d x ≤ deg_{d'} x + 1` at every site. -/
theorem seedBound_two_mul_dirCount_le {J : Finset Bond} {S : Finset Site}
    (hJS : sitesOf J ⊆ S) {d d' : Fin 3}
    (hodd : ∀ x ∈ S, Odd (seedBound_dirDeg J d x + seedBound_dirDeg J d' x)) :
    2 * dirCount J d ≤ 2 * dirCount J d' + S.card := by
  rw [← seedBound_sum_dirDeg hJS d, ← seedBound_sum_dirDeg hJS d', Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have h1 := seedBound_dirDeg_le_two J d x
  have h2 := hodd x hx
  rw [Nat.odd_iff] at h2
  omega

/-- **Seed bound (Lemma C), both directions.** An all-odd spanning tree `J` of a set of `2r`
sites of the plane `x 0 = 0` has at least `⌈(r - 1) / 2⌉` bonds of direction `1` and at least
as many of direction `2`. -/
theorem seedBound_dirCount {S : Finset Site} {J : Finset Bond} {r : ℕ}
    (hplane : ∀ x ∈ S, x 0 = 0) (hcard : S.card = 2 * r) (hJ : IsOddSpanTree J S) :
    r ≤ 2 * dirCount J 1 + 1 ∧ r ≤ 2 * dirCount J 2 + 1 := by
  have hS := sitesOf_eq_of_isOddSpanTree hJ
  have hne : ∀ b ∈ J, b.2 ≠ 0 := fun b hb ↦ seedBound_dir_ne_zero (hS ▸ hplane) hb
  have h0 : ∀ x, seedBound_dirDeg J 0 x = 0 := by
    intro x
    have h1 : (x, (0 : Fin 3)) ∉ J := fun h ↦ hne _ h rfl
    have h2 : (x - unitVec 0, (0 : Fin 3)) ∉ J := fun h ↦ hne _ h rfl
    simp [seedBound_dirDeg, h1, h2]
  have hodd : ∀ x ∈ S, Odd (seedBound_dirDeg J 1 x + seedBound_dirDeg J 2 x) := by
    intro x hx
    have h := (mem_oddSites J x).1 (hJ.2.2 ▸ hx)
    rwa [seedBound_bondDegree_eq, h0, zero_add] at h
  have hc0 : dirCount J 0 = 0 := by
    rw [dirCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun b hb ↦ hne b hb
  have hc : J.card = dirCount J 0 + dirCount J 1 + dirCount J 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Bond ↦ b.2) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Fin.sum_univ_three]
    rfl
  have h12 := seedBound_two_mul_dirCount_le hS.subset hodd
  have h21 := seedBound_two_mul_dirCount_le (d := 2) (d' := 1) hS.subset
    (fun x hx ↦ by rw [add_comm]; exact hodd x hx)
  have hJc := hJ.2.1
  constructor <;> omega

/-- **Seed bound (Lemma C), direction `2`.** An all-odd spanning tree `J` of a set of `2r`
sites of the plane `x 0 = 0` has at least `⌈(r - 1) / 2⌉` bonds of direction `2`. -/
theorem seedBound_dir_two {S : Finset Site} {J : Finset Bond} {r : ℕ}
    (hplane : ∀ x ∈ S, x 0 = 0) (hcard : S.card = 2 * r) (hJ : IsOddSpanTree J S) :
    r ≤ 2 * dirCount J 2 + 1 :=
  (seedBound_dirCount hplane hcard hJ).2

/-- **Seed bound (Lemma C), direction `1`.** An all-odd spanning tree `J` of a set of `2r`
sites of the plane `x 0 = 0` has at least `⌈(r - 1) / 2⌉` bonds of direction `1`. -/
theorem seedBound_dir_one {S : Finset Site} {J : Finset Bond} {r : ℕ}
    (hplane : ∀ x ∈ S, x 0 = 0) (hcard : S.card = 2 * r) (hJ : IsOddSpanTree J S) :
    r ≤ 2 * dirCount J 1 + 1 :=
  (seedBound_dirCount hplane hcard hJ).1

/-- **No seed pair below the bound, direction `2`.** For `r ≥ 2k + 2`, two all-odd spanning
trees `J`, `J'` of sets of `2r` sites of the plane `x 0 = 0` have more than `2k` bonds of
direction `2` in total. -/
theorem seedBound_pair_dir_two {S S' : Finset Site} {J J' : Finset Bond} {r k : ℕ}
    (hplane : ∀ x ∈ S, x 0 = 0) (hplane' : ∀ x ∈ S', x 0 = 0) (hcard : S.card = 2 * r)
    (hcard' : S'.card = 2 * r) (hJ : IsOddSpanTree J S) (hJ' : IsOddSpanTree J' S')
    (hr : 2 * k + 2 ≤ r) : 2 * k < dirCount J 2 + dirCount J' 2 := by
  have h := seedBound_dir_two hplane hcard hJ
  have h' := seedBound_dir_two hplane' hcard' hJ'
  omega

/-- **No seed pair below the bound, direction `1`.** For `r ≥ 2k + 2`, two all-odd spanning
trees `J`, `J'` of sets of `2r` sites of the plane `x 0 = 0` have more than `2k` bonds of
direction `1` in total. -/
theorem seedBound_pair_dir_one {S S' : Finset Site} {J J' : Finset Bond} {r k : ℕ}
    (hplane : ∀ x ∈ S, x 0 = 0) (hplane' : ∀ x ∈ S', x 0 = 0) (hcard : S.card = 2 * r)
    (hcard' : S'.card = 2 * r) (hJ : IsOddSpanTree J S) (hJ' : IsOddSpanTree J' S')
    (hr : 2 * k + 2 ≤ r) : 2 * k < dirCount J 1 + dirCount J' 1 := by
  have h := seedBound_dir_one hplane hcard hJ
  have h' := seedBound_dir_one hplane' hcard' hJ'
  omega

end Ising3D
