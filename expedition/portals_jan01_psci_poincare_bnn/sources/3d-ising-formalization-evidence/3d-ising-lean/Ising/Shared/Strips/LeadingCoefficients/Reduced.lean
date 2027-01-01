import Ising.Shared.Strips.LeadingCoefficients.Main

/-!
# The leading coefficient of the slices: both seeds canonical, and a sum over translations

In `slice_htFreeEnergy_hopLead` the final state `B` runs over all planar `2r`-sets. Here the
final state is written as a translate `B + t` of a canonical seed `B`:

`((1 - q^r)^(2l + 1) R_{j,k})(ζ) =
   Σ_{(A, J)} Σ_{(B, J')} a_J(ζ) a_{J'}(ζ) · Σ_{t ∈ T} hopHardCount h v A (B + t)`

(`slice_htFreeEnergy_hopLead_reduced`), where `(A, J)` and `(B, J')` both run over the pairs
(canonical seed, all-odd spanning tree), `h = 2j - n₁(J) - n₁(J')`,
`v = 2k - n₂(J) - n₂(J')`, and `T` is any finite set of translations that contains
`hopLead_shifts r (2l) = [-2l, 2r - 1 + 2l]²`. The index set of the pairs of seeds depends on
`r` only; `j` and `k` enter through `h`, `v` and the range of the translations. With the sum
over all `t : ℤ × ℤ` (a `finsum`) nothing but `h` and `v` depends on `j`, `k`
(`slice_htFreeEnergy_hopLead_finsum`).
-/

open Finset
open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- The translations `t ∈ [-n, 2r - 1 + n]²`: if a translate `B + t` of a canonical seed `B` is
reached from a canonical seed by `n` moves, then `t` is one of them. -/
def hopLead_shifts (r n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) (2 * r - 1 + n) ×ˢ Finset.Icc (-(n : ℤ)) (2 * r - 1 + n)

/-- A final state with an all-odd spanning tree, reached from a canonical seed by `n` moves, is
a translate of a canonical seed by a vector of `hopLead_shifts r n`. -/
theorem hopLead_end_eq_shiftSet {r n : ℕ} (hr : 0 < r) {A : Finset (ℤ × ℤ)}
    (hA : A ∈ hopLead_seeds r) {ms : List ((ℤ × ℤ) × HopDir)} (hms : ms ∈ hopHardPaths n A)
    (htree : (hopLead_trees (hopHardEnd A ms)).Nonempty) :
    ∃ B ∈ hopLead_seeds r, ∃ t ∈ hopLead_shifts r n, hopHardEnd A ms = hopLead_shiftSet t B := by
  obtain ⟨J', hJ'⟩ := htree
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (hopLead_end_mem_window hA hms)
  obtain ⟨p₁, hp₁, p₂, hp₂, hseed⟩ := hopLead_exists_shift_mem_seeds hr hcard hJ'
  refine ⟨_, hseed, (p₁.1, p₂.2), ?_, ?_⟩
  · have h1 := Finset.mem_product.mp (hsub hp₁)
    have h2 := Finset.mem_product.mp (hsub hp₂)
    exact Finset.mem_product.mpr ⟨h1.1, h2.2⟩
  · rw [hopLead_shiftSet_shiftSet]
    have h0 : ((-p₁.1, -p₂.2) : ℤ × ℤ) + (p₁.1, p₂.2) = 0 :=
      Prod.ext (neg_add_cancel _) (neg_add_cancel _)
    rw [h0, hopLead_shiftSet_zero]

/-- A translate of a canonical seed determines the seed and the translation. -/
theorem hopLead_shiftSet_injOn (r : ℕ) (T : Finset (ℤ × ℤ)) :
    Set.InjOn (fun x : Finset (ℤ × ℤ) × (ℤ × ℤ) ↦ hopLead_shiftSet x.2 x.1)
      (↑(hopLead_seeds r ×ˢ T) : Set (Finset (ℤ × ℤ) × (ℤ × ℤ))) := by
  rintro ⟨B, t⟩ hx ⟨B', t'⟩ hx' h
  have hB := (Finset.mem_product.mp (Finset.mem_coe.mp hx)).1
  have hB' := (Finset.mem_product.mp (Finset.mem_coe.mp hx')).1
  have h' : hopLead_shiftSet (t + -t') B = B' := by
    rw [← hopLead_shiftSet_shiftSet]
    show hopLead_shiftSet (-t') (hopLead_shiftSet t B) = B'
    rw [show hopLead_shiftSet t B = hopLead_shiftSet t' B' from h, hopLead_shiftSet_shiftSet,
      add_neg_cancel, hopLead_shiftSet_zero]
  have ht := hopLead_shift_eq_zero_of_mem_seeds hB (h' ▸ hB')
  rw [ht, hopLead_shiftSet_zero] at h'
  rw [h', add_neg_eq_zero.mp ht]

/-- **The leading coefficient of the slices, both seeds canonical.** Let `ζ` be a primitive
`r`-th root of unity, `r ≥ 2`, `j + k = (2r - 1) + l`, `R` a rational function whose expansion
at `q = 0` is `R_{j,k}`, and `T` a finite set of translations containing
`hopLead_shifts r (2l) = [-2l, 2r - 1 + 2l]²`. Then

`((1 - q^r)^(2l + 1) R)(ζ) =
   Σ_{A, J} Σ_{B, J'} a_J(ζ) a_{J'}(ζ) · Σ_{t ∈ T} hopHardCount h v A (B + t)`,

the sum over the pairs of canonical seeds `A`, `B` and the all-odd spanning trees `J` of `A`
and `J'` of `B`, with `h = 2j - n₁(J) - n₁(J')` and `v = 2k - n₂(J) - n₂(J')`; the pairs of
trees with `n₁(J) + n₁(J') > 2j` or `n₂(J) + n₂(J') > 2k` do not contribute. -/
theorem slice_htFreeEnergy_hopLead_reduced {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 2 ≤ r) {j k l : ℕ} (hjk : j + k = 2 * r - 1 + l) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩))
    (T : Finset (ℤ × ℤ)) (hT : hopLead_shifts r (2 * l) ⊆ T) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) * R) =
      ∑ A ∈ hopLead_seeds r, ∑ J ∈ hopLead_trees A,
        ∑ B ∈ hopLead_seeds r, ∑ J' ∈ hopLead_trees B,
          if dirCount J 1 + dirCount J' 1 ≤ 2 * j ∧ dirCount J 2 + dirCount J' 2 ≤ 2 * k then
            ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') *
              ((∑ t ∈ T, hopHardCount (2 * j - (dirCount J 1 + dirCount J' 1))
                (2 * k - (dirCount J 2 + dirCount J' 2)) A (hopLead_shiftSet t B) : ℕ) : ℂ)
          else 0 := by
  rw [slice_htFreeEnergy_hopLead hζ hr hjk R hR
    ((hopLead_seeds r ×ˢ T).image fun x ↦ hopLead_shiftSet x.2 x.1) ?_]
  · refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sum_image (hopLead_shiftSet_injOn r T), Finset.sum_product]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp only [hopLead_sum_trees_shift, bondAmp_shift, dirCount_shift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun J' _ ↦ ?_
    by_cases hc : dirCount J 1 + dirCount J' 1 ≤ 2 * j ∧ dirCount J 2 + dirCount J' 2 ≤ 2 * k
    · simp only [hc, and_self, ↓reduceIte]
      rw [Nat.cast_sum, Finset.mul_sum]
    · simp only [hc, ↓reduceIte]
      exact Finset.sum_const_zero
  · intro A hA ms hms htree
    obtain ⟨B, hB, t, ht, h⟩ := hopLead_end_eq_shiftSet (by omega) hA hms htree
    exact Finset.mem_image.mpr ⟨(B, t), Finset.mem_product.mpr ⟨hB, hT ht⟩, h.symm⟩

/-- No hard-core path with `h + v` moves joins a canonical seed `A` to the translate `B + t` of
a canonical seed unless `t ∈ hopLead_shifts r (h + v)`. -/
theorem hopLead_hopHardCount_shiftSet_eq_zero {r : ℕ} {A B : Finset (ℤ × ℤ)}
    (hA : A ∈ hopLead_seeds r) (hB : B ∈ hopLead_seeds r) {h v : ℕ} {t : ℤ × ℤ}
    (ht : t ∉ hopLead_shifts r (h + v)) : hopHardCount h v A (hopLead_shiftSet t B) = 0 := by
  rw [hopHardCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ms hms ⟨-, -, hE⟩
  apply ht
  obtain ⟨hsub, -⟩ := Finset.mem_powersetCard.mp (hopLead_end_mem_window hA hms)
  rw [hE] at hsub
  obtain ⟨-, -, ⟨a, ha, ha1⟩, ⟨b, hb, hb2⟩⟩ := hopLead_mem_seeds.mp hB
  have h1 := (Finset.mem_product.mp (hsub (hopLead_add_mem_shiftSet.mpr ha))).1
  have h2 := (Finset.mem_product.mp (hsub (hopLead_add_mem_shiftSet.mpr hb))).2
  rw [Prod.fst_add, ha1, zero_add] at h1
  rw [Prod.snd_add, hb2, zero_add] at h2
  exact Finset.mem_product.mpr ⟨h1, h2⟩

/-- **The leading coefficient of the slices, both seeds canonical, all translations.** The
statement of `slice_htFreeEnergy_hopLead_reduced` with the sum over all translations
`t : ℤ × ℤ` of the final seed (a `finsum`; its support lies in `hopLead_shifts r (2l)`): all
index sets depend on `r` only, and `j`, `k` enter through the numbers `h = 2j - n₁(J) - n₁(J')`
and `v = 2k - n₂(J) - n₂(J')` of horizontal and vertical moves. -/
theorem slice_htFreeEnergy_hopLead_finsum {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 2 ≤ r) {j k l : ℕ} (hjk : j + k = 2 * r - 1 + l) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) * R) =
      ∑ A ∈ hopLead_seeds r, ∑ J ∈ hopLead_trees A,
        ∑ B ∈ hopLead_seeds r, ∑ J' ∈ hopLead_trees B,
          if dirCount J 1 + dirCount J' 1 ≤ 2 * j ∧ dirCount J 2 + dirCount J' 2 ≤ 2 * k then
            ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') *
              ((∑ᶠ t : ℤ × ℤ, hopHardCount (2 * j - (dirCount J 1 + dirCount J' 1))
                (2 * k - (dirCount J 2 + dirCount J' 2)) A (hopLead_shiftSet t B) : ℕ) : ℂ)
          else 0 := by
  rw [slice_htFreeEnergy_hopLead_reduced hζ hr hjk R hR _ (Finset.Subset.refl _)]
  refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun J hJ ↦
    Finset.sum_congr rfl fun B hB ↦ Finset.sum_congr rfl fun J' hJ' ↦ ?_
  split_ifs with hc
  · have h1 := hopLead_dirCount_add hJ
    have h2 := hopLead_dirCount_add hJ'
    have hA2 := (hopLead_mem_seeds.mp hA).2.1
    have hB2 := (hopLead_mem_seeds.mp hB).2.1
    have hl : 2 * j - (dirCount J 1 + dirCount J' 1) +
        (2 * k - (dirCount J 2 + dirCount J' 2)) = 2 * l := by omega
    rw [finsum_eq_sum_of_support_subset]
    intro t ht
    by_contra hnot
    refine (Function.mem_support.mp ht) (hopLead_hopHardCount_shiftSet_eq_zero hA hB ?_)
    rw [hl]
    exact fun h ↦ hnot (Finset.mem_coe.mpr h)
  · rfl

end Ising3D
