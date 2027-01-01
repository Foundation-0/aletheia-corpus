import Ising.Shared.Strips.ConstantTerms.Hard
import Ising.Shared.Strips.LeadingCoefficients.Reduced

/-!
# The fixed-`(r, k)` tower is P-recursive: statement C30 of `Challenge_full.lean`

Let `ζ` be a primitive `r`-th root of unity, `r ≥ 2`, and `R_{j,k} = slice htFreeEnergy j k`.
For `j + k ≥ 2r - 1` the function `(1 - q^r)^(2(j+k)+3-4r) R_{j,k}(q)` has a limit `a_j` at
`q = ζ`. For fixed `k` the sequence `(a_j)` satisfies a non-trivial linear recurrence with
polynomial coefficients (`fixed_rk_tower_P_recursive`).

The proof joins five developments:

* the limit is the value at `ζ` of a regular rational function
  (`tendsto_slice_htFreeEnergy_lead`, `PoleLeadSlice.lean`);
* that value is a finite combination, over pairs of canonical seeds with all-odd spanning trees,
  of numbers of hard-core hop paths in the plane, summed over the translations of the final
  seed (`slice_htFreeEnergy_hopLead_finsum`, `HopLeadReduced.lean`) — this is the hypothesis
  `hB` of `hopCT_tower_of_hopForm`, the only place where the slices enter;
* hard-core hop paths are signed labelled free paths (`hopInv_count`, `HopInvMain.lean`);
* the signed free path sums, summed over translations, are row sums of constant terms of
  rational functions (`hopCT_seq_hardCount`, `HopCTHard.lean`);
* such row sums are P-recursive (`ctRational_isPRecursive`, `CTFiniteRational.lean`).

`hopCT_towerSeq r k ζ m` is the hop expression with `m` in place of `2j`; it is defined for
every `m`, and its even part is the sequence that satisfies the recurrence.
-/

noncomputable section

open Filter Topology
open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- The hop expression of the leading coefficient, with a free index `m` in place of `2j`: the
sum over the pairs of canonical seeds `A`, `B` with all-odd spanning trees `J`, `J'` such that
`n₂(J) + n₂(J') ≤ 2k`, of `a_J(ζ) a_{J'}(ζ)` times the number of hard-core hop paths from `A` to
a translate of `B` with `m - n₁(J) - n₁(J')` horizontal and `2k - n₂(J) - n₂(J')` vertical
moves (zero if `m < n₁(J) + n₁(J')`). -/
def hopCT_towerSeq (r k : ℕ) (ζ : ℂ) : ℕ → ℂ := fun m ↦
  ∑ A ∈ hopLead_seeds r, ∑ J ∈ hopLead_trees A,
    ∑ B ∈ hopLead_seeds r, ∑ J' ∈ hopLead_trees B,
      if dirCount J 2 + dirCount J' 2 ≤ 2 * k then
        ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') *
          (if dirCount J 1 + dirCount J' 1 ≤ m then
            ∑ᶠ t : ℤ × ℤ, ((hopHardCount (m - (dirCount J 1 + dirCount J' 1))
              (2 * k - (dirCount J 2 + dirCount J' 2)) A (B.image (· + t)) : ℕ) : ℂ)
          else 0)
      else 0

/-- The hop expression is a sequence of row sums of a constant term of a rational element. -/
theorem hopCT_seq_towerSeq (r k : ℕ) (hr : 0 < r) (ζ : ℂ) :
    hopCT_seq (hopCT_towerSeq r k ζ) := by
  have hn : 0 < 2 * r := by omega
  unfold hopCT_towerSeq
  refine hopCT_seq_sum _ _ fun A hA ↦ hopCT_seq_sum _ _ fun J _ ↦
    hopCT_seq_sum _ _ fun B hB ↦ hopCT_seq_sum _ _ fun J' _ ↦ ?_
  have hA' := (hopLead_mem_seeds.mp hA).2.1
  have hB' := (hopLead_mem_seeds.mp hB).2.1
  by_cases hc : dirCount J 2 + dirCount J' 2 ≤ 2 * k
  · simp only [hc, ↓reduceIte]
    exact hopCT_seq_smul _ (hopCT_seq_shift _ (hopCT_seq_hardCount ℂ hn _ A B hA' hB'))
  · simp only [hc, ↓reduceIte]
    exact hopCT_seq_zero

/-- At the even indices the hop expression is the right-hand side of
`slice_htFreeEnergy_hopLead_finsum`. -/
theorem hopCT_towerSeq_two_mul (r k : ℕ) (ζ : ℂ) (j : ℕ) :
    hopCT_towerSeq r k ζ (2 * j) =
      ∑ A ∈ hopLead_seeds r, ∑ J ∈ hopLead_trees A,
        ∑ B ∈ hopLead_seeds r, ∑ J' ∈ hopLead_trees B,
          if dirCount J 1 + dirCount J' 1 ≤ 2 * j ∧ dirCount J 2 + dirCount J' 2 ≤ 2 * k then
            ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') *
              ((∑ᶠ t : ℤ × ℤ, hopHardCount (2 * j - (dirCount J 1 + dirCount J' 1))
                (2 * k - (dirCount J 2 + dirCount J' 2)) A (hopLead_shiftSet t B) : ℕ) : ℂ)
          else 0 := by
  unfold hopCT_towerSeq
  refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun J _ ↦
    Finset.sum_congr rfl fun B hB ↦ Finset.sum_congr rfl fun J' _ ↦ ?_
  by_cases h2 : dirCount J 2 + dirCount J' 2 ≤ 2 * k
  · by_cases h1 : dirCount J 1 + dirCount J' 1 ≤ 2 * j
    · simp only [h1, h2, and_self, ↓reduceIte]
      congr 1
      have hfin : Function.HasFiniteSupport fun t : ℤ × ℤ ↦
          hopHardCount (2 * j - (dirCount J 1 + dirCount J' 1))
            (2 * k - (dirCount J 2 + dirCount J' 2)) A (hopLead_shiftSet t B) := by
        refine (Finset.finite_toSet (hopLead_shifts r
          (2 * j - (dirCount J 1 + dirCount J' 1) +
            (2 * k - (dirCount J 2 + dirCount J' 2))))).subset fun t ht ↦ ?_
        by_contra hnot
        exact (Function.mem_support.mp ht) (hopLead_hopHardCount_shiftSet_eq_zero hA hB
          fun hmem ↦ hnot (Finset.mem_coe.mpr hmem))
      exact ((Nat.castAddMonoidHom ℂ).map_finsum hfin).symm
    · simp only [h1, h2, false_and, ↓reduceIte, mul_zero]
  · simp only [h2, and_false, ↓reduceIte]

/-- **From the hop form to the recurrence (stage E2).** Statement C30 with the hop form of the
leading coefficients of the slices as a hypothesis `hB` (the conclusion of
`slice_htFreeEnergy_hopLead_finsum` for every `j`): the rest of the argument — hard-core paths
as signed free paths, free paths as constant terms of rational functions, constant terms are
P-recursive — does not involve the slices. -/
theorem hopCT_tower_of_hopForm (r k : ℕ) (hr : 2 ≤ r) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r)
    (R : ℕ → RatFunc ℚ)
    (hR : ∀ j, ((R j : RatFunc ℚ) : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩))
    (a : ℕ → ℂ)
    (ha : ∀ j, 2 * r - 1 ≤ j + k →
      Tendsto (fun q : ℂ ↦ (1 - q ^ r) ^ (2 * (j + k) + 3 - 4 * r) *
        RatFunc.eval (algebraMap ℚ ℂ) q (R j)) (𝓝[≠] ζ) (𝓝 (a j)))
    (hB : ∀ j l : ℕ, j + k = 2 * r - 1 + l →
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) * R j) =
        ∑ A ∈ hopLead_seeds r, ∑ J ∈ hopLead_trees A,
          ∑ B ∈ hopLead_seeds r, ∑ J' ∈ hopLead_trees B,
            if dirCount J 1 + dirCount J' 1 ≤ 2 * j ∧ dirCount J 2 + dirCount J' 2 ≤ 2 * k then
              ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') *
                ((∑ᶠ t : ℤ × ℤ, hopHardCount (2 * j - (dirCount J 1 + dirCount J' 1))
                  (2 * k - (dirCount J 2 + dirCount J' 2)) A (hopLead_shiftSet t B) : ℕ) : ℂ)
            else 0) :
    ∃ (d : ℕ) (c : Fin (d + 1) → ℂ[X]), c ≠ 0 ∧
      ∀ j, 2 * r - 1 ≤ j + k → ∑ i : Fin (d + 1), (c i).eval (j : ℂ) * a (j + i) = 0 := by
  have hP : IsPRecursive fun m ↦ if Even m then hopCT_towerSeq r k ζ m else 0 :=
    hopCT_seq_isPRecursive (hopCT_seq_even (hopCT_seq_towerSeq r k (by omega) ζ))
  have heven : ∀ j : ℕ, (fun m ↦ if Even m then hopCT_towerSeq r k ζ m else 0) (2 * j) =
      hopCT_towerSeq r k ζ (2 * j) := by
    intro j
    simp only [even_two_mul, ↓reduceIte]
  have hodd : ∀ j : ℕ, (fun m ↦ if Even m then hopCT_towerSeq r k ζ m else 0) (2 * j + 1) =
      0 := by
    intro j
    have hne : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.mpr ⟨j, rfl⟩
    simp only [hne, ↓reduceIte]
  have hab : ∀ j : ℕ, 2 * r - 1 - k ≤ j → a j = hopCT_towerSeq r k ζ (2 * j) := by
    intro j hj
    have hjk : 2 * r - 1 ≤ j + k := by omega
    obtain ⟨l, hl⟩ : ∃ l, j + k = 2 * r - 1 + l := ⟨j + k - (2 * r - 1), by omega⟩
    have hlim := tendsto_slice_htFreeEnergy_lead hζ (by omega) hjk (R j) (hR j)
    rw [tendsto_nhds_unique (ha j hjk) hlim, show 2 * (j + k) + 3 - 4 * r = 2 * l + 1 by omega,
      hB j l hl, hopCT_towerSeq_two_mul]
  obtain ⟨d, c, hc, h⟩ := ct_even_shape_from hP heven hodd (2 * r - 1 - k) hab
  exact ⟨d, c, hc, fun j hj ↦ h j (by omega)⟩

/-- **C30** (Corollary FK): for fixed `(r, k)` and primitive `ζ` the sequence
`j ↦ lim_{q → ζ} (1 - q^r)^{2(j+k) - 4r + 3} R_{j,k}(q)`, on `j + k ≥ 2r - 1`, is P-recursive. -/
theorem fixed_rk_tower_P_recursive (r k : ℕ) (hr : 2 ≤ r) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ r)
    (R : ℕ → RatFunc ℚ)
    (hR : ∀ j, ((R j : RatFunc ℚ) : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩))
    (a : ℕ → ℂ)
    (ha : ∀ j, 2 * r - 1 ≤ j + k →
      Tendsto (fun q : ℂ ↦ (1 - q ^ r) ^ (2 * (j + k) + 3 - 4 * r) *
        RatFunc.eval (algebraMap ℚ ℂ) q (R j)) (𝓝[≠] ζ) (𝓝 (a j))) :
    ∃ (d : ℕ) (c : Fin (d + 1) → ℂ[X]), c ≠ 0 ∧
      ∀ j, 2 * r - 1 ≤ j + k → ∑ i : Fin (d + 1), (c i).eval (j : ℂ) * a (j + i) = 0 :=
  hopCT_tower_of_hopForm r k hr ζ hζ R hR a ha fun j _ hjk ↦
    slice_htFreeEnergy_hopLead_finsum hζ hr hjk (R j) (hR j)

end Ising3D
