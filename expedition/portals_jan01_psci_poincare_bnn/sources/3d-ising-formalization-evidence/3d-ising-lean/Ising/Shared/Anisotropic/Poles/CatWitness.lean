import Ising.Shared.Anisotropic.Poles.CatAttach
import Ising.Shared.Anisotropic.Poles.CatTree

/-!
# The caterpillar witness: `a_cat(ζ) ≠ 0`

For `r ≥ 1` and a primitive `r`-th root of unity `ζ`, the creation amplitude of the caterpillar
with `r` spine bonds has the value

`a_cat(ζ) = ∏_{l=1}^{r-1} 2 ζ^l / (1 - ζ^l)²  (= (-2)^{r-1} / r²)`,

in particular it does not vanish (`ratEval_bondAmp_catBonds_ne_zero`). Together with the
uniqueness of the all-odd spanning tree of the caterpillar's sites this is the witness of L9
(`exists_caterpillar_witness`).

The proof is a finite computation in `ℂ`, at `q = ζ`. By `ratEval_bondAmp` the value is the chain
sum of the complex gains. `markedAmpAt ζ b j J` is the chain sum of `J` for the weight
`ζ^{|∂F|/2} * ζ^{j [b ∈ F]}`: the bond `b` carries the mark `ζ^j`. For the caterpillar with
`n + 1` spine bonds, marked at its last spine bond with `j = r - (n + 1)`, the full set is
resonant (its weight is `ζ^r = 1`) and no other non-empty sub-bond-set is. Attaching the next
cubic vertex (`chainSum_attach_resonant`) gives
`markedAmpAt (n + 2 spine bonds, mark j) = 2 ζ^{j+1} / (1 - ζ^{j+1})² *
  markedAmpAt (n + 1 spine bonds, mark j + 1)`,
and the caterpillar with one spine bond has amplitude `1`.
-/

open Finset

namespace Ising3D

/-! ### Marked weights and amplitudes at a root of unity -/

/-- The weight `ζ^{|∂F|/2}` of a bond set `F`, multiplied by the mark `ζ^j` if `F` contains the
bond `b`. -/
noncomputable def markedWeightAt (ζ : ℂ) (b : Bond) (j : ℕ) (F : Finset Bond) : ℂ :=
  ζ ^ ((oddSites F).card / 2) * if b ∈ F then ζ ^ j else 1

/-- The chain sum of `J` for the gains `w / (1 - w)` of the marked weight
`w = markedWeightAt ζ b j`. For `j = 0` it is the chain sum of the gains `bondGainAt ζ`, i.e.
the value `a_J(ζ)` of the creation amplitude when `J` is an all-odd spanning tree. -/
noncomputable def markedAmpAt (ζ : ℂ) (b : Bond) (j : ℕ) (J : Finset Bond) : ℂ :=
  chainSum (chainGain (markedWeightAt ζ b j)) J

/-- The marked weight of the empty set is `1`. -/
theorem markedWeightAt_empty (ζ : ℂ) (b : Bond) (j : ℕ) : markedWeightAt ζ b j ∅ = 1 := by
  simp [markedWeightAt, oddSites_empty]

/-- The marked weight as a single power of `ζ`. -/
theorem markedWeightAt_eq_pow (ζ : ℂ) (b : Bond) (j : ℕ) (F : Finset Bond) :
    markedWeightAt ζ b j F = ζ ^ ((oddSites F).card / 2 + if b ∈ F then j else 0) := by
  rw [markedWeightAt]
  split_ifs <;> simp [pow_add]

/-- The marked weight of a bond set that does not contain the marked bond. -/
theorem markedWeightAt_of_notMem (ζ : ℂ) {b : Bond} (j : ℕ) {F : Finset Bond} (hb : b ∉ F) :
    markedWeightAt ζ b j F = ζ ^ ((oddSites F).card / 2) := by
  simp [markedWeightAt, hb]

/-- Without mark (`j = 0`) the marked amplitude is the chain sum of the complex gains
`ζ^m / (1 - ζ^m)`. -/
theorem markedAmpAt_zero (ζ : ℂ) (b : Bond) (J : Finset Bond) :
    markedAmpAt ζ b 0 J = chainSum (bondGainAt ζ) J := by
  rw [markedAmpAt]
  refine chainSum_congr fun F _ _ ↦ ?_
  simp [chainGain, markedWeightAt, bondGainAt]

/-- The marked amplitude of a single bond is `1`. -/
theorem markedAmpAt_singleton (ζ : ℂ) (b : Bond) (j : ℕ) (c : Bond) :
    markedAmpAt ζ b j {c} = 1 :=
  chainSum_singleton _ c

/-! ### The spine transfer -/

/-- **Spine transfer at a root of unity.** Let `ζ` be a primitive `r`-th root of unity and
`n + 2 + j = r`. The marked amplitude of the caterpillar with `n + 2` spine bonds, with the mark
`ζ^j` on its last spine bond, is `2 ζ^{j+1} / (1 - ζ^{j+1})²` times the marked amplitude of the
caterpillar with `n + 1` spine bonds, with the mark `ζ^{j+1}` on its last spine bond. -/
theorem markedAmpAt_catBonds_succ {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (x₀ : Site)
    {n j : ℕ} (h : n + 2 + j = r) :
    markedAmpAt ζ (catSpine x₀ (n + 1)) j (catBonds (n + 2) x₀) =
      2 * ζ ^ (j + 1) / (1 - ζ ^ (j + 1)) ^ 2 *
        markedAmpAt ζ (catSpine x₀ n) (j + 1) (catBonds (n + 1) x₀) := by
  have hl : catLeg x₀ (n + 1) ∉ catBonds (n + 1) x₀ := catLeg_notMem_catBonds (n + 1) x₀
  have he' : catSpine x₀ (n + 1) ∉ catBonds (n + 1) x₀ := catSpine_notMem_catBonds (n + 1) x₀
  have hle : catLeg x₀ (n + 1) ≠ catSpine x₀ (n + 1) :=
    (catSpine_ne_catLeg x₀ (n + 1) (n + 1)).symm
  have heT : catSpine x₀ n ∈ catBonds (n + 1) x₀ := catSpine_mem_catBonds (Nat.lt_succ_self n) x₀
  have hw : ∀ F, F ⊆ catBonds (n + 1) x₀ →
      markedWeightAt ζ (catSpine x₀ (n + 1)) j F = ζ ^ ((oddSites F).card / 2) :=
    fun F hF ↦ markedWeightAt_of_notMem ζ j fun hmem ↦ he' (hF hmem)
  have hwl : ∀ F, F ⊆ catBonds (n + 1) x₀ →
      markedWeightAt ζ (catSpine x₀ (n + 1)) j (insert (catLeg x₀ (n + 1)) F) =
        markedWeightAt ζ (catSpine x₀ (n + 1)) j F * if catSpine x₀ n ∈ F then 1 else ζ := by
    intro F hF
    have hnot : catSpine x₀ (n + 1) ∉ insert (catLeg x₀ (n + 1)) F := by
      rw [Finset.mem_insert, not_or]
      exact ⟨hle.symm, fun hmem ↦ he' (hF hmem)⟩
    rw [hw F hF, markedWeightAt_of_notMem ζ j hnot, card_oddSites_insert_catLeg hF]
    split_ifs <;> simp [pow_succ]
  have hwe : ∀ F, F ⊆ catBonds (n + 1) x₀ →
      markedWeightAt ζ (catSpine x₀ (n + 1)) j (insert (catSpine x₀ (n + 1)) F) =
        markedWeightAt ζ (catSpine x₀ (n + 1)) j F *
          if catSpine x₀ n ∈ F then ζ ^ j else ζ * ζ ^ j := by
    intro F hF
    rw [hw F hF, markedWeightAt, card_oddSites_insert_catSpine hF]
    simp only [Finset.mem_insert_self, ↓reduceIte]
    split_ifs <;> simp [pow_succ, mul_assoc]
  have hwle : ∀ F, F ⊆ catBonds (n + 1) x₀ →
      markedWeightAt ζ (catSpine x₀ (n + 1)) j
          (insert (catLeg x₀ (n + 1)) (insert (catSpine x₀ (n + 1)) F)) =
        markedWeightAt ζ (catSpine x₀ (n + 1)) j F * (ζ * ζ ^ j) := by
    intro F hF
    have hmem : catSpine x₀ (n + 1) ∈
        insert (catLeg x₀ (n + 1)) (insert (catSpine x₀ (n + 1)) F) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    rw [hw F hF, markedWeightAt, card_oddSites_insert_catLeg_catSpine hF]
    simp only [hmem, ↓reduceIte, pow_succ, mul_assoc]
  have hnd : ∀ B, B ⊂ insert (catLeg x₀ (n + 1))
      (insert (catSpine x₀ (n + 1)) (catBonds (n + 1) x₀)) → B ≠ ∅ →
      markedWeightAt ζ (catSpine x₀ (n + 1)) j B ≠ 1 := by
    intro B hB hne
    rw [← catBonds_succ_succ] at hB
    have hm := card_oddSites_half_of_isOddSpanTree
      (isOddSpanTree_catBonds (Nat.succ_le_succ (Nat.zero_le (n + 1))) x₀) hB hne
    rw [card_catSites (Nat.succ_le_succ (Nat.zero_le (n + 1))) x₀,
      Nat.mul_div_cancel_left _ two_pos] at hm
    rw [markedWeightAt_eq_pow]
    refine hζ.pow_ne_one_of_pos_of_lt ?_ ?_ <;> split_ifs <;> omega
  have hres : markedWeightAt ζ (catSpine x₀ (n + 1)) j (catBonds (n + 1) x₀) * (ζ * ζ ^ j) =
      1 := by
    rw [hw _ Finset.Subset.rfl, oddSites_catBonds (Nat.succ_le_succ (Nat.zero_le n)) x₀,
      card_catSites (Nat.succ_le_succ (Nat.zero_le n)) x₀, Nat.mul_div_cancel_left _ two_pos,
      ← pow_succ', ← pow_add, show n + 1 + (j + 1) = r by omega]
    exact hζ.pow_eq_one
  have key := chainSum_attach_resonant (markedWeightAt ζ (catSpine x₀ (n + 1)) j)
    (markedWeightAt_empty ζ _ j) ζ (ζ ^ j) heT hl he' hle hwl hwe hwle hnd hres
  rw [markedAmpAt, catBonds_succ_succ, key, markedAmpAt, ← pow_succ']
  congr 1
  refine chainSum_congr fun F hF _ ↦ ?_
  rw [chainGain, chainGain, hw F hF.subset, markedWeightAt]

/-- The marked amplitude of the caterpillar with `n + 1` spine bonds, with the resonant mark
`ζ^j`, `n + 1 + j = r`, on its last spine bond, is `∏_{i < n} 2 ζ^{j+1+i} / (1 - ζ^{j+1+i})²`. -/
theorem markedAmpAt_catBonds {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (x₀ : Site) :
    ∀ n j : ℕ, n + 1 + j = r →
      markedAmpAt ζ (catSpine x₀ n) j (catBonds (n + 1) x₀) =
        ∏ i ∈ Finset.range n, 2 * ζ ^ (j + 1 + i) / (1 - ζ ^ (j + 1 + i)) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro j _
    rw [catBonds_one, markedAmpAt_singleton, Finset.range_zero, Finset.prod_empty]
  | succ n ih =>
    intro j h
    rw [markedAmpAt_catBonds_succ hζ x₀ (by omega), ih (j + 1) (by omega),
      Finset.prod_range_succ', mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [show j + 1 + 1 + i = j + 1 + (i + 1) by omega]

/-! ### The witness -/

/-- **(W), value.** For `r ≥ 1` and a primitive `r`-th root of unity `ζ`, the creation amplitude
of the caterpillar with `r` spine bonds has the value `∏_{l=1}^{r-1} 2 ζ^l / (1 - ζ^l)²`
at `ζ`. -/
theorem ratEval_bondAmp_catBonds {ζ : ℂ} {r : ℕ} (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r)
    (x₀ : Site) :
    ratEval ζ (bondAmp (catBonds r x₀)) =
      ∏ i ∈ Finset.range (r - 1), 2 * ζ ^ (i + 1) / (1 - ζ ^ (i + 1)) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [ratEval_bondAmp hζ (isOddSpanTree_catBonds hr x₀) (card_catSites hr x₀),
    ← markedAmpAt_zero ζ (catSpine x₀ n), markedAmpAt_catBonds hζ x₀ n 0 (by omega),
    Nat.add_sub_cancel]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [show 0 + 1 + i = i + 1 by omega]

/-- **(W).** For `r ≥ 1` and a primitive `r`-th root of unity `ζ`, the creation amplitude of the
caterpillar with `r` spine bonds does not vanish at `ζ`. -/
theorem ratEval_bondAmp_catBonds_ne_zero {ζ : ℂ} {r : ℕ} (hr : 1 ≤ r)
    (hζ : IsPrimitiveRoot ζ r) (x₀ : Site) : ratEval ζ (bondAmp (catBonds r x₀)) ≠ 0 := by
  rw [ratEval_bondAmp_catBonds hr hζ x₀, Finset.prod_ne_zero_iff]
  intro i hi
  have hi' : i + 1 < r := by
    have := Finset.mem_range.mp hi
    omega
  have h1 : ζ ^ (i + 1) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i) hi'
  have h0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ h0))
    (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h1)))

/-- **The caterpillar witness (L9).** For `r ≥ 1` and a primitive `r`-th root of unity `ζ` there
are a set `S` of `2r` sites in the plane `x 0 = 0` and a bond set `J` such that `J` is the only
all-odd spanning tree of `S` and the creation amplitude of `J` does not vanish at `ζ`. -/
theorem exists_caterpillar_witness {ζ : ℂ} {r : ℕ} (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r) :
    ∃ (S : Finset Site) (J : Finset Bond), (∀ x ∈ S, x 0 = 0) ∧ S.card = 2 * r ∧
      IsOddSpanTree J S ∧ (∀ J' ⊆ bonds S, IsOddSpanTree J' S → J' = J) ∧
      ratEval ζ (bondAmp J) ≠ 0 :=
  ⟨catSites r 0, catBonds r 0, catSites_plane rfl, card_catSites hr 0,
    isOddSpanTree_catBonds hr 0, fun _ _ h ↦ eq_catBonds_of_isOddSpanTree h,
    ratEval_bondAmp_catBonds_ne_zero hr hζ 0⟩

/-- **The caterpillar witness in a box.** For `2 ≤ r ≤ N` the witness can be placed in the
`(N + 1) × (N + 1)` cross-section so that it meets the two far faces `x 1 = N` (the end of the
spine) and `x 2 = N` (the tip of the first leg): base site `(0, N - r, N - 1)`. -/
theorem exists_caterpillar_witness_crossSection {ζ : ℂ} {r N : ℕ} (hr : 2 ≤ r) (hN : r ≤ N)
    (hζ : IsPrimitiveRoot ζ r) :
    ∃ (S : Finset Site) (J : Finset Bond), S ⊆ crossSection (N + 1) (N + 1) ∧
      (∃ x ∈ S, x 1 = (N : ℤ)) ∧ (∃ x ∈ S, x 2 = (N : ℤ)) ∧ S.card = 2 * r ∧
      IsOddSpanTree J S ∧ (∀ J' ⊆ bonds S, IsOddSpanTree J' S → J' = J) ∧
      ratEval ζ (bondAmp J) ≠ 0 := by
  have hr1 : 1 ≤ r := by omega
  refine ⟨catSites r ![0, (N : ℤ) - r, (N : ℤ) - 1], catBonds r ![0, (N : ℤ) - r, (N : ℤ) - 1],
    ?_, ⟨catSpineSite _ r, catSpineSite_mem_catSites le_rfl _, ?_⟩,
    ⟨catTip _ 1, catTip_mem_catSites le_rfl hr _, ?_⟩, card_catSites hr1 _,
    isOddSpanTree_catBonds hr1 _, fun _ _ h ↦ eq_catBonds_of_isOddSpanTree h,
    ratEval_bondAmp_catBonds_ne_zero hr1 hζ _⟩
  · refine catSites_subset_crossSection rfl ?_ ?_ ?_ ?_ <;> simp <;> omega
  · simp [catSpineSite_apply]
  · simp [catTip_apply]

end Ising3D
