import Ising.Shared.HighField.Operator.LimitRow

/-!
# AOO construction, stage S9: comparison of the infinite and the torus moments

For a `D`-local interaction `v` in the parameter ball, the reduction `Π_L Γ_A(v)` of the
infinite-volume moment and the exact torus moment `Γ_{π_L(A)}(P_L v)` of the periodisation
both satisfy the moment recursion with the SAME rows, as long as `π_L` is injective on `A`: the
infinite moments by their defining recursion (lexicographic pivot `i`), the torus moments
because the exact moments satisfy the pivot identity at every pivot, in particular at `π_L(i)`.
Their difference `Δ_A` therefore satisfies

`Δ_A = Σ_C Π_L(F_{i, C}) Δ_{(A \ {i}) ∪ C}`,

where only the sets `C` in the box of radius `D` around `i` contribute, and the rows have norm
at most `ρ = 21/43` (`aooLimit_delta_step`). Since `‖Δ‖ ≤ 1` and the successors of a `kD`-small
set are `(k + 1) D`-small, induction gives `‖Δ_A‖ ≤ ρ^j` for every `kD`-small set `A` with
`(k + j) D < L` (`aooLimit_moment_compare`): the moments of the torus converge to the reduced
infinite-volume moments exponentially fast in `L / D`.
-/

open Finset

namespace Ising3D

noncomputable section

/-- The lexicographic pivot of a nonempty finite set belongs to the set. -/
theorem aooLimit_aooPivot_mem (A : AooNE) : aooPivot A ∈ A.1 := by
  unfold aooPivot
  have h := Finset.min'_mem (A.1.image toLex) (A.2.image _)
  obtain ⟨a, ha, hmin⟩ := Finset.mem_image.1 h
  rw [← hmin]
  exact ha

/-! ### The infinite-volume moments of all finite sets -/

/-- The infinite-volume moments `Γ_A(u)`, for all finite sets (`Γ_∅ = 1`). -/
def aooLimitGam (w : ℝ) (z : ℂ) (u : AooX) (A : Finset AooL2) : AooAlg :=
  if h : A.Nonempty then aooMoments w z u ⟨A, h⟩ else 1

variable {w : ℝ} {z : ℂ} {u : AooX}

/-- The moment of a nonempty set. -/
theorem aooLimitGam_of_nonempty {A : Finset AooL2} (h : A.Nonempty) :
    aooLimitGam w z u A = aooMoments w z u ⟨A, h⟩ := by
  unfold aooLimitGam
  simp only [h, ↓reduceDIte]

/-- The moment of the empty set is `1`. -/
theorem aooLimitGam_empty : aooLimitGam w z u ∅ = 1 := by
  unfold aooLimitGam
  simp

/-- The moments are bounded by `1` on the parameter domain. -/
theorem norm_aooLimitGam_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hu : ‖u‖ < 1 / 3) (A : Finset AooL2) : ‖aooLimitGam w z u A‖ ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · rw [aooLimitGam_empty, norm_one]
  · rw [aooLimitGam_of_nonempty h]
    exact (norm_aooMoments_le hw0 hw1 hz hu _).trans (by norm_num)

/-- **The moment equation**, for the moments of all finite sets:
`Γ_A = Σ_C F_{i(A), C} Γ_{(A \ {i(A)}) ∪ C}`. -/
theorem aooLimitGam_eq (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) (hu : ‖u‖ < 1 / 3)
    (A : AooNE) :
    aooLimitGam w z u A.1 = ∑' C : Finset AooL2, aooSlice (aooRow w z u (aooPivot A)) C *
      aooLimitGam w z u (A.1.erase (aooPivot A) ∪ C) := by
  rw [aooLimitGam_of_nonempty A.2]
  exact aooMoments_eq hw0 hw1 hz hu A

/-! ### The difference of the moments -/

/-- The periodisation of an interaction of the parameter ball has conditional increments of
norm at most `1/3`. -/
theorem aooLimit_norm_aooTorusH_le {L : ℕ} [NeZero L] {v : AooX} (hv3 : ‖v‖ ≤ 1 / 3)
    (i : AooTL L) : ‖aooTorusH L (aooLimitPer L v) i‖ ≤ 1 / 3 :=
  aooTorusLog_norm_aooTorusH_le (aooTorusInv_aooLimitPer L v)
    ((aooNormL_aooLimitPer_le L v).trans hv3) i

/-- **One step of the comparison.** Let `v` be `D`-local in the parameter ball, `D < L`, and let
`A` be a nonempty finite set on which the reduction modulo `L` is injective, with lexicographic
pivot `i`. If the differences `Π_L Γ_S(v) - Γ_{π_L(S)}(P_L v)` are bounded by `δ` at the
successors `S = (A \ {i}) ∪ C`, `C` in the box of radius `D` around `i`, then the difference at
`A` is bounded by `ρ δ`, `ρ = 21/43`. -/
theorem aooLimit_delta_step (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {D L : ℕ}
    [NeZero L] (hDL : D < L) {v : AooX} (hv : aooLimitLocal D v) (hv3 : ‖v‖ < 1 / 3)
    {A : Finset AooL2} (hA : A.Nonempty) (hinj : Set.InjOn (aooLimitProj L) A) {δ : ℝ}
    (hδ : ∀ C : Finset AooL2, aooLimitNear D (aooPivot ⟨A, hA⟩) C →
      ‖aooLimitPi L (aooLimitGam w z v (A.erase (aooPivot ⟨A, hA⟩) ∪ C)) -
        aooLimitGamL L w z (aooLimitPer L v)
          (aooLimitImg L (A.erase (aooPivot ⟨A, hA⟩) ∪ C))‖ ≤ δ) :
    ‖aooLimitPi L (aooLimitGam w z v A) -
      aooLimitGamL L w z (aooLimitPer L v) (aooLimitImg L A)‖ ≤ 21 / 43 * δ := by
  obtain ⟨i, hi⟩ : ∃ i, i = aooPivot ⟨A, hA⟩ := ⟨_, rfl⟩
  rw [← hi] at hδ
  have hiA : i ∈ A := hi ▸ aooLimit_aooPivot_mem ⟨A, hA⟩
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ ∅ (fun c hc ↦ by simp at hc))
  have hH : ∀ i' : AooTL L, ‖aooTorusH L (aooLimitPer L v) i'‖ ≤ 1 / 3 :=
    aooLimit_norm_aooTorusH_le hv3.le
  obtain ⟨F, hF⟩ : ∃ F : AooMix, F = aooRow w z v i := ⟨_, rfl⟩
  have hFn : ‖F‖ ≤ 21 / 43 := hF ▸ norm_aooRow_le hw0 hw1 hz hv3 i
  have hsa : Summable fun C : Finset AooL2 ↦ ‖aooLimitPi L (aooSlice F C)‖ :=
    aooLimit_summable_norm_pi_slice L F
  have hρ : ∑' C : Finset AooL2, ‖aooLimitPi L (aooSlice F C)‖ ≤ 21 / 43 :=
    (hsa.tsum_le_tsum (fun C ↦ norm_aooLimitPush_le _ _) (summable_norm_aooSlice F)).trans
      ((tsum_norm_aooSlice F).le.trans hFn)
  -- the reduced infinite recursion
  have e1 : aooLimitPi L (aooLimitGam w z v A) = ∑' C : Finset AooL2,
      aooLimitPi L (aooSlice F C) * aooLimitPi L (aooLimitGam w z v (A.erase i ∪ C)) := by
    have h := aooLimitGam_eq hw0 hw1 hz hv3 ⟨A, hA⟩
    rw [← hi, ← hF] at h
    have hs1 : Summable fun C : Finset AooL2 ↦
        aooSlice F C * aooLimitGam w z v (A.erase i ∪ C) :=
      (aoo_row_tsum_le (summable_norm_aooSlice F) le_rfl zero_le_one
        (fun C ↦ norm_aooLimitGam_le hw0 hw1 hz hv3 _)).1
    have h2 : aooLimitGam w z v A = ∑' C : Finset AooL2,
        aooSlice F C * aooLimitGam w z v (A.erase i ∪ C) := h
    rw [h2, (aooLimitPi L).map_tsum hs1]
    exact tsum_congr fun C ↦ aooLimitPush_mul _ _ _
  -- the torus pivot identity at the reduced pivot
  have e2 : aooLimitGamL L w z (aooLimitPer L v) (aooLimitImg L A) = ∑' C : Finset AooL2,
      aooLimitPi L (aooSlice F C) *
        aooLimitGamL L w z (aooLimitPer L v) (aooLimitImg L (A.erase i ∪ C)) := by
    have hi' : aooLimitProj L i ∈ aooLimitImg L A := mem_aooLimitImg.2 ⟨i, hiA, rfl⟩
    rw [aooLimitGamL_pivot hw0 hw1 hz hH hi',
      ← aooLimitPiMix_aooRow hDL hv hw0 hw1 hz hv3 i, ← hF, aooLimit_sum_slice_piMix]
    refine tsum_congr fun C ↦ ?_
    rw [aooLimitImg_union, aooLimitImg_erase hinj hiA]
  have hsP := (aoo_row_tsum_le hsa hρ zero_le_one
    (E := fun C : Finset AooL2 ↦ aooLimitPi L (aooLimitGam w z v (A.erase i ∪ C)))
    (fun C ↦ (norm_aooLimitPush_le _ _).trans (norm_aooLimitGam_le hw0 hw1 hz hv3 _))).1
  have hsL := (aoo_row_tsum_le hsa hρ zero_le_one
    (E := fun C : Finset AooL2 ↦
      aooLimitGamL L w z (aooLimitPer L v) (aooLimitImg L (A.erase i ∪ C)))
    (fun C ↦ norm_aooLimitGamL_le hw0 hw1 hz hH _)).1
  rw [e1, e2, ← hsP.tsum_sub hsL]
  refine (tsum_of_norm_bounded (hsa.hasSum.mul_right δ) fun C ↦ ?_).trans
    (mul_le_mul_of_nonneg_right hρ hδ0)
  rw [← mul_sub]
  by_cases hC : aooLimitNear D i C
  · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hδ C hC) (norm_nonneg _))
  · have h0 : aooSlice F C = 0 := hF ▸ aooLimit_aooSlice_aooRow_eq_zero hv hw0 hw1 hz hv3 hC
    rw [h0, map_zero, zero_mul, norm_zero, zero_mul]

/-- **Comparison of the moments.** Let `v` be `D`-local in the parameter ball. For every
`kD`-small finite set `A`, `k ≥ 1`, and every `j` with `(k + j) D < L`,
`‖Π_L Γ_A(v) - Γ_{π_L(A)}(P_L v)‖ ≤ ρ^j`, `ρ = 21/43`. -/
theorem aooLimit_moment_compare (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {D L : ℕ}
    [NeZero L] {v : AooX} (hv : aooLimitLocal D v) (hv3 : ‖v‖ < 1 / 3) (j : ℕ) :
    ∀ (k : ℕ) (A : Finset AooL2), 1 ≤ k → aooLimitSmall (k * D) A → (k + j) * D < L →
      ‖aooLimitPi L (aooLimitGam w z v A) -
        aooLimitGamL L w z (aooLimitPer L v) (aooLimitImg L A)‖ ≤ (21 / 43 : ℝ) ^ j := by
  have hH : ∀ i' : AooTL L, ‖aooTorusH L (aooLimitPer L v) i'‖ ≤ 1 / 3 :=
    aooLimit_norm_aooTorusH_le hv3.le
  induction j with
  | zero =>
    intro k A _ _ _
    rw [pow_zero]
    rcases A.eq_empty_or_nonempty with rfl | hne
    · rw [aooLimitGam_empty, aooLimitImg_empty, aooLimitGamL_empty, aooLimitPush_one, sub_self,
        norm_zero]
      exact zero_le_one
    · have h1 : ‖aooLimitPi L (aooLimitGam w z v A)‖ ≤ 21 / 43 := by
        refine (norm_aooLimitPush_le _ _).trans ?_
        rw [aooLimitGam_of_nonempty hne]
        exact norm_aooMoments_le hw0 hw1 hz hv3 _
      have h2 : ‖aooLimitGamL L w z (aooLimitPer L v) (aooLimitImg L A)‖ ≤ 21 / 43 := by
        rw [aooLimitGamL_of_nonempty (aooLimitImg_nonempty hne)]
        exact norm_aooTorusMoments_le hw0 hw1 hz hH _ _
      refine (norm_sub_le _ _).trans ?_
      linarith
  | succ j ih =>
    intro k A hk hA hL
    rcases A.eq_empty_or_nonempty with rfl | hne
    · rw [aooLimitGam_empty, aooLimitImg_empty, aooLimitGamL_empty, aooLimitPush_one, sub_self,
        norm_zero]
      positivity
    · have hDk : D ≤ k * D := Nat.le_mul_of_pos_left D (by omega)
      have hkL : k * D < L :=
        lt_of_le_of_lt (Nat.mul_le_mul_right D (by omega)) hL
      have hDL : D < L := lt_of_le_of_lt hDk hkL
      have hstep := aooLimit_delta_step hw0 hw1 hz hDL hv hv3 hne
        (aooLimitProj_injOn hkL hA) (δ := (21 / 43 : ℝ) ^ j) (fun C hC ↦ ?_)
      · rw [pow_succ']
        exact hstep
      · refine ih (k + 1) _ (by omega) ?_ ?_
        · have h := aooLimitSmall_succ hDk hA (aooLimit_aooPivot_mem ⟨A, hne⟩) hC
          rwa [add_one_mul]
        · have e : k + 1 + j = k + (j + 1) := by omega
          rwa [e]

end

end Ising3D
