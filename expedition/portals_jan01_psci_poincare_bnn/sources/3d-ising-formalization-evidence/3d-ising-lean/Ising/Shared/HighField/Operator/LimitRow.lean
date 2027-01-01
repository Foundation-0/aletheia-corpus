import Ising.Shared.HighField.Operator.LimitTorus

/-!
# AOO construction, stage S9: the rows of a local interaction and of its periodisation

For a `D`-local interaction `v` and `D < L` (no collisions) the reduction modulo `L` maps the
conditional increments, and hence the rows, of `v` EXACTLY to those of the periodisation
`P_L v` on the torus:

* `aooLimitPiMix_aooHRow`: `Π_L H_i(v) = H_{π_L(i)}(P_L v)`;
* `aooLimitPiMix_aooRow`: `Π_L F_i(v) = F_{π_L(i)}(P_L v)` (the reductions are continuous algebra
  homomorphisms, so they commute with the exponential and with `Y ↦ Y / (1 + Y)`).

The rows of a `D`-local interaction are local: the outgoing coefficient `F_{i, C}` vanishes
unless `C` lies in the box of radius `D` around `i` (`aooLimit_aooSlice_aooRow_eq_zero`),
because the series supported on the outgoing subsets of a fixed set form a closed subalgebra.
If `A` is `s`-small, `D ≤ s`, and `C` lies in that box around a point of `A`, then
`(A \ {i}) ∪ C` is `(s + D)`-small (`aooLimitSmall_succ`).
-/

open Finset

namespace Ising3D

noncomputable section

/-! ### The conditional increments -/

/-- **The reduction of the conditional increment of a local interaction is the conditional
increment of its periodisation**: `Π_L H_i(v) = H_{π_L(i)}(P_L v)` for `D`-local `v` and
`D < L`. -/
theorem aooLimitPiMix_aooHRow {D L : ℕ} [NeZero L] (hDL : D < L) {v : AooX}
    (hv : aooLimitLocal D v) (i : AooL2) :
    aooLimitPiMix L (aooHRow v i) = aooTorusH L (aooLimitPer L v) (aooLimitProj L i) := by
  classical
  refine Subtype.ext (funext fun q ↦ ?_)
  obtain ⟨C', B'⟩ := q
  -- the coefficient of the reduction as a sum over the rooted sets
  have h1 : (aooLimitPiMix L (aooHRow v i)).1 (C', B') = ∑' A : AooRooted,
      if (aooLimitImg L ((aooShiftSet i A.1).erase i), (∅ : Finset (AooTL L))) = (C', B') then
        (v : lp (fun _ : AooRooted ↦ ℂ) 1) A else 0 := by
    rw [aooLimitPush_apply]
    have hsupp : Function.support (fun p : Finset AooL2 × Finset AooL2 ↦
        if (aooLimitHomMix L).toFun p = (C', B') then (aooHRow v i).1 p else 0) ⊆
        Set.range (aooRowIndex i) := by
      intro p hp
      by_contra hr
      refine hp ?_
      show (if (aooLimitHomMix L).toFun p = (C', B') then (aooHRow v i).1 p else 0) = 0
      rw [aooHRow_apply, aooHRowFun_eq_zero hr, ite_self]
    rw [← (aooRowIndex_injective i).tsum_eq hsupp]
    refine tsum_congr fun A ↦ ?_
    rw [aooHRow_apply, aooHRowFun_aooRowIndex]
    rfl
  -- the reduction of the index of a small rooted set
  have key : ∀ A : AooRooted, aooLimitSmall D A.1 →
      aooLimitImg L ((aooShiftSet i A.1).erase i) =
        ((aooLimitImg L A.1).image (· + aooLimitProj L i)).erase (aooLimitProj L i) := by
    intro A hA
    have hs : aooLimitSmall D (aooShiftSet i A.1) := (aooLimitSmall_aooShiftSet i).2 hA
    have hi : i ∈ aooShiftSet i A.1 := mem_aooShiftSet.2 (by simpa using A.2)
    rw [aooLimitImg_erase (aooLimitProj_injOn hDL hs) hi, aooLimitImg_aooShiftSet]
  have hmem : ∀ A : AooRooted,
      aooLimitProj L i ∈ (aooLimitImg L A.1).image (· + aooLimitProj L i) := fun A ↦
    Finset.mem_image.2 ⟨0, mem_aooLimitImg.2 ⟨0, A.2, map_zero _⟩, zero_add _⟩
  rw [h1, aooTorusH_apply]
  by_cases hB : B' = ∅
  · subst hB
    by_cases hC : aooLimitProj L i ∈ C'
    · have h0 : ∀ A : AooRooted,
          (if (aooLimitImg L ((aooShiftSet i A.1).erase i), (∅ : Finset (AooTL L))) =
            (C', ∅) then (v : lp (fun _ : AooRooted ↦ ℂ) 1) A else 0) = 0 := by
        intro A
        by_cases hA : aooLimitSmall D A.1
        · have hne : ¬ (aooLimitImg L ((aooShiftSet i A.1).erase i),
              (∅ : Finset (AooTL L))) = (C', ∅) := by
            intro h
            have h2 : aooLimitImg L ((aooShiftSet i A.1).erase i) = C' := congrArg Prod.fst h
            rw [key A hA] at h2
            rw [← h2] at hC
            exact Finset.notMem_erase _ _ hC
          simp only [hne, ↓reduceIte]
        · rw [hv A hA, ite_self]
      simp only [h0, tsum_zero, hC, not_true_eq_false, and_false, ↓reduceIte]
    · simp only [hC, not_false_eq_true, and_self, ↓reduceIte]
      rw [aooLimitPer_eq_tsum_lift hDL hv (Finset.mem_insert_self _ C')]
      refine tsum_congr fun A ↦ ?_
      by_cases hA : aooLimitSmall D A.1
      · have hiff : (aooLimitImg L ((aooShiftSet i A.1).erase i), (∅ : Finset (AooTL L))) =
            (C', ∅) ↔
            (aooLimitImg L A.1).image (· + aooLimitProj L i) = insert (aooLimitProj L i) C' := by
          rw [Prod.mk.injEq, key A hA]
          constructor
          · rintro ⟨h, -⟩
            rw [← h, Finset.insert_erase (hmem A)]
          · intro h
            rw [h, Finset.erase_insert hC]
            exact ⟨rfl, rfl⟩
        simp only [hiff]
      · rw [hv A hA, ite_self, ite_self]
  · have h0 : ∀ A : AooRooted,
        (if (aooLimitImg L ((aooShiftSet i A.1).erase i), (∅ : Finset (AooTL L))) =
          (C', B') then (v : lp (fun _ : AooRooted ↦ ℂ) 1) A else 0) = 0 := by
      intro A
      have hne : ¬ (aooLimitImg L ((aooShiftSet i A.1).erase i), (∅ : Finset (AooTL L))) =
          (C', B') := fun h ↦ hB (congrArg Prod.snd h).symm
      simp only [hne, ↓reduceIte]
    simp only [h0, tsum_zero, hB, false_and, ↓reduceIte]

/-! ### The rows -/

/-- The reduction of `Y_i(v) = α_i e^{H_i(v)}` is `Y_{π_L(i)}(P_L v)`, for `D`-local `v` and
`D < L`. -/
theorem aooLimitPiMix_aooRowY {D L : ℕ} [NeZero L] (hDL : D < L) {v : AooX}
    (hv : aooLimitLocal D v) (w : ℝ) (z : ℂ) (i : AooL2) :
    aooLimitPiMix L (aooRowY w z v i) =
      aooTorusRowY L w z (aooLimitPer L v) (aooLimitProj L i) := by
  unfold aooRowY aooTorusRowY
  rw [aooLimitPush_mul, aooLimitPiMix_aooMixOfAlg, aooLimitPi_aooAlpha, aooLimitPush_exp,
    aooLimitPiMix_aooHRow hDL hv]

/-- **The reduction of the row of a local interaction is the row of its periodisation**:
`Π_L F_i(v) = F_{π_L(i)}(P_L v)` for `D`-local `v` in the parameter ball and `D < L`. -/
theorem aooLimitPiMix_aooRow {D L : ℕ} [NeZero L] (hDL : D < L) {v : AooX}
    (hv : aooLimitLocal D v) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    (hv3 : ‖v‖ < 1 / 3) (i : AooL2) :
    aooLimitPiMix L (aooRow w z v i) =
      aooTorusRow L w z (aooLimitPer L v) (aooLimitProj L i) := by
  have hY : ‖aooRowY w z v i‖ < 1 :=
    (norm_aooRowY_le hw0 hw1 hz hv3 i).trans_lt (by norm_num)
  unfold aooRow aooTorusRow
  rw [aooLimitPush_frac _ hY, aooLimitPiMix_aooRowY hDL hv]

/-! ### Locality of the rows -/

/-- The set `C` lies in the box of radius `D` around the site `i`. -/
def aooLimitNear (D : ℕ) (i : AooL2) (C : Finset AooL2) : Prop :=
  ∀ c ∈ C, c.1 - i.1 ≤ D ∧ i.1 - c.1 ≤ D ∧ c.2 - i.2 ≤ D ∧ i.2 - c.2 ≤ D

/-- The mixed series supported on the outgoing sets in the box of radius `D` around `i`, a
subalgebra of the mixed algebra. -/
def aooLimitRowSupp (D : ℕ) (i : AooL2) : Subalgebra ℂ AooMix :=
  aooLimitSupp (fun p : Finset AooL2 × Finset AooL2 ↦ aooLimitNear D i p.1)
    (fun c hc ↦ by simp at hc)
    (fun a b ha hb c hc ↦ by
      rcases Finset.mem_union.1 hc with h | h
      · exact ha c h
      · exact hb c h)

/-- The subalgebra of the mixed series supported near `i` is closed. -/
theorem aooLimitRowSupp_isClosed (D : ℕ) (i : AooL2) :
    IsClosed (aooLimitRowSupp D i : Set AooMix) :=
  aooLimitSupp_isClosed _ _ _

/-- The conditional increment of a `D`-local interaction is supported near `i`. -/
theorem aooHRow_mem_aooLimitRowSupp {D : ℕ} {v : AooX} (hv : aooLimitLocal D v) (i : AooL2) :
    aooHRow v i ∈ aooLimitRowSupp D i := by
  intro p hp
  rw [aooHRow_apply, aooHRowFun]
  split_ifs with h
  · rw [aooCoef_of_mem v (Finset.mem_insert_self i p.1)]
    refine hv _ fun hs ↦ hp ?_
    have hs' : aooLimitSmall D (insert i p.1) := (aooLimitSmall_aooShiftSet (-i)).1 hs
    intro c hc
    have h1 := hs' c (Finset.mem_insert_of_mem hc) i (Finset.mem_insert_self i p.1)
    have h2 := hs' i (Finset.mem_insert_self i p.1) c (Finset.mem_insert_of_mem hc)
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  · rfl

/-- Outgoing-constant mixed series are supported near every site. -/
theorem aooMixOfAlg_mem_aooLimitRowSupp (D : ℕ) (i : AooL2) (f : AooAlg) :
    aooMixOfAlg f ∈ aooLimitRowSupp D i := by
  intro p hp
  have hne : p.1 ≠ ∅ := by
    intro h
    refine hp fun c hc ↦ ?_
    rw [h] at hc
    simp at hc
  show (aooWl1Inr f).1 p = 0
  rw [aooWl1Inr_apply]
  simp only [hne, ↓reduceIte]

/-- **Locality of the rows**: the row `F_i(v)` of a `D`-local interaction in the parameter
ball is supported on the outgoing sets in the box of radius `D` around `i`. -/
theorem aooRow_mem_aooLimitRowSupp {D : ℕ} {v : AooX} (hv : aooLimitLocal D v) {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32) (hv3 : ‖v‖ < 1 / 3) (i : AooL2) :
    aooRow w z v i ∈ aooLimitRowSupp D i := by
  have hY : ‖aooRowY w z v i‖ < 1 :=
    (norm_aooRowY_le hw0 hw1 hz hv3 i).trans_lt (by norm_num)
  have hYm : aooRowY w z v i ∈ aooLimitRowSupp D i :=
    (aooLimitRowSupp D i).mul_mem (aooMixOfAlg_mem_aooLimitRowSupp D i _)
      (aooLimit_exp_mem (aooLimitRowSupp_isClosed D i) (aooHRow_mem_aooLimitRowSupp hv i))
  exact aooLimit_frac_mem (aooLimitRowSupp_isClosed D i) hYm hY

/-- The outgoing coefficient `F_{i, C}(v)` of the row of a `D`-local interaction vanishes
unless `C` lies in the box of radius `D` around `i`. -/
theorem aooLimit_aooSlice_aooRow_eq_zero {D : ℕ} {v : AooX} (hv : aooLimitLocal D v) {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32) (hv3 : ‖v‖ < 1 / 3) {i : AooL2}
    {C : Finset AooL2} (hC : ¬ aooLimitNear D i C) : aooSlice (aooRow w z v i) C = 0 := by
  refine Subtype.ext (funext fun B ↦ ?_)
  exact aooRow_mem_aooLimitRowSupp hv hw0 hw1 hz hv3 i (C, B) hC

/-- **Successors stay small**: if `A` is `s`-small, `D ≤ s`, `i ∈ A` and `C` lies in the box of
radius `D` around `i`, then `(A \ {i}) ∪ C` is `(s + D)`-small. -/
theorem aooLimitSmall_succ {s D : ℕ} (hD : D ≤ s) {A C : Finset AooL2} {i : AooL2}
    (hA : aooLimitSmall s A) (hi : i ∈ A) (hC : aooLimitNear D i C) :
    aooLimitSmall (s + D) (A.erase i ∪ C) := by
  have hDs : (D : ℤ) ≤ s := by exact_mod_cast hD
  intro a ha b hb
  push_cast
  rcases Finset.mem_union.1 ha with ha | ha <;> rcases Finset.mem_union.1 hb with hb | hb
  · have h := hA a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    omega
  · have h1 := hA a (Finset.mem_of_mem_erase ha) i hi
    have h2 := hC b hb
    omega
  · have h1 := hA i hi b (Finset.mem_of_mem_erase hb)
    have h2 := hC a ha
    omega
  · have h1 := hC a ha
    have h2 := hC b hb
    omega

end

end Ising3D
