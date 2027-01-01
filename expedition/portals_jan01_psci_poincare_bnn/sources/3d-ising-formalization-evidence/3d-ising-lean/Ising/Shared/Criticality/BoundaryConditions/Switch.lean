import Ising.Shared.Criticality.BoundaryConditions.Definitions
import Ising.Shared.Lattice.Currents.SwitchingLemma

/-!
# FV-ADCS, current layer: the nested switching lemma

Notes L0 / N1, ADCS Lemma 2.2, referee repair R7 (proved here). For `E_H ⊆ E_G`, a pair of
sources `{c, d}` of the current on the *small* bond set `E_H` can be moved to the current on
the *large* bond set `E_G`, at the price of the event "`c` and `d` are connected by the bonds
of the trace that lie in `E_H`".

* `adcsMixedWeight_eq_tsum_split`: the mixed weight sliced along the restriction `k` of the
  second current to `E_G \ E_H`; each slice is a double-current weight of the library on `E_H`
  (through the reindexing `adcsSplitEquiv` and `bubbleSplitGlue`).
* `adcsMixedWeight_switch` (**L0**): slice by slice, the library's switching lemma
  `doubleCurrentWeight_switch` (same bond set; the pair of sources sits on the **second**
  current there, and `c ≠ d` is required).
-/

open Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

open Classical in
/-- The bonds of `E` that are edges of the graph `Γ`. -/
noncomputable def adcsEdgeFinset (E : Finset (Sym2 V)) (Γ : SimpleGraph V) : Finset (Sym2 V) :=
  E.filter fun e ↦ e ∈ Γ.edgeSet

/-- For non-diagonal bonds, the bonds of the graph traced by a current are its support. -/
theorem adcsEdgeFinset_currentGraph {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (n : E → ℕ) : adcsEdgeFinset E (currentGraph E n) = adcsSupp E n := by
  classical
  ext e
  rw [adcsEdgeFinset, Finset.mem_filter, adcs_currentGraph_eq_fromEdgeSet,
    SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  constructor
  · exact fun h ↦ h.2.1
  · intro h
    have heE := adcsSupp_subset E n h
    exact ⟨heE, h, fun hd ↦ hE e heE (Sym2.mem_diagSet.1 hd)⟩

/-- The support of a sum of two currents is the union of the supports. -/
theorem adcsSupp_add (E : Finset (Sym2 V)) (m n : E → ℕ) :
    adcsSupp E (m + n) = adcsSupp E m ∪ adcsSupp E n := by
  ext e
  simp only [Finset.mem_union, adcsSupp_mem_iff, Pi.add_apply]
  constructor
  · rintro ⟨h, hpos⟩
    by_cases hm : 0 < m ⟨e, h⟩
    · exact Or.inl ⟨h, hm⟩
    · exact Or.inr ⟨h, by omega⟩
  · rintro (⟨h, hpos⟩ | ⟨h, hpos⟩)
    · exact ⟨h, by omega⟩
    · exact ⟨h, by omega⟩

/-- The support of a glued current is the union of the supports of its two pieces. -/
theorem adcsSupp_bubbleSplitGlue (E E₁ E₂ : Finset (Sym2 V)) (h₁ : E₁ ⊆ E) (h₂ : E₂ ⊆ E)
    (p : (E₁ → ℕ) × (E₂ → ℕ)) :
    adcsSupp E (bubbleSplitGlue E E₁ E₂ p) = adcsSupp E₁ p.1 ∪ adcsSupp E₂ p.2 := by
  ext e
  simp only [adcsSupp, Finset.mem_filter, Finset.mem_union,
    bubbleVal_bubbleSplitGlue E E₁ E₂ h₁ h₂]
  constructor
  · rintro ⟨-, hpos⟩
    by_cases h1 : 0 < bubbleVal E₁ p.1 e
    · exact Or.inl ⟨mem_of_bubbleVal_pos E₁ p.1 h1, h1⟩
    · have h2 : 0 < bubbleVal E₂ p.2 e := by omega
      exact Or.inr ⟨mem_of_bubbleVal_pos E₂ p.2 h2, h2⟩
  · rintro (⟨he, hpos⟩ | ⟨he, hpos⟩)
    · exact ⟨h₁ he, by omega⟩
    · exact ⟨h₂ he, by omega⟩

/-- Reindexing of the pairs (current on `E_H`, current on `E_G`): the current on `E_G` is glued
from its restriction `m` to `E_H` and its restriction `k` to `E_G \ E_H`. -/
def adcsSplitEquiv (EH EG : Finset (Sym2 V)) (hHG : EH ⊆ EG) :
    ((↥(EG \ EH) → ℕ) × ((EH → ℕ) × (EH → ℕ))) ≃ (EH → ℕ) × (EG → ℕ) where
  toFun x := (x.2.2, bubbleSplitGlue EG EH (EG \ EH) (x.2.1, x.1))
  invFun p := (bubbleRestrict EG (EG \ EH) p.2, (bubbleRestrict EG EH p.2, p.1))
  left_inv x := by
    obtain ⟨k, m, n⟩ := x
    have hd : ∀ e ∈ EH, e ∉ EG \ EH := fun e he h ↦ (Finset.mem_sdiff.1 h).2 he
    simp only [bubbleRestrict_bubbleSplitGlue_left EG EH (EG \ EH) hHG Finset.sdiff_subset hd,
      bubbleRestrict_bubbleSplitGlue_right EG EH (EG \ EH) hHG Finset.sdiff_subset hd]
  right_inv p := by
    obtain ⟨n₁, n₂⟩ := p
    have hd : ∀ e ∈ EH, e ∉ EG \ EH := fun e he h ↦ (Finset.mem_sdiff.1 h).2 he
    have hn : ∀ e : EG, (e : Sym2 V) ∉ EH → (e : Sym2 V) ∉ EG \ EH → n₂ e = 0 :=
      fun e h1 h2 ↦ absurd (Finset.mem_sdiff.2 ⟨e.2, h1⟩) h2
    simp only [bubbleSplitGlue_bubbleRestrict EG EH (EG \ EH) hd n₂ hn]

omit [DecidableEq V] in
/-- Two events that agree on the graphs traced by currents have the same double-current
weight. -/
theorem adcs_doubleCurrentWeight_congr (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A B : Set V)
    {P P' : SimpleGraph V → Prop}
    (h : ∀ n : E → ℕ, P (currentGraph E n) ↔ P' (currentGraph E n)) :
    doubleCurrentWeight E J A B P = doubleCurrentWeight E J A B P' := by
  unfold doubleCurrentWeight
  refine tsum_congr fun p ↦ ?_
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, h (q.1 + q.2)]

/-- **Slicing along the ghost part.** The mixed weight is the sum over the restriction `k` of
the second current to `E_G \ E_H` of `w(k)` times a double-current weight on `E_H`: the first
current is the restriction `m` of the second current to `E_H`, with sources `B Δ ∂k`, the
second one is the current on `E_H`, with sources `A`. -/
theorem adcsMixedWeight_eq_tsum_split (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hHG : EH ⊆ EG) (hE : ∀ e ∈ EG, ¬ e.IsDiag) (hJ : ∀ e ∈ EG, 0 ≤ J e) (A B : Set V)
    (Q : Finset (Sym2 V) → Prop) :
    adcsMixedWeight EH EG J A B Q =
      ∑' k : (↥(EG \ EH) → ℕ), currentWeight (EG \ EH) J k *
        doubleCurrentWeight EH J (symmDiff B (currentSources (EG \ EH) k)) A
          (fun Γ ↦ Q (adcsEdgeFinset EH Γ ∪ adcsSupp (EG \ EH) k)) := by
  classical
  have hEH : ∀ e ∈ EH, ¬ e.IsDiag := fun e he ↦ hE e (hHG he)
  have hd : ∀ e ∈ EH, e ∉ EG \ EH := fun e he h ↦ (Finset.mem_sdiff.1 h).2 he
  have hEK : EG \ EH ⊆ EG := Finset.sdiff_subset
  set F : (EH → ℕ) × (EG → ℕ) → ℝ := Set.indicator
    {p : (EH → ℕ) × (EG → ℕ) | currentSources EH p.1 = A ∧ currentSources EG p.2 = B ∧
      Q (adcsTrace EH EG p)}
    (fun p ↦ currentWeight EH J p.1 * currentWeight EG J p.2) with hF
  have hFsum : Summable F := adcs_summable_mixed EH EG J hHG hJ _
  have hpt : ∀ (k : ↥(EG \ EH) → ℕ) (y : (EH → ℕ) × (EH → ℕ)),
      F (adcsSplitEquiv EH EG hHG (k, y)) = currentWeight (EG \ EH) J k *
        Set.indicator {p : (EH → ℕ) × (EH → ℕ) |
          currentSources EH p.1 = symmDiff B (currentSources (EG \ EH) k) ∧
          currentSources EH p.2 = A ∧
          Q (adcsEdgeFinset EH (currentGraph EH (p.1 + p.2)) ∪ adcsSupp (EG \ EH) k)}
          (fun p ↦ currentWeight EH J p.1 * currentWeight EH J p.2) y := by
    rintro k ⟨m, n⟩
    have htrace : adcsTrace EH EG (n, bubbleSplitGlue EG EH (EG \ EH) (m, k)) =
        adcsEdgeFinset EH (currentGraph EH (m + n)) ∪ adcsSupp (EG \ EH) k := by
      rw [adcsEdgeFinset_currentGraph hEH, adcsSupp_add, adcsTrace,
        adcsSupp_bubbleSplitGlue EG EH (EG \ EH) hHG hEK, ← Finset.union_assoc,
        Finset.union_comm (adcsSupp EH n)]
    have hiff : symmDiff (currentSources EH m) (currentSources (EG \ EH) k) = B ↔
        currentSources EH m = symmDiff B (currentSources (EG \ EH) k) := by
      constructor
      · intro h
        rw [← h, symmDiff_symmDiff_cancel_right]
      · intro h
        rw [h, symmDiff_symmDiff_cancel_right]
    have hmem : (adcsSplitEquiv EH EG hHG (k, (m, n)) ∈ {p : (EH → ℕ) × (EG → ℕ) |
        currentSources EH p.1 = A ∧ currentSources EG p.2 = B ∧ Q (adcsTrace EH EG p)}) ↔
        ((m, n) ∈ {p : (EH → ℕ) × (EH → ℕ) |
          currentSources EH p.1 = symmDiff B (currentSources (EG \ EH) k) ∧
          currentSources EH p.2 = A ∧
          Q (adcsEdgeFinset EH (currentGraph EH (p.1 + p.2)) ∪ adcsSupp (EG \ EH) k)}) := by
      change (currentSources EH n = A ∧
        currentSources EG (bubbleSplitGlue EG EH (EG \ EH) (m, k)) = B ∧
        Q (adcsTrace EH EG (n, bubbleSplitGlue EG EH (EG \ EH) (m, k)))) ↔ _
      rw [bubble_currentSources_bubbleSplitGlue EG EH (EG \ EH) hHG hEK, htrace, hiff]
      exact ⟨fun h ↦ ⟨h.2.1, h.1, h.2.2⟩, fun h ↦ ⟨h.2.1, h.1, h.2.2⟩⟩
    have hw : currentWeight EH J n *
        currentWeight EG J (bubbleSplitGlue EG EH (EG \ EH) (m, k)) =
        currentWeight (EG \ EH) J k * (currentWeight EH J m * currentWeight EH J n) := by
      rw [bubble_currentWeight_bubbleSplitGlue EG EH (EG \ EH) hHG hEK hd J (m, k)]
      ring
    by_cases hc : (m, n) ∈ {p : (EH → ℕ) × (EH → ℕ) |
        currentSources EH p.1 = symmDiff B (currentSources (EG \ EH) k) ∧
        currentSources EH p.2 = A ∧
        Q (adcsEdgeFinset EH (currentGraph EH (p.1 + p.2)) ∪ adcsSupp (EG \ EH) k)}
    · rw [hF, Set.indicator_of_mem (hmem.2 hc), Set.indicator_of_mem hc]
      exact hw
    · rw [hF, Set.indicator_of_notMem (fun h ↦ hc (hmem.1 h)), Set.indicator_of_notMem hc,
        mul_zero]
  have hsum' : Summable (F ∘ adcsSplitEquiv EH EG hHG) :=
    (adcsSplitEquiv EH EG hHG).summable_iff.2 hFsum
  have hprod := hsum'.tsum_prod
  simp only [Function.comp_apply] at hprod
  rw [adcsMixedWeight, ← (adcsSplitEquiv EH EG hHG).tsum_eq F, hprod]
  refine tsum_congr fun k ↦ ?_
  simp only [hpt]
  rw [tsum_mul_left]
  rfl

/-- **Nested switching lemma** (L0). For `E_H ⊆ E_G`, `c ≠ d`, any source set `B` and any
event `Q` of the trace,
`W^{{c,d}, B}[Q] = W^{∅, B Δ {c,d}}[Q ∧ c ↔ d in ω ∩ E_H]`.

Proof (referee §2, L0): write `n₂ = (m, k)` with `m = n₂|E_H` and `k = n₂|(E_G \ E_H)`; then
`w(n₂) = w(m) w(k)`, `∂n₂ = ∂m Δ ∂k` and the trace is `supp (m + n₁) ∪ supp k`
(`adcsMixedWeight_eq_tsum_split`). For fixed `k` the slice of the left side is
`doubleCurrentWeight E_H J (B Δ ∂k) {c, d} P_k`, with first current `m`, second current `n₁`
and `P_k Γ = Q (bonds of Γ ∪ supp k)`. The library's switching lemma turns it into
`doubleCurrentWeight E_H J (B Δ ∂k Δ {c, d}) ∅ (P_k ∧ c ↔ d)`, and the graph of `m' + n₁'` is
the graph of the bonds of the trace in `E_H`. -/
theorem adcsMixedWeight_switch (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hE : ∀ e ∈ EG, ¬ e.IsDiag) (hJ : ∀ e ∈ EG, 0 ≤ J e) (B : Set V) (c d : V) (hcd : c ≠ d)
    (Q : Finset (Sym2 V) → Prop) :
    adcsMixedWeight EH EG J {c, d} B Q =
      adcsMixedWeight EH EG J ∅ (symmDiff B {c, d})
        (fun ξ ↦ Q ξ ∧ adcsConn (ξ ∩ EH) c d) := by
  have hEH : ∀ e ∈ EH, ¬ e.IsDiag := fun e he ↦ hE e (hHG he)
  have hJH : ∀ e ∈ EH, 0 ≤ J e := fun e he ↦ hJ e (hHG he)
  rw [adcsMixedWeight_eq_tsum_split EH EG J hHG hE hJ,
    adcsMixedWeight_eq_tsum_split EH EG J hHG hE hJ]
  refine tsum_congr fun k ↦ ?_
  congr 1
  rw [doubleCurrentWeight_switch EH J hEH hJH _ c d hcd, symmDiff_right_comm]
  refine adcs_doubleCurrentWeight_congr EH J _ _ fun n ↦ ?_
  have hcap : (adcsSupp EH n ∪ adcsSupp (EG \ EH) k) ∩ EH = adcsSupp EH n := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hH⟩
      · exact h
      · exact absurd hH (Finset.mem_sdiff.1 (adcsSupp_subset _ k h)).2
    · exact fun h ↦ ⟨Or.inl h, adcsSupp_subset EH n h⟩
  rw [adcsEdgeFinset_currentGraph hEH, hcap, adcsConn, ← adcs_currentGraph_eq_fromEdgeSet]

end Ising3D
