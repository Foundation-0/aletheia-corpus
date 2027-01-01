import Ising.Shared.Criticality.BoundaryConditions.Definitions

/-!
# FV-ADCS, current layer: insertion tolerance

Notes L4 / N6, ADCS Lemma 2.6, referee repair R5 (proved here). Opening the bonds of a finite
set `D ⊆ E_G` costs at most the factor `∏_{e ∈ D} min(1, J_e² / 2) / 2`, uniformly in the event
and in the graph.

* `adcsMixedWeight_union_slice`: one slice, by the injection `n₂ ↦ n₂ + 2 · 1_S`
  (`adcsBump`);
* `adcsMixedWeight_union_ge`: the weight form, for arbitrary sources;
* `adcsProb_union_ge`: the form for the trace law.
-/

open Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- The even current `2 · 1_S` on the bond set `E`. -/
def adcsBump (E S : Finset (Sym2 V)) : E → ℕ := fun e ↦ if (e : Sym2 V) ∈ S then 2 else 0

/-- Adding the even current `2 · 1_S` does not change the sources. -/
theorem adcs_currentSources_add_bump (E S : Finset (Sym2 V)) (n : E → ℕ) :
    currentSources E (n + adcsBump E S) = currentSources E n := by
  have h0 : currentSources E (adcsBump E S) = ∅ := by
    ext v
    simp only [currentSources, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
      Nat.not_odd_iff_even]
    refine Finset.even_sum _ fun e _ ↦ ?_
    by_cases hv : e ∈ {e : E | v ∈ (e : Sym2 V)}
    · rw [Set.indicator_of_mem hv]
      unfold adcsBump
      split_ifs
      · exact even_two
      · exact Even.zero
    · rw [Set.indicator_of_notMem hv]
      exact Even.zero
  rw [currentSources_add, h0, ← Set.bot_eq_empty, symmDiff_bot]

/-- Adding the current `2 · 1_S`, `S ⊆ E`, opens exactly the bonds of `S`. -/
theorem adcsSupp_add_bump {E S : Finset (Sym2 V)} (hS : S ⊆ E) (n : E → ℕ) :
    adcsSupp E (n + adcsBump E S) = adcsSupp E n ∪ S := by
  ext e
  rw [Finset.mem_union, adcsSupp_mem_iff, adcsSupp_mem_iff]
  constructor
  · rintro ⟨h, hpos⟩
    by_cases he : e ∈ S
    · exact Or.inr he
    · refine Or.inl ⟨h, ?_⟩
      simpa [adcsBump, he] using hpos
  · rintro (⟨h, hpos⟩ | he)
    · exact ⟨h, Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)⟩
    · refine ⟨hS he, ?_⟩
      simp [adcsBump, he]

/-- The weight of `n + 2 · 1_S` when `n` vanishes on `S ⊆ E`: each bond of `S` contributes the
factor `J_e² / 2`. -/
theorem adcs_currentWeight_add_bump {E S : Finset (Sym2 V)} (hS : S ⊆ E) (J : Sym2 V → ℝ)
    (n : E → ℕ) (hn : ∀ e : E, (e : Sym2 V) ∈ S → n e = 0) :
    currentWeight E J (n + adcsBump E S) = currentWeight E J n * ∏ e ∈ S, J e ^ 2 / 2 := by
  have h1 : ∏ e ∈ S, J e ^ 2 / 2 = ∏ e : E, if (e : Sym2 V) ∈ S then J e ^ 2 / 2 else 1 := by
    rw [Finset.prod_coe_sort E (fun e ↦ if e ∈ S then J e ^ 2 / 2 else 1),
      Finset.prod_ite_mem, Finset.inter_eq_right.2 hS]
  unfold currentWeight
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  by_cases he : (e : Sym2 V) ∈ S
  · simp [adcsBump, he, hn e he]
  · simp [adcsBump, he]

/-- For `S ⊆ D` and nonnegative `x`, `∏_{e ∈ D} min(1, x_e) ≤ ∏_{e ∈ S} x_e`. -/
theorem adcs_prod_min_le {ι : Type*} [DecidableEq ι] {S D : Finset ι} (hS : S ⊆ D) (x : ι → ℝ)
    (hx : ∀ e ∈ D, 0 ≤ x e) : ∏ e ∈ D, min 1 (x e) ≤ ∏ e ∈ S, x e := by
  rw [← Finset.prod_sdiff hS]
  have h1 : ∏ e ∈ D \ S, min 1 (x e) ≤ 1 :=
    Finset.prod_le_one₀ (fun e he ↦ le_min zero_le_one (hx e (Finset.mem_sdiff.1 he).1))
      fun e _ ↦ min_le_left _ _
  have h2 : ∏ e ∈ S, min 1 (x e) ≤ ∏ e ∈ S, x e :=
    Finset.prod_le_prod₀ (fun e he ↦ le_min zero_le_one (hx e (hS he)))
      fun e _ ↦ min_le_right _ _
  have h3 : 0 ≤ ∏ e ∈ S, min 1 (x e) :=
    Finset.prod_nonneg fun e he ↦ le_min zero_le_one (hx e (hS he))
  calc (∏ e ∈ D \ S, min 1 (x e)) * ∏ e ∈ S, min 1 (x e)
      ≤ 1 * ∏ e ∈ S, min 1 (x e) := mul_le_mul_of_nonneg_right h1 h3
    _ = ∏ e ∈ S, min 1 (x e) := one_mul _
    _ ≤ ∏ e ∈ S, x e := h2

/-- One slice of insertion tolerance: on the pairs whose trace misses exactly the bonds `S` of
`D`, adding `2 · 1_S` to the second current gives
`(∏_{e ∈ S} J_e²/2) · W^{A,B}[Q, D \ ω = S] ≤ W^{A,B}[{ξ ∪ D | ξ ⊆ E_G, Q ξ}]`. -/
theorem adcsMixedWeight_union_slice (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (A B : Set V) (D : Finset (Sym2 V)) (hD : D ⊆ EG)
    (Q : Finset (Sym2 V) → Prop) (S : Finset (Sym2 V)) (hS : S ⊆ D) :
    (∏ e ∈ S, J e ^ 2 / 2) * adcsMixedWeight EH EG J A B (fun ξ ↦ Q ξ ∧ D \ ξ = S) ≤
      adcsMixedWeight EH EG J A B (fun η ↦ ∃ ξ, Q ξ ∧ ξ ⊆ EG ∧ η = ξ ∪ D) := by
  classical
  have hSG : S ⊆ EG := hS.trans hD
  set sL : Set ((EH → ℕ) × (EG → ℕ)) := {p | currentSources EH p.1 = A ∧
    currentSources EG p.2 = B ∧ Q (adcsTrace EH EG p) ∧ D \ adcsTrace EH EG p = S} with hsL
  set sR : Set ((EH → ℕ) × (EG → ℕ)) := {p | currentSources EH p.1 = A ∧
    currentSources EG p.2 = B ∧ ∃ ξ, Q ξ ∧ ξ ⊆ EG ∧ adcsTrace EH EG p = ξ ∪ D} with hsR
  set w : (EH → ℕ) × (EG → ℕ) → ℝ :=
    fun p ↦ currentWeight EH J p.1 * currentWeight EG J p.2 with hw
  have hfsum : Summable (sR.indicator w) := adcs_summable_mixed EH EG J hHG hJ sR
  have hf0 : ∀ p, 0 ≤ sR.indicator w p := fun p ↦
    Set.indicator_nonneg (fun p _ ↦ adcs_mixed_term_nonneg EH EG J hHG hJ p) p
  set φ : (EH → ℕ) × (EG → ℕ) → (EH → ℕ) × (EG → ℕ) := fun p ↦ (p.1, p.2 + adcsBump EG S)
    with hφ
  have hφinj : Function.Injective φ := by
    intro p q h
    have h1 : (φ p).1 = (φ q).1 := congrArg Prod.fst h
    have h2 : (φ p).2 = (φ q).2 := congrArg Prod.snd h
    exact Prod.ext h1 (add_right_cancel h2)
  have hpt : ∀ p : (EH → ℕ) × (EG → ℕ),
      (∏ e ∈ S, J e ^ 2 / 2) * sL.indicator w p ≤ sR.indicator w (φ p) := by
    intro p
    by_cases hp : p ∈ sL
    · obtain ⟨h1, h2, h3, h4⟩ := hp
      have htr : adcsTrace EH EG (φ p) = adcsTrace EH EG p ∪ D := by
        change adcsSupp EH p.1 ∪ adcsSupp EG (p.2 + adcsBump EG S) = adcsTrace EH EG p ∪ D
        rw [adcsSupp_add_bump hSG, ← Finset.union_assoc, ← h4]
        exact Finset.union_sdiff_self_eq_union
      have hzero : ∀ e : EG, (e : Sym2 V) ∈ S → p.2 e = 0 := by
        intro e he
        by_contra hne
        have hmem : (e : Sym2 V) ∈ adcsTrace EH EG p :=
          Finset.mem_union_right _ (adcsSupp_mem_iff.2 ⟨e.2, Nat.pos_of_ne_zero hne⟩)
        rw [← h4] at he
        exact (Finset.mem_sdiff.1 he).2 hmem
      have hsrc : currentSources EG (φ p).2 = B := by
        change currentSources EG (p.2 + adcsBump EG S) = B
        rw [adcs_currentSources_add_bump, h2]
      have hmemφ : φ p ∈ sR :=
        ⟨h1, hsrc, adcsTrace EH EG p, h3, adcsTrace_subset hHG p, htr⟩
      have hwφ : w (φ p) = w p * ∏ e ∈ S, J e ^ 2 / 2 := by
        change currentWeight EH J p.1 * currentWeight EG J (p.2 + adcsBump EG S) = _
        rw [adcs_currentWeight_add_bump hSG J p.2 hzero, hw]
        ring
      rw [Set.indicator_of_mem (show p ∈ sL from ⟨h1, h2, h3, h4⟩),
        Set.indicator_of_mem hmemφ, hwφ]
      exact le_of_eq (mul_comm _ _)
    · rw [Set.indicator_of_notMem hp, mul_zero]
      exact hf0 _
  have hstep : ∑' p, sR.indicator w (φ p) ≤ ∑' p, sR.indicator w p :=
    tsum_comp_le_tsum_of_inj hfsum hf0 hφinj
  have hsum1 : Summable (fun p ↦ (∏ e ∈ S, J e ^ 2 / 2) * sL.indicator w p) :=
    (adcs_summable_mixed EH EG J hHG hJ sL).mul_left _
  have hL : adcsMixedWeight EH EG J A B (fun ξ ↦ Q ξ ∧ D \ ξ = S) = ∑' p, sL.indicator w p :=
    rfl
  have hR : adcsMixedWeight EH EG J A B (fun η ↦ ∃ ξ, Q ξ ∧ ξ ⊆ EG ∧ η = ξ ∪ D) =
      ∑' p, sR.indicator w p := rfl
  rw [hL, hR, ← tsum_mul_left]
  exact (hsum1.tsum_le_tsum hpt (hfsum.comp_injective hφinj)).trans hstep

/-- **Insertion tolerance** (L4), weight form. For `D ⊆ E_G`, any sources `A`, `B` and any
event `Q` of the trace,
`(∏_{e ∈ D} min(1, J_e²/2) / 2) · W^{A,B}[Q] ≤ W^{A,B}[{ξ ∪ D | ξ ⊆ E_G, Q ξ}]`.

Proof (referee §2, L4): split the pairs with `Q (trace)` according to `S = D \ trace`. On the
pairs with a given `S` the map `n₂ ↦ n₂ + 2 · 1_S` is injective, keeps the sources, multiplies
the weight by `∏_{e ∈ S} J_e² / 2` (as `n₂ = 0` on `S`), and the new trace is
`trace ∪ S = trace ∪ D`. Hence `(∏_{e ∈ S} J_e²/2) · W[Q, D \ trace = S] ≤ W[image]`
(`adcsMixedWeight_union_slice`); bound `∏_{e ∈ S} J_e²/2 ≥ ∏_{e ∈ D} min(1, J_e²/2)` and sum
over the `2^{|D|}` subsets `S` of `D`. -/
theorem adcsMixedWeight_union_ge (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (A B : Set V) (D : Finset (Sym2 V)) (hD : D ⊆ EG)
    (Q : Finset (Sym2 V) → Prop) :
    (∏ e ∈ D, min 1 (J e ^ 2 / 2) / 2) * adcsMixedWeight EH EG J A B Q ≤
      adcsMixedWeight EH EG J A B (fun η ↦ ∃ ξ, Q ξ ∧ ξ ⊆ EG ∧ η = ξ ∪ D) := by
  classical
  set R := adcsMixedWeight EH EG J A B (fun η ↦ ∃ ξ, Q ξ ∧ ξ ⊆ EG ∧ η = ξ ∪ D) with hR
  -- split the event according to `S = D \ trace`
  have hsplit : adcsMixedWeight EH EG J A B Q =
      ∑ S ∈ D.powerset, adcsMixedWeight EH EG J A B (fun ξ ↦ Q ξ ∧ D \ ξ = S) := by
    unfold adcsMixedWeight
    rw [← Summable.tsum_finsetSum fun S _ ↦ adcs_summable_mixed EH EG J hHG hJ _]
    refine tsum_congr fun p ↦ ?_
    rw [Finset.sum_eq_single (D \ adcsTrace EH EG p)]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, and_true]
    · intro S _ hne
      rw [Set.indicator_of_notMem]
      exact fun h ↦ hne h.2.2.2.symm
    · intro h
      exact absurd (Finset.mem_powerset.2 Finset.sdiff_subset) h
  have hmin : ∀ S ∈ D.powerset, (∏ e ∈ D, min 1 (J e ^ 2 / 2)) *
      adcsMixedWeight EH EG J A B (fun ξ ↦ Q ξ ∧ D \ ξ = S) ≤ R := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    have h0 := adcsMixedWeight_nonneg EH EG J hHG hJ A B (fun ξ ↦ Q ξ ∧ D \ ξ = S)
    exact (mul_le_mul_of_nonneg_right
      (adcs_prod_min_le hS (fun e ↦ J e ^ 2 / 2) fun e _ ↦ by positivity) h0).trans
      (adcsMixedWeight_union_slice EH EG J hHG hJ A B D hD Q S hS)
  have hconst : ∏ e ∈ D, min 1 (J e ^ 2 / 2) / 2 =
      (∏ e ∈ D, min 1 (J e ^ 2 / 2)) / 2 ^ D.card := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
  have hsum : (∏ e ∈ D, min 1 (J e ^ 2 / 2)) * adcsMixedWeight EH EG J A B Q ≤
      2 ^ D.card * R := by
    rw [hsplit, Finset.mul_sum]
    calc ∑ S ∈ D.powerset, (∏ e ∈ D, min 1 (J e ^ 2 / 2)) *
          adcsMixedWeight EH EG J A B (fun ξ ↦ Q ξ ∧ D \ ξ = S)
        ≤ ∑ _S ∈ D.powerset, R := Finset.sum_le_sum hmin
      _ = 2 ^ D.card * R := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
          push_cast
          ring
  rw [hconst, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Insertion tolerance** for the trace law:
`(∏_{e ∈ D} min(1, J_e²/2) / 2) · μ(Q) ≤ μ({ξ ∪ D | ξ ⊆ E_G, Q ξ})`. -/
theorem adcsProb_union_ge (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (D : Finset (Sym2 V)) (hD : D ⊆ EG)
    (Q : Finset (Sym2 V) → Prop) :
    (∏ e ∈ D, min 1 (J e ^ 2 / 2) / 2) * adcsProb EH EG J Q ≤
      adcsProb EH EG J (fun η ↦ ∃ ξ, Q ξ ∧ ξ ⊆ EG ∧ η = ξ ∪ D) := by
  unfold adcsProb
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (adcsMixedWeight_union_ge EH EG J hHG hJ ∅ ∅ D hD Q)
    (adcs_norm_pos EH EG J hHG hJ).le

end Ising3D
