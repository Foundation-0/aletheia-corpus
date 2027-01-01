import Ising.Shared.Criticality.BoundaryConditions.Graph
import Ising.Shared.Criticality.BubbleDivergence.Split

/-!
# FV-ADCS, current layer: the mixed double-current weight and the trace law

Let `E_H ⊆ E_G` be two finite bond sets on a vertex type `V` (in the application `E_H` is the
set of lattice bonds of a box and `E_G` adds the ghost bonds) and `J` a coupling. A pair of
currents `p = (n₁, n₂)`, `n₁ : E_H → ℕ`, `n₂ : E_G → ℕ`, has the **trace**
`adcsTrace E_H E_G p = supp n₁ ∪ supp n₂ ⊆ E_G`, a finite set of bonds.

* `adcsMixedWeight E_H E_G J A B Q = Σ_{∂n₁ = A, ∂n₂ = B} w(n₁) w(n₂) 1[Q (trace)]` for an
  event `Q : Finset (Sym2 V) → Prop` of the trace (`W^{A,B}[Q]` in the notes);
* `adcsProb E_H E_G J Q = W^{∅,∅}[Q] / (Z_H(∅) Z_G(∅))`, the trace law `μ` of the notes: a
  probability measure on the finite set `E_G.powerset`.

Everything in this file is proved: nonnegativity, monotonicity, `W^{A,B}[True] = Z_H(A) Z_G(B)`,
the decomposition over the values of the trace (`adcsMixedWeight_eq_sum`, `adcsProb_eq_sum`),
`μ(True) = 1` and the exchange of a finite sum with the expectation (`adcs_sum_prob_eq`).
-/

open Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- The support of a current, as a finite set of bonds. -/
def adcsSupp (E : Finset (Sym2 V)) (n : E → ℕ) : Finset (Sym2 V) :=
  E.filter fun e ↦ 0 < bubbleVal E n e

/-- The trace `supp n₁ ∪ supp n₂` of a pair of currents on `E_H` and on `E_G`. -/
def adcsTrace (EH EG : Finset (Sym2 V)) (p : (EH → ℕ) × (EG → ℕ)) : Finset (Sym2 V) :=
  adcsSupp EH p.1 ∪ adcsSupp EG p.2

/-- The mixed double-current weight `W^{A,B}[Q] = Σ_{∂n₁ = A, ∂n₂ = B} w(n₁) w(n₂) 1[Q ω]`
of an event `Q` of the trace `ω = supp n₁ ∪ supp n₂`, with `n₁` a current on `E_H` and `n₂` a
current on `E_G`. -/
noncomputable def adcsMixedWeight (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A B : Set V)
    (Q : Finset (Sym2 V) → Prop) : ℝ :=
  ∑' p : (EH → ℕ) × (EG → ℕ),
    Set.indicator {p : (EH → ℕ) × (EG → ℕ) | currentSources EH p.1 = A ∧
        currentSources EG p.2 = B ∧ Q (adcsTrace EH EG p)}
      (fun p ↦ currentWeight EH J p.1 * currentWeight EG J p.2) p

/-- The trace law `μ(Q) = W^{∅,∅}[Q] / (Z_H(∅) Z_G(∅))` of the pair (sourceless current on
`E_H`, sourceless current on `E_G`). -/
noncomputable def adcsProb (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (Q : Finset (Sym2 V) → Prop) : ℝ :=
  adcsMixedWeight EH EG J ∅ ∅ Q / (currentSum EH J ∅ * currentSum EG J ∅)

/-! ### Supports and traces -/

/-- Membership in the support of a current. -/
theorem adcsSupp_mem_iff {E : Finset (Sym2 V)} {n : E → ℕ} {e : Sym2 V} :
    e ∈ adcsSupp E n ↔ ∃ h : e ∈ E, 0 < n ⟨e, h⟩ := by
  rw [adcsSupp, Finset.mem_filter]
  constructor
  · rintro ⟨he, hpos⟩
    rw [bubbleVal_of_mem E n he] at hpos
    exact ⟨he, hpos⟩
  · rintro ⟨he, hpos⟩
    rw [← bubbleVal_of_mem E n he] at hpos
    exact ⟨he, hpos⟩

/-- The support of a current lies in its bond set. -/
theorem adcsSupp_subset (E : Finset (Sym2 V)) (n : E → ℕ) : adcsSupp E n ⊆ E :=
  Finset.filter_subset _ _

/-- The graph traced by a current is the graph of its support. -/
theorem adcs_currentGraph_eq_fromEdgeSet (E : Finset (Sym2 V)) (n : E → ℕ) :
    currentGraph E n = SimpleGraph.fromEdgeSet (adcsSupp E n : Set (Sym2 V)) := by
  unfold currentGraph
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, adcsSupp_mem_iff]

/-- The trace of a pair of currents lies in the larger bond set. -/
theorem adcsTrace_subset {EH EG : Finset (Sym2 V)} (hHG : EH ⊆ EG) (p : (EH → ℕ) × (EG → ℕ)) :
    adcsTrace EH EG p ⊆ EG :=
  Finset.union_subset ((adcsSupp_subset EH p.1).trans hHG) (adcsSupp_subset EG p.2)

/-- The support of the second current lies in the trace. -/
theorem adcsSupp_subset_adcsTrace (EH EG : Finset (Sym2 V)) (p : (EH → ℕ) × (EG → ℕ)) :
    adcsSupp EG p.2 ⊆ adcsTrace EH EG p :=
  Finset.subset_union_right

/-! ### The mixed weight -/

/-- The mixed double-current weights are summable (with any constraint). -/
theorem adcs_summable_mixed (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (T : Set ((EH → ℕ) × (EG → ℕ))) :
    Summable (Set.indicator T
      (fun p : (EH → ℕ) × (EG → ℕ) ↦ currentWeight EH J p.1 * currentWeight EG J p.2)) := by
  have hJH : ∀ e ∈ EH, 0 ≤ J e := fun e he ↦ hJ e (hHG he)
  exact ((summable_currentWeight EH J hJH).mul_of_nonneg (summable_currentWeight EG J hJ)
    (fun n ↦ currentWeight_nonneg EH J hJH n) fun n ↦ currentWeight_nonneg EG J hJ n).indicator T

omit [DecidableEq V] in
/-- The product of two current weights is nonnegative. -/
theorem adcs_mixed_term_nonneg (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (p : (EH → ℕ) × (EG → ℕ)) :
    0 ≤ currentWeight EH J p.1 * currentWeight EG J p.2 :=
  mul_nonneg (currentWeight_nonneg EH J (fun e he ↦ hJ e (hHG he)) p.1)
    (currentWeight_nonneg EG J hJ p.2)

/-- Mixed weights are nonnegative. -/
theorem adcsMixedWeight_nonneg (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (A B : Set V) (Q : Finset (Sym2 V) → Prop) :
    0 ≤ adcsMixedWeight EH EG J A B Q :=
  tsum_nonneg fun p ↦ Set.indicator_nonneg (fun p _ ↦ adcs_mixed_term_nonneg EH EG J hHG hJ p) p

/-- Mixed weights are monotone in the event; the implication between the events is only needed
on the traces of the pairs of currents with the prescribed sources. -/
theorem adcsMixedWeight_mono_of (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (A B : Set V) {Q Q' : Finset (Sym2 V) → Prop}
    (h : ∀ p : (EH → ℕ) × (EG → ℕ), currentSources EH p.1 = A → currentSources EG p.2 = B →
      Q (adcsTrace EH EG p) → Q' (adcsTrace EH EG p)) :
    adcsMixedWeight EH EG J A B Q ≤ adcsMixedWeight EH EG J A B Q' := by
  classical
  refine (adcs_summable_mixed EH EG J hHG hJ _).tsum_le_tsum (fun p ↦ ?_)
    (adcs_summable_mixed EH EG J hHG hJ _)
  refine Set.indicator_le_indicator_of_subset (fun p hp ↦ ?_)
    (fun p ↦ adcs_mixed_term_nonneg EH EG J hHG hJ p) p
  exact ⟨hp.1, hp.2.1, h p hp.1 hp.2.1 hp.2.2⟩

/-- Mixed weights are monotone in the event; the implication between the events is only needed
on subsets of `E_G`. -/
theorem adcsMixedWeight_mono (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (A B : Set V) {Q Q' : Finset (Sym2 V) → Prop}
    (h : ∀ ξ, ξ ⊆ EG → Q ξ → Q' ξ) :
    adcsMixedWeight EH EG J A B Q ≤ adcsMixedWeight EH EG J A B Q' :=
  adcsMixedWeight_mono_of EH EG J hHG hJ A B fun p _ _ ↦ h _ (adcsTrace_subset hHG p)

/-- Two events that agree on the subsets of `E_G` have the same mixed weight. -/
theorem adcsMixedWeight_congr (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (A B : Set V) {Q Q' : Finset (Sym2 V) → Prop} (h : ∀ ξ, ξ ⊆ EG → (Q ξ ↔ Q' ξ)) :
    adcsMixedWeight EH EG J A B Q = adcsMixedWeight EH EG J A B Q' := by
  unfold adcsMixedWeight
  refine tsum_congr fun p ↦ ?_
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq, h _ (adcsTrace_subset hHG q)]

/-- Without an event the mixed weight factorises: `W^{A,B}[True] = Z_H(A) Z_G(B)`. -/
theorem adcsMixedWeight_true (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (A B : Set V) :
    adcsMixedWeight EH EG J A B (fun _ ↦ True) = currentSum EH J A * currentSum EG J B := by
  classical
  have hJH : ∀ e ∈ EH, 0 ≤ J e := fun e he ↦ hJ e (hHG he)
  have hA : Summable (Set.indicator {n : EH → ℕ | currentSources EH n = A}
      (currentWeight EH J)) := (summable_currentWeight EH J hJH).indicator _
  have hB : Summable (Set.indicator {n : EG → ℕ | currentSources EG n = B}
      (currentWeight EG J)) := (summable_currentWeight EG J hJ).indicator _
  have h0A : 0 ≤ Set.indicator {n : EH → ℕ | currentSources EH n = A} (currentWeight EH J) :=
    fun n ↦ Set.indicator_nonneg (fun n _ ↦ currentWeight_nonneg EH J hJH n) n
  have h0B : 0 ≤ Set.indicator {n : EG → ℕ | currentSources EG n = B} (currentWeight EG J) :=
    fun n ↦ Set.indicator_nonneg (fun n _ ↦ currentWeight_nonneg EG J hJ n) n
  rw [currentSum, currentSum, hA.tsum_mul_tsum hB (hA.mul_of_nonneg hB h0A h0B),
    adcsMixedWeight]
  refine tsum_congr fun p ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, and_true]
  split_ifs <;> simp_all

/-- **Decomposition over the values of the trace.** The trace takes its values in the finite
set `E_G.powerset`, so a mixed weight is a finite sum of mixed weights of singletons. -/
theorem adcsMixedWeight_eq_sum (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (A B : Set V) (Q : Finset (Sym2 V) → Prop) [DecidablePred Q] :
    adcsMixedWeight EH EG J A B Q =
      ∑ ξ ∈ EG.powerset with Q ξ, adcsMixedWeight EH EG J A B (fun η ↦ η = ξ) := by
  classical
  unfold adcsMixedWeight
  rw [← Summable.tsum_finsetSum fun ξ _ ↦ adcs_summable_mixed EH EG J hHG hJ _]
  refine tsum_congr fun p ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hmem : adcsTrace EH EG p ∈ EG.powerset :=
    Finset.mem_powerset.2 (adcsTrace_subset hHG p)
  by_cases hs : currentSources EH p.1 = A ∧ currentSources EG p.2 = B
  · by_cases hQ : Q (adcsTrace EH EG p)
    · rw [Finset.sum_eq_single (adcsTrace EH EG p)]
      · simp [hs.1, hs.2, hQ]
      · intro ξ _ hne
        simp [hs.1, hs.2, hne.symm]
      · intro hnot
        exact absurd (Finset.mem_filter.2 ⟨hmem, hQ⟩) hnot
    · rw [Finset.sum_eq_zero]
      · simp [hQ]
      · intro ξ hξ
        have hne : adcsTrace EH EG p ≠ ξ := fun h ↦ hQ (h ▸ (Finset.mem_filter.1 hξ).2)
        simp [hne]
  · rw [Finset.sum_eq_zero]
    · rw [ite_eq_right]
      tauto
    · intro ξ _
      rw [ite_eq_right]
      tauto

/-! ### The trace law -/

/-- The normalisation `Z_H(∅) Z_G(∅)` of the trace law is positive. -/
theorem adcs_norm_pos (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) : 0 < currentSum EH J ∅ * currentSum EG J ∅ :=
  mul_pos (currentSum_empty_pos EH J fun e he ↦ hJ e (hHG he)) (currentSum_empty_pos EG J hJ)

/-- The trace law is nonnegative. -/
theorem adcsProb_nonneg (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (Q : Finset (Sym2 V) → Prop) : 0 ≤ adcsProb EH EG J Q :=
  div_nonneg (adcsMixedWeight_nonneg EH EG J hHG hJ ∅ ∅ Q) (adcs_norm_pos EH EG J hHG hJ).le

/-- The trace law is monotone; the implication between the events is only needed on the
subsets of `E_G`. -/
theorem adcsProb_mono (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) {Q Q' : Finset (Sym2 V) → Prop} (h : ∀ ξ, ξ ⊆ EG → Q ξ → Q' ξ) :
    adcsProb EH EG J Q ≤ adcsProb EH EG J Q' :=
  div_le_div_of_nonneg_right (adcsMixedWeight_mono EH EG J hHG hJ ∅ ∅ h)
    (adcs_norm_pos EH EG J hHG hJ).le

/-- The trace law has total mass one. -/
theorem adcsProb_true (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) : adcsProb EH EG J (fun _ ↦ True) = 1 := by
  rw [adcsProb, adcsMixedWeight_true EH EG J hHG hJ]
  exact div_self (adcs_norm_pos EH EG J hHG hJ).ne'

/-- Probabilities are at most one. -/
theorem adcsProb_le_one (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (Q : Finset (Sym2 V) → Prop) : adcsProb EH EG J Q ≤ 1 := by
  rw [← adcsProb_true EH EG J hHG hJ]
  exact adcsProb_mono EH EG J hHG hJ fun _ _ _ ↦ trivial

/-- **The trace law as a finite sum of point masses** over `E_G.powerset`. -/
theorem adcsProb_eq_sum (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (Q : Finset (Sym2 V) → Prop) [DecidablePred Q] :
    adcsProb EH EG J Q = ∑ ξ ∈ EG.powerset with Q ξ, adcsProb EH EG J (fun η ↦ η = ξ) := by
  simp only [adcsProb]
  rw [adcsMixedWeight_eq_sum EH EG J hHG hJ ∅ ∅ Q, Finset.sum_div]

/-- The point masses of the trace law sum to one. -/
theorem adcs_sum_point_eq_one (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) :
    ∑ ξ ∈ EG.powerset, adcsProb EH EG J (fun η ↦ η = ξ) = 1 := by
  have h := adcsProb_eq_sum EH EG J hHG hJ (fun _ ↦ True)
  rw [adcsProb_true EH EG J hHG hJ, Finset.filter_true_of_mem fun _ _ ↦ trivial] at h
  exact h.symm

open Classical in
/-- **Exchange of a finite sum with the expectation**: the sum over `i ∈ s` of the
probabilities of the events `Q i` is the expectation of the number of `i ∈ s` with `Q i`. -/
theorem adcs_sum_prob_eq {ι : Type*} (EH EG : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hHG : EH ⊆ EG)
    (hJ : ∀ e ∈ EG, 0 ≤ J e) (s : Finset ι) (Q : ι → Finset (Sym2 V) → Prop) :
    ∑ i ∈ s, adcsProb EH EG J (Q i) =
      ∑ ξ ∈ EG.powerset, adcsProb EH EG J (fun η ↦ η = ξ) * (#{i ∈ s | Q i ξ} : ℝ) := by
  have h : ∀ i ∈ s, adcsProb EH EG J (Q i) =
      ∑ ξ ∈ EG.powerset, if Q i ξ then adcsProb EH EG J (fun η ↦ η = ξ) else 0 := by
    intro i _
    rw [adcsProb_eq_sum EH EG J hHG hJ (Q i), Finset.sum_filter]
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

end Ising3D
