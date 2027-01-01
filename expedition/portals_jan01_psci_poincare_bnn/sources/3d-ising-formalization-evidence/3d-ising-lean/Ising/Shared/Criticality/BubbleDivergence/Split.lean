import Ising.Shared.Criticality.BubbleDivergence.CurrentDefs

/-!
# Bubble divergence, stage S2 (L1): splitting currents over a partition of the bonds

A current on `E` is the same as a pair of currents on `E₁ ⊆ E` and on `E \ E₁`
(`bubble_restrict_bijective`); its weight is the product of the two weights
(`bubble_currentWeight_restrict`) and its sources are the symmetric difference of the two
source sets (`bubble_currentSources_restrict`). These three facts are proved here.

Locked statements of this stage (to be proved):

* `bubble_currentSum_split` (referee L1): the factorisation
  `Σ_{∂n = A ∪ B} w(n) 1[n = 0 off E₁ ∪ E₂] Q(n|E₁) P(n|E₂) = Z^A_{E₁}[Q] · Z^B_{E₂}[P]`
  when the bonds of `E₁` lie inside a vertex set `S ⊇ A` and those of `E₂` outside it.
* `bubble_even_card_sources_closed` (referee L1d): the handshake lemma on a vertex set closed
  under the bonds carrying current.
-/

open Filter Topology

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- The weight of a restricted current as a product over the bonds of the smaller set. -/
theorem bubble_currentWeight_restrict_eq (E E' : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (n : E → ℕ) :
    currentWeight E' J (bubbleRestrict E E' n) =
      ∏ e ∈ E', J e ^ bubbleVal E n e / ((bubbleVal E n e).factorial : ℝ) := by
  unfold currentWeight bubbleRestrict
  exact Finset.prod_coe_sort E' fun e ↦ J e ^ bubbleVal E n e / ((bubbleVal E n e).factorial : ℝ)

/-- The weight of a current as a product over its bonds, in terms of `bubbleVal`. -/
theorem bubble_currentWeight_eq (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (n : E → ℕ) :
    currentWeight E J n = ∏ e ∈ E, J e ^ bubbleVal E n e / ((bubbleVal E n e).factorial : ℝ) := by
  rw [← Finset.prod_coe_sort E fun e ↦ J e ^ bubbleVal E n e / ((bubbleVal E n e).factorial : ℝ)]
  unfold currentWeight
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [bubbleVal_coe]

/-- **Weights factorise** over a bond set and its complement. -/
theorem bubble_currentWeight_restrict (E E₁ : Finset (Sym2 V)) (h : E₁ ⊆ E) (J : Sym2 V → ℝ)
    (n : E → ℕ) :
    currentWeight E J n = currentWeight E₁ J (bubbleRestrict E E₁ n) *
      currentWeight (E \ E₁) J (bubbleRestrict E (E \ E₁) n) := by
  rw [bubble_currentWeight_eq, bubble_currentWeight_restrict_eq, bubble_currentWeight_restrict_eq,
    mul_comm, Finset.prod_sdiff h]

/-- The degree sum of a restricted current as a sum over the bonds of the smaller set. -/
theorem bubble_degree_restrict_eq (E E' : Finset (Sym2 V)) (n : E → ℕ) (v : V) :
    ∑ e : E', Set.indicator {e : E' | v ∈ (e : Sym2 V)} (bubbleRestrict E E' n) e =
      ∑ e ∈ E', if v ∈ e then bubbleVal E n e else 0 := by
  rw [← Finset.sum_coe_sort E' fun e ↦ if v ∈ e then bubbleVal E n e else 0]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, bubbleRestrict]

/-- The degree sum of a current as a sum over its bonds, in terms of `bubbleVal`. -/
theorem bubble_degree_eq (E : Finset (Sym2 V)) (n : E → ℕ) (v : V) :
    ∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e =
      ∑ e ∈ E, if v ∈ e then bubbleVal E n e else 0 := by
  rw [← Finset.sum_coe_sort E fun e ↦ if v ∈ e then bubbleVal E n e else 0]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, bubbleVal_coe]

/-- **Sources add up** (modulo 2) over a bond set and its complement. -/
theorem bubble_currentSources_restrict (E E₁ : Finset (Sym2 V)) (h : E₁ ⊆ E) (n : E → ℕ) :
    currentSources E n = symmDiff (currentSources E₁ (bubbleRestrict E E₁ n))
      (currentSources (E \ E₁) (bubbleRestrict E (E \ E₁) n)) := by
  ext v
  simp only [currentSources, Set.mem_ofPred_eq, Set.mem_symmDiff]
  rw [bubble_degree_eq, bubble_degree_restrict_eq, bubble_degree_restrict_eq,
    ← Finset.sum_sdiff h, Nat.odd_add]
  simp only [← Nat.not_odd_iff_even]
  tauto

/-- **Currents split**: a current on `E` is the same as a pair of currents on `E₁ ⊆ E` and on
`E \ E₁`. -/
theorem bubble_restrict_bijective (E E₁ : Finset (Sym2 V)) (h : E₁ ⊆ E) :
    Function.Bijective fun n : E → ℕ ↦
      (bubbleRestrict E E₁ n, bubbleRestrict E (E \ E₁) n) := by
  constructor
  · intro n m hnm
    rw [Prod.mk.injEq] at hnm
    funext e
    by_cases he : (e : Sym2 V) ∈ E₁
    · have := congrFun hnm.1 ⟨e, he⟩
      simpa only [bubbleRestrict, bubbleVal_coe] using this
    · have := congrFun hnm.2 ⟨e, Finset.mem_sdiff.2 ⟨e.2, he⟩⟩
      simpa only [bubbleRestrict, bubbleVal_coe] using this
  · rintro ⟨n₁, n₂⟩
    refine ⟨fun e ↦ if he : (e : Sym2 V) ∈ E₁ then n₁ ⟨e, he⟩
      else n₂ ⟨e, Finset.mem_sdiff.2 ⟨e.2, he⟩⟩, ?_⟩
    rw [Prod.mk.injEq]
    constructor
    · funext e
      simp only [bubbleRestrict, bubbleVal_of_mem E _ (h e.2), e.2, dite_true]
    · funext e
      have he := Finset.mem_sdiff.1 e.2
      simp only [bubbleRestrict, bubbleVal_of_mem E _ he.1, he.2, dite_false]

/-! ### Gluing two currents on disjoint bond sets -/

/-- The current on `E` glued from a current on `E₁` and a current on `E₂`: at each bond the sum
of the two values (at most one of them is non-zero when `E₁` and `E₂` are disjoint). -/
def bubbleSplitGlue (E E₁ E₂ : Finset (Sym2 V)) (p : (E₁ → ℕ) × (E₂ → ℕ)) : E → ℕ :=
  fun e ↦ bubbleVal E₁ p.1 e + bubbleVal E₂ p.2 e

omit [DecidableEq V] in
/-- A bond set inside a vertex set and a bond set outside it have no common bond. -/
theorem bubbleSplit_notMem_of_mem (S : Finset V) (E₁ E₂ : Finset (Sym2 V))
    (hE₁ : ∀ e ∈ E₁, ∀ v ∈ e, v ∈ S) (hE₂ : ∀ e ∈ E₂, ∀ v ∈ e, v ∉ S) :
    ∀ e ∈ E₁, e ∉ E₂ := by
  intro e he he'
  induction e using Sym2.ind with
  | h a b => exact hE₂ _ he' a (Sym2.mem_mk_left a b) (hE₁ _ he a (Sym2.mem_mk_left a b))

/-- The values of a glued current. -/
theorem bubbleVal_bubbleSplitGlue (E E₁ E₂ : Finset (Sym2 V)) (h₁ : E₁ ⊆ E) (h₂ : E₂ ⊆ E)
    (p : (E₁ → ℕ) × (E₂ → ℕ)) (e : Sym2 V) :
    bubbleVal E (bubbleSplitGlue E E₁ E₂ p) e = bubbleVal E₁ p.1 e + bubbleVal E₂ p.2 e := by
  by_cases he : e ∈ E
  · rw [bubbleVal_of_mem E _ he, bubbleSplitGlue]
  · rw [bubbleVal_of_notMem E _ he, bubbleVal_of_notMem E₁ _ fun h ↦ he (h₁ h),
      bubbleVal_of_notMem E₂ _ fun h ↦ he (h₂ h)]

/-- A glued current vanishes outside the two bond sets. -/
theorem bubbleSplitGlue_eq_zero (E E₁ E₂ : Finset (Sym2 V)) (p : (E₁ → ℕ) × (E₂ → ℕ)) (e : E)
    (he₁ : (e : Sym2 V) ∉ E₁) (he₂ : (e : Sym2 V) ∉ E₂) : bubbleSplitGlue E E₁ E₂ p e = 0 := by
  rw [bubbleSplitGlue, bubbleVal_of_notMem E₁ _ he₁, bubbleVal_of_notMem E₂ _ he₂]

/-- The restriction of a glued current to the first bond set is the first current. -/
theorem bubbleRestrict_bubbleSplitGlue_left (E E₁ E₂ : Finset (Sym2 V)) (h₁ : E₁ ⊆ E)
    (h₂ : E₂ ⊆ E) (hd : ∀ e ∈ E₁, e ∉ E₂) (p : (E₁ → ℕ) × (E₂ → ℕ)) :
    bubbleRestrict E E₁ (bubbleSplitGlue E E₁ E₂ p) = p.1 := by
  funext e
  rw [bubbleRestrict, bubbleVal_bubbleSplitGlue E E₁ E₂ h₁ h₂, bubbleVal_coe,
    bubbleVal_of_notMem E₂ _ (hd e e.2), add_zero]

/-- The restriction of a glued current to the second bond set is the second current. -/
theorem bubbleRestrict_bubbleSplitGlue_right (E E₁ E₂ : Finset (Sym2 V)) (h₁ : E₁ ⊆ E)
    (h₂ : E₂ ⊆ E) (hd : ∀ e ∈ E₁, e ∉ E₂) (p : (E₁ → ℕ) × (E₂ → ℕ)) :
    bubbleRestrict E E₂ (bubbleSplitGlue E E₁ E₂ p) = p.2 := by
  funext e
  rw [bubbleRestrict, bubbleVal_bubbleSplitGlue E E₁ E₂ h₁ h₂, bubbleVal_coe,
    bubbleVal_of_notMem E₁ _ fun h ↦ hd e h e.2, zero_add]

/-- Gluing is injective on pairs of currents on disjoint bond sets. -/
theorem bubbleSplitGlue_injective (E E₁ E₂ : Finset (Sym2 V)) (h₁ : E₁ ⊆ E) (h₂ : E₂ ⊆ E)
    (hd : ∀ e ∈ E₁, e ∉ E₂) : Function.Injective (bubbleSplitGlue E E₁ E₂) := by
  intro p q hpq
  refine Prod.ext ?_ ?_
  · rw [← bubbleRestrict_bubbleSplitGlue_left E E₁ E₂ h₁ h₂ hd p, hpq,
      bubbleRestrict_bubbleSplitGlue_left E E₁ E₂ h₁ h₂ hd q]
  · rw [← bubbleRestrict_bubbleSplitGlue_right E E₁ E₂ h₁ h₂ hd p, hpq,
      bubbleRestrict_bubbleSplitGlue_right E E₁ E₂ h₁ h₂ hd q]

/-- A current vanishing outside two disjoint bond sets is glued from its two restrictions. -/
theorem bubbleSplitGlue_bubbleRestrict (E E₁ E₂ : Finset (Sym2 V)) (hd : ∀ e ∈ E₁, e ∉ E₂)
    (n : E → ℕ) (hn : ∀ e : E, (e : Sym2 V) ∉ E₁ → (e : Sym2 V) ∉ E₂ → n e = 0) :
    bubbleSplitGlue E E₁ E₂ (bubbleRestrict E E₁ n, bubbleRestrict E E₂ n) = n := by
  funext e
  rw [bubbleSplitGlue]
  by_cases he₁ : (e : Sym2 V) ∈ E₁
  · rw [bubbleVal_of_mem E₁ _ he₁, bubbleVal_of_notMem E₂ _ (hd e he₁), add_zero]
    exact bubbleVal_coe E n e
  · by_cases he₂ : (e : Sym2 V) ∈ E₂
    · rw [bubbleVal_of_notMem E₁ _ he₁, bubbleVal_of_mem E₂ _ he₂, zero_add]
      exact bubbleVal_coe E n e
    · rw [bubbleVal_of_notMem E₁ _ he₁, bubbleVal_of_notMem E₂ _ he₂, hn e he₁ he₂]

/-- **Weights multiply** under gluing of currents on disjoint bond sets. -/
theorem bubble_currentWeight_bubbleSplitGlue (E E₁ E₂ : Finset (Sym2 V)) (h₁ : E₁ ⊆ E)
    (h₂ : E₂ ⊆ E) (hd : ∀ e ∈ E₁, e ∉ E₂) (J : Sym2 V → ℝ) (p : (E₁ → ℕ) × (E₂ → ℕ)) :
    currentWeight E J (bubbleSplitGlue E E₁ E₂ p) =
      currentWeight E₁ J p.1 * currentWeight E₂ J p.2 := by
  have hone : ∀ (E' : Finset (Sym2 V)) (m : E' → ℕ), ∀ e ∈ E, e ∉ E' →
      J e ^ bubbleVal E' m e / ((bubbleVal E' m e).factorial : ℝ) = 1 := by
    intro E' m e _ he
    rw [bubbleVal_of_notMem E' m he, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [bubble_currentWeight_eq E, bubble_currentWeight_eq E₁, bubble_currentWeight_eq E₂,
    Finset.prod_subset h₁ (hone E₁ p.1), Finset.prod_subset h₂ (hone E₂ p.2),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [bubbleVal_bubbleSplitGlue E E₁ E₂ h₁ h₂]
  by_cases he₁ : e ∈ E₁
  · rw [hone E₂ p.2 e he (hd e he₁), bubbleVal_of_notMem E₂ _ (hd e he₁), add_zero, mul_one]
  · rw [hone E₁ p.1 e he he₁, bubbleVal_of_notMem E₁ _ he₁, zero_add, one_mul]

/-- The degrees of a glued current are the sums of the degrees of the two currents. -/
theorem bubble_degree_bubbleSplitGlue (E E₁ E₂ : Finset (Sym2 V)) (h₁ : E₁ ⊆ E) (h₂ : E₂ ⊆ E)
    (p : (E₁ → ℕ) × (E₂ → ℕ)) (v : V) :
    ∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} (bubbleSplitGlue E E₁ E₂ p) e =
      ∑ e : E₁, Set.indicator {e : E₁ | v ∈ (e : Sym2 V)} p.1 e +
        ∑ e : E₂, Set.indicator {e : E₂ | v ∈ (e : Sym2 V)} p.2 e := by
  have hzero : ∀ (E' : Finset (Sym2 V)) (m : E' → ℕ), ∀ e ∈ E, e ∉ E' →
      (if v ∈ e then bubbleVal E' m e else 0) = 0 := by
    intro E' m e _ he
    rw [bubbleVal_of_notMem E' m he, ite_self]
  rw [bubble_degree_eq E, bubble_degree_eq E₁, bubble_degree_eq E₂,
    Finset.sum_subset h₁ (hzero E₁ p.1), Finset.sum_subset h₂ (hzero E₂ p.2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [bubbleVal_bubbleSplitGlue E E₁ E₂ h₁ h₂]
  split_ifs <;> rfl

/-- **Sources add up** (modulo 2) under gluing of currents. -/
theorem bubble_currentSources_bubbleSplitGlue (E E₁ E₂ : Finset (Sym2 V)) (h₁ : E₁ ⊆ E)
    (h₂ : E₂ ⊆ E) (p : (E₁ → ℕ) × (E₂ → ℕ)) :
    currentSources E (bubbleSplitGlue E E₁ E₂ p) =
      symmDiff (currentSources E₁ p.1) (currentSources E₂ p.2) := by
  ext v
  simp only [currentSources, Set.mem_ofPred_eq, Set.mem_symmDiff]
  rw [bubble_degree_bubbleSplitGlue E E₁ E₂ h₁ h₂, Nat.odd_add]
  simp only [← Nat.not_odd_iff_even]
  tauto

omit [DecidableEq V] in
/-- The sources of a current lie in every vertex set containing the ends of all its bonds. -/
theorem bubble_currentSources_subset (E : Finset (Sym2 V)) (T : Set V)
    (hE : ∀ e ∈ E, ∀ v ∈ e, v ∈ T) (n : E → ℕ) : currentSources E n ⊆ T := by
  intro v hv
  by_contra hvT
  have h0 : (∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦
      Set.indicator_of_notMem (s := {e : E | v ∈ (e : Sym2 V)})
        (fun he ↦ hvT (hE e e.2 v he)) _
  have hv' : Odd (∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e) := hv
  rw [h0] at hv'
  exact Nat.not_odd_zero hv'

omit [DecidableEq V] in
/-- For `X, A ⊆ T` and `Y, B` disjoint from `T`, the symmetric difference of `X` and `Y` is
`A ∪ B` exactly when `X = A` and `Y = B`. -/
theorem bubble_symmDiff_eq_union_iff (T X Y A B : Set V) (hX : X ⊆ T) (hY : Disjoint Y T)
    (hA : A ⊆ T) (hB : Disjoint B T) : symmDiff X Y = A ∪ B ↔ X = A ∧ Y = B := by
  rw [Set.disjoint_left] at hY hB
  constructor
  · intro h
    have h' : ∀ v, (v ∈ X ∧ v ∉ Y ∨ v ∈ Y ∧ v ∉ X) ↔ v ∈ A ∨ v ∈ B := fun v ↦ by
      rw [← Set.mem_symmDiff, h, Set.mem_union]
    constructor
    · ext v
      have := h' v
      have := @hX v
      have := @hY v
      have := @hA v
      have := @hB v
      tauto
    · ext v
      have := h' v
      have := @hX v
      have := @hY v
      have := @hA v
      have := @hB v
      tauto
  · rintro ⟨rfl, rfl⟩
    ext v
    rw [Set.mem_symmDiff, Set.mem_union]
    have := @hX v
    have := @hY v
    tauto

/-- **Factorisation of current sums** (referee L1). Let the bonds of `E₁ ⊆ E` lie inside the
vertex set `S` and those of `E₂ ⊆ E` outside it, let `A ⊆ S` and `B ∩ S = ∅`. For an event `Q`
of the restriction to `E₁` and an event `P` of the restriction to `E₂`,
`Σ_{∂n = A ∪ B} w(n) 1[n = 0 off E₁ ∪ E₂] Q(n|E₁) P(n|E₂) = Z^A_{E₁}[Q] · Z^B_{E₂}[P]`. -/
theorem bubble_currentSum_split (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (S : Finset V) (E₁ E₂ : Finset (Sym2 V)) (h₁ : E₁ ⊆ E)
    (h₂ : E₂ ⊆ E) (hE₁ : ∀ e ∈ E₁, ∀ v ∈ e, v ∈ S) (hE₂ : ∀ e ∈ E₂, ∀ v ∈ e, v ∉ S)
    (A B : Set V) (hA : A ⊆ (S : Set V)) (hB : Disjoint B (S : Set V))
    (Q : (E₁ → ℕ) → Prop) (P : (E₂ → ℕ) → Prop) :
    bubbleCurrentSum E J (A ∪ B) (fun n ↦
        (∀ e : E, (e : Sym2 V) ∉ E₁ → (e : Sym2 V) ∉ E₂ → n e = 0) ∧
          Q (bubbleRestrict E E₁ n) ∧ P (bubbleRestrict E E₂ n)) =
      bubbleCurrentSum E₁ J A Q * bubbleCurrentSum E₂ J B P := by
  have hd : ∀ e ∈ E₁, e ∉ E₂ := bubbleSplit_notMem_of_mem S E₁ E₂ hE₁ hE₂
  have hJ₁ : ∀ e ∈ E₁, 0 ≤ J e := fun e he ↦ hJ e (h₁ he)
  have hJ₂ : ∀ e ∈ E₂, 0 ≤ J e := fun e he ↦ hJ e (h₂ he)
  have hs₁ := summable_bubbleCurrentSum E₁ J hJ₁ A Q
  have hs₂ := summable_bubbleCurrentSum E₂ J hJ₂ B P
  have h0₁ : 0 ≤ Set.indicator {n : E₁ → ℕ | currentSources E₁ n = A ∧ Q n}
      (currentWeight E₁ J) :=
    fun n ↦ Set.indicator_nonneg (fun n _ ↦ currentWeight_nonneg E₁ J hJ₁ n) n
  have h0₂ : 0 ≤ Set.indicator {n : E₂ → ℕ | currentSources E₂ n = B ∧ P n}
      (currentWeight E₂ J) :=
    fun n ↦ Set.indicator_nonneg (fun n _ ↦ currentWeight_nonneg E₂ J hJ₂ n) n
  -- the event on the left only charges glued currents
  have hsupp : Function.support (Set.indicator {n : E → ℕ | currentSources E n = A ∪ B ∧
      ((∀ e : E, (e : Sym2 V) ∉ E₁ → (e : Sym2 V) ∉ E₂ → n e = 0) ∧
        Q (bubbleRestrict E E₁ n) ∧ P (bubbleRestrict E E₂ n))} (currentWeight E J)) ⊆
      Set.range (bubbleSplitGlue E E₁ E₂) := by
    intro n hn
    have hn' := Set.mem_of_indicator_ne_zero hn
    exact ⟨(bubbleRestrict E E₁ n, bubbleRestrict E E₂ n),
      bubbleSplitGlue_bubbleRestrict E E₁ E₂ hd n hn'.2.1⟩
  -- sources of the two parts live on the two sides of `S`
  have hsrc : ∀ p : (E₁ → ℕ) × (E₂ → ℕ),
      currentSources E (bubbleSplitGlue E E₁ E₂ p) = A ∪ B ↔
        currentSources E₁ p.1 = A ∧ currentSources E₂ p.2 = B := by
    intro p
    rw [bubble_currentSources_bubbleSplitGlue E E₁ E₂ h₁ h₂]
    refine bubble_symmDiff_eq_union_iff (S : Set V) _ _ A B
      (bubble_currentSources_subset E₁ (S : Set V) hE₁ p.1) ?_ hA hB
    rw [Set.disjoint_left]
    intro v hv hvS
    exact bubble_currentSources_subset E₂ ((S : Set V)ᶜ) hE₂ p.2 hv hvS
  unfold bubbleCurrentSum
  rw [hs₁.tsum_mul_tsum hs₂ (hs₁.mul_of_nonneg hs₂ h0₁ h0₂),
    ← (bubbleSplitGlue_injective E E₁ E₂ h₁ h₂ hd).tsum_eq hsupp]
  refine tsum_congr fun p ↦ ?_
  have hz : (∀ e : E, (e : Sym2 V) ∉ E₁ → (e : Sym2 V) ∉ E₂ → bubbleSplitGlue E E₁ E₂ p e = 0) ↔
      True :=
    iff_true_intro fun e he₁ he₂ ↦ bubbleSplitGlue_eq_zero E E₁ E₂ p e he₁ he₂
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hsrc p, hz, true_and,
    bubbleRestrict_bubbleSplitGlue_left E E₁ E₂ h₁ h₂ hd p,
    bubbleRestrict_bubbleSplitGlue_right E E₁ E₂ h₁ h₂ hd p,
    bubble_currentWeight_bubbleSplitGlue E E₁ E₂ h₁ h₂ hd J p]
  by_cases hA' : currentSources E₁ p.1 = A <;> by_cases hB' : currentSources E₂ p.2 = B <;>
    by_cases hQ : Q p.1 <;> by_cases hP : P p.2 <;> simp [hA', hB', hQ, hP]

open Classical in
/-- **Handshake lemma on a closed vertex set** (referee L1d). If no bond carrying current joins
`W` to its complement, then `W` contains an even number of sources. -/
theorem bubble_even_card_sources_closed (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (n : E → ℕ) (W : Finset V)
    (hW : ∀ e : E, 0 < n e → ∀ u ∈ (e : Sym2 V), ∀ v ∈ (e : Sym2 V), u ∈ W → v ∈ W) :
    Even (W.filter fun v ↦ v ∈ currentSources E n).card := by
  set deg : V → ℕ := fun v ↦ ∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e with hdeg
  have hsum : ∑ v ∈ W, deg v = ∑ e : E, n e * (W.filter (· ∈ (e : Sym2 V))).card := by
    simp only [hdeg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have heven : Even (∑ v ∈ W, deg v) := by
    rw [hsum]
    refine Finset.even_sum _ fun e _ ↦ ?_
    rcases Nat.eq_zero_or_pos (n e) with h0 | hpos
    · rw [h0, zero_mul]
      exact Even.zero
    refine Even.mul_left ?_ _
    have hcl := hW e hpos
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun h ↦ hE _ he (by simp [h])
      have hfil : W.filter (· ∈ s(a, b)) = ({a, b} : Finset V).filter (· ∈ W) := by
        ext v
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      simp only
      rw [hfil, Finset.filter_insert, Finset.filter_singleton]
      by_cases ha : a ∈ W
      · have hb : b ∈ W := hcl a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b) ha
        simp only [ha, hb, ↓reduceIte]
        rw [Finset.card_pair hab]
        exact even_two
      · have hb : b ∉ W := fun h ↦
          ha (hcl b (Sym2.mem_mk_right a b) a (Sym2.mem_mk_left a b) h)
        simp only [ha, hb, ↓reduceIte, Finset.card_empty]
        exact Even.zero
  rw [Finset.even_sum_iff_even_card_odd] at heven
  convert heven using 2
  ext v
  simp only [Finset.mem_filter]
  exact Iff.rfl

end Ising3D
