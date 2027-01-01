import Ising.Shared.Criticality.BubbleDivergence.Split

/-!
# Bubble divergence, stage S3 (L2): the random-current proof of Lieb's inequality

Helper lemmas for `bubble_lieb` (`BubbleLieb.lean`), following the referee report
`IsingNonDFinite_data/evidence/c56_plan/REFEREE_REPORT.txt`, §2 (ii) (a)–(c).

* `bubbleLieb_exists_exit` (a): a current with sources `{o} Δ {z}`, `o ∈ S`, `z ∉ S`, charges a
  bond `s(u, v)` with `v ∉ S` and `u` connected to `o` by the current inside `S`.
* `bubbleLieb_currentSum_le_sum`, `bubbleLieb_currentSum_decrement` (b): the union bound over
  the exit bonds and the removal of one unit of current at a bond (a factor at most `J_{uv}`).
* `bubbleLieb_currentSum_restrict`: a current sum with an event of the restriction to `E₁ ⊆ E`
  as an iterated sum, the current on `E \ E₁` being summed last.
* `bubbleLieb_switch_le`, `bubbleLieb_restrict_switch_le` (c): the switching lemma with an
  auxiliary sourceless current on `E₁`,
  `Z^B_E[o ↔ u in n|E₁] Z^∅_{E₁} ≤ Z^{B Δ ({o} Δ {u})}_E Z^{{o} Δ {u}}_{E₁}` (also for `u = o`).
* `bubbleLieb_currentSum_le`: Lieb's inequality for current sums,
  `Z^{oz} Z^∅_S ≤ β Σ_{u ∈ S} Σ_{v ∉ S, uv ∈ E} Z^{ou}_S Z^{vz}`.
-/

open Filter Topology

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- Finite subadditivity of current sums with events: if, on every current with sources `A`,
the event `P` implies one of the events `Q i` with `i ∈ s`, then
`Z^A[P] ≤ Σ_{i ∈ s} Z^A[Q i]`. -/
theorem bubbleLieb_currentSum_le_sum {ι : Type*} (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) (P : (E → ℕ) → Prop) (s : Finset ι)
    (Q : ι → (E → ℕ) → Prop)
    (h : ∀ n : E → ℕ, currentSources E n = A → P n → ∃ i ∈ s, Q i n) :
    bubbleCurrentSum E J A P ≤ ∑ i ∈ s, bubbleCurrentSum E J A (Q i) := by
  have hnn : ∀ m : E → ℕ, 0 ≤ currentWeight E J m := currentWeight_nonneg E J hJ
  unfold bubbleCurrentSum
  rw [← Summable.tsum_finsetSum fun i _ ↦ summable_bubbleCurrentSum E J hJ A (Q i)]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_bubbleCurrentSum E J hJ A P)
    (summable_sum fun i _ ↦ summable_bubbleCurrentSum E J hJ A (Q i))
  by_cases hn : n ∈ {n : E → ℕ | currentSources E n = A ∧ P n}
  · obtain ⟨i, hi, hQ⟩ := h n hn.1 hn.2
    rw [Set.indicator_of_mem hn]
    refine le_trans (le_of_eq ?_)
      (Finset.single_le_sum (fun j _ ↦ Set.indicator_nonneg (fun m _ ↦ hnn m) n) hi)
    rw [Set.indicator_of_mem (show n ∈ {n : E → ℕ | currentSources E n = A ∧ Q i n} from
      ⟨hn.1, hQ⟩)]
  · rw [Set.indicator_of_notMem hn]
    exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun m _ ↦ hnn m) n

/-- The current with one unit at the bond `s(u, v)` and nothing elsewhere. -/
def bubbleLiebUnit (E : Finset (Sym2 V)) (u v : V) : E → ℕ :=
  fun e ↦ if s(u, v) = (e : Sym2 V) then 1 else 0

/-- Adding one unit of current at the bond `s(u, v)` adds `{u, v}` to the sources. -/
theorem bubbleLieb_currentSources_add_unit (E : Finset (Sym2 V)) {u v : V} (h : s(u, v) ∈ E)
    (n : E → ℕ) :
    currentSources E (n + bubbleLiebUnit E u v) = symmDiff (currentSources E n) {u, v} := by
  rw [currentSources_add]
  exact congrArg _ (currentSources_single E h)

/-- Adding one unit of current at a bond multiplies the weight by at most the coupling of the
bond. -/
theorem bubbleLieb_currentWeight_add_unit_le (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) {u v : V} (h : s(u, v) ∈ E) (n : E → ℕ) :
    currentWeight E J (n + bubbleLiebUnit E u v) ≤ J s(u, v) * currentWeight E J n := by
  have hprod : J s(u, v) = ∏ e : E, if (⟨s(u, v), h⟩ : E) = e then J e else 1 := by
    rw [Finset.prod_ite_eq]
    simp
  rw [hprod]
  unfold currentWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀
    (fun (e : E) _ ↦ div_nonneg (pow_nonneg (hJ e e.2) _) (Nat.cast_nonneg _)) fun e _ ↦ ?_
  by_cases he : s(u, v) = (e : Sym2 V)
  · have he' : (⟨s(u, v), h⟩ : E) = e := Subtype.ext he
    have hδ : bubbleLiebUnit E u v e = 1 := by simp only [bubbleLiebUnit, he, ↓reduceIte]
    simp only [he', ↓reduceIte]
    rw [Pi.add_apply, hδ, pow_succ', mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hJ e e.2)
    refine div_le_div_of_nonneg_left (pow_nonneg (hJ e e.2) _) (by positivity) ?_
    exact_mod_cast Nat.factorial_le (Nat.le_succ _)
  · have he' : ¬ (⟨s(u, v), h⟩ : E) = e := fun h' ↦ he (congrArg Subtype.val h')
    have hδ : bubbleLiebUnit E u v e = 0 := by simp only [bubbleLiebUnit, he, ↓reduceIte]
    simp only [he', ↓reduceIte]
    rw [Pi.add_apply, hδ, add_zero, one_mul]

/-- **Decrementing a current at a bond.** The currents with sources `A` that charge the bond
`s(u, v)` are the currents `n + 1_{uv}`, where `n` has sources `A Δ {u, v}`; the weight
changes by a factor at most `J_{uv}`. Hence
`Z^A[n_{uv} ≥ 1 ∧ P] ≤ J_{uv} Z^{A Δ {u, v}}[P(· + 1_{uv})]`. -/
theorem bubbleLieb_currentSum_decrement (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) {u v : V} (h : s(u, v) ∈ E) (A : Set V) (P : (E → ℕ) → Prop) :
    bubbleCurrentSum E J A (fun n ↦ 0 < bubbleVal E n s(u, v) ∧ P n) ≤
      J s(u, v) * bubbleCurrentSum E J (symmDiff A {u, v})
        (fun n ↦ P (n + bubbleLiebUnit E u v)) := by
  have hinj : Function.Injective fun n : E → ℕ ↦ n + bubbleLiebUnit E u v :=
    fun a b hab ↦ add_right_cancel hab
  have hsupp : Function.support (Set.indicator {n : E → ℕ | currentSources E n = A ∧
      (0 < bubbleVal E n s(u, v) ∧ P n)} (currentWeight E J)) ⊆
      Set.range fun n : E → ℕ ↦ n + bubbleLiebUnit E u v := by
    intro n hn
    have hn' := Set.mem_of_indicator_ne_zero hn
    have hpos : 0 < n ⟨s(u, v), h⟩ := by
      have := hn'.2.1
      rwa [bubbleVal_of_mem E n h] at this
    refine ⟨n - bubbleLiebUnit E u v, tsub_add_cancel_of_le fun e ↦ ?_⟩
    by_cases he : s(u, v) = (e : Sym2 V)
    · have he' : (⟨s(u, v), h⟩ : E) = e := Subtype.ext he
      simp only [bubbleLiebUnit, he, ↓reduceIte]
      rw [← he']
      exact hpos
    · simp only [bubbleLiebUnit, he, ↓reduceIte]
      exact Nat.zero_le _
  unfold bubbleCurrentSum
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    ((summable_bubbleCurrentSum E J hJ A _).comp_injective hinj)
    ((summable_bubbleCurrentSum E J hJ _ _).mul_left _)
  have hJuv : 0 ≤ J s(u, v) := hJ _ h
  by_cases hn : n + bubbleLiebUnit E u v ∈ {n : E → ℕ | currentSources E n = A ∧
      (0 < bubbleVal E n s(u, v) ∧ P n)}
  · have hsrc : currentSources E n = symmDiff A {u, v} := by
      rw [← hn.1, bubbleLieb_currentSources_add_unit E h, symmDiff_symmDiff_cancel_right]
    rw [Set.indicator_of_mem hn, Set.indicator_of_mem (show n ∈ {n : E → ℕ |
      currentSources E n = symmDiff A {u, v} ∧ P (n + bubbleLiebUnit E u v)} from
        ⟨hsrc, hn.2.2⟩)]
    exact bubbleLieb_currentWeight_add_unit_le E J hJ h n
  · rw [Set.indicator_of_notMem hn]
    exact mul_nonneg hJuv (Set.indicator_nonneg (fun m _ ↦ currentWeight_nonneg E J hJ m) n)

/-- Adding a unit of current at a bond outside `E₁` does not change the restriction to `E₁`. -/
theorem bubbleLieb_restrict_add_unit (E E₁ : Finset (Sym2 V)) {u v : V} (h : s(u, v) ∉ E₁)
    (n : E → ℕ) :
    bubbleRestrict E E₁ (n + bubbleLiebUnit E u v) = bubbleRestrict E E₁ n := by
  funext e
  have he : ¬ s(u, v) = (e : Sym2 V) := fun h' ↦ h (h' ▸ e.2)
  by_cases hE : (e : Sym2 V) ∈ E
  · rw [bubbleRestrict, bubbleRestrict, bubbleVal_of_mem E _ hE, bubbleVal_of_mem E _ hE,
      Pi.add_apply]
    simp only [bubbleLiebUnit, he, ↓reduceIte, add_zero]
  · rw [bubbleRestrict, bubbleRestrict, bubbleVal_of_notMem E _ hE, bubbleVal_of_notMem E _ hE]

/-- The currents on `E` as pairs of a current on `E \ E₁` and a current on `E₁ ⊆ E`. -/
noncomputable def bubbleLiebEquiv (E E₁ : Finset (Sym2 V)) (h : E₁ ⊆ E) :
    (E → ℕ) ≃ (↥(E \ E₁) → ℕ) × (E₁ → ℕ) :=
  (Equiv.ofBijective _ (bubble_restrict_bijective E E₁ h)).trans (Equiv.prodComm _ _)

/-- A current sum with an event of the restriction to `E₁ ⊆ E`, summed first over the part of
the current on `E₁`: `Z^B_E[P(n|E₁)] = Σ_{n₂ on E \ E₁} w(n₂) Z^{B Δ ∂n₂}_{E₁}[P]`. -/
theorem bubbleLieb_currentSum_restrict (E E₁ : Finset (Sym2 V)) (h : E₁ ⊆ E) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (B : Set V) (P : (E₁ → ℕ) → Prop) :
    bubbleCurrentSum E J B (fun n ↦ P (bubbleRestrict E E₁ n)) =
      ∑' n₂ : ↥(E \ E₁) → ℕ, currentWeight (E \ E₁) J n₂ *
        bubbleCurrentSum E₁ J (symmDiff B (currentSources (E \ E₁) n₂)) P := by
  have hJ₁ : ∀ e ∈ E₁, 0 ≤ J e := fun e he ↦ hJ e (h he)
  have hJ₂ : ∀ e ∈ E \ E₁, 0 ≤ J e := fun e he ↦ hJ e (Finset.mem_sdiff.1 he).1
  set g : (↥(E \ E₁) → ℕ) × (E₁ → ℕ) → ℝ :=
    Set.indicator {p : (↥(E \ E₁) → ℕ) × (E₁ → ℕ) |
      currentSources E₁ p.2 = symmDiff B (currentSources (E \ E₁) p.1) ∧ P p.2}
      (fun p ↦ currentWeight (E \ E₁) J p.1 * currentWeight E₁ J p.2) with hg
  have hgs : Summable g :=
    ((summable_currentWeight (E \ E₁) J hJ₂).mul_of_nonneg (summable_currentWeight E₁ J hJ₁)
      (fun n ↦ currentWeight_nonneg _ J hJ₂ n) fun n ↦ currentWeight_nonneg E₁ J hJ₁ n).indicator _
  have hfg : ∀ n : E → ℕ, Set.indicator {n : E → ℕ | currentSources E n = B ∧
      P (bubbleRestrict E E₁ n)} (currentWeight E J) n = g (bubbleLiebEquiv E E₁ h n) := by
    intro n
    have hφ : bubbleLiebEquiv E E₁ h n =
        (bubbleRestrict E (E \ E₁) n, bubbleRestrict E E₁ n) := rfl
    have hsrc := bubble_currentSources_restrict E E₁ h n
    rw [hφ, hg]
    by_cases hn : currentSources E n = B ∧ P (bubbleRestrict E E₁ n)
    · have hmem : (bubbleRestrict E (E \ E₁) n, bubbleRestrict E E₁ n) ∈
          {p : (↥(E \ E₁) → ℕ) × (E₁ → ℕ) |
            currentSources E₁ p.2 = symmDiff B (currentSources (E \ E₁) p.1) ∧ P p.2} := by
        refine ⟨?_, hn.2⟩
        rw [← hn.1, hsrc, symmDiff_symmDiff_cancel_right]
      rw [Set.indicator_of_mem (show n ∈ {n : E → ℕ | currentSources E n = B ∧
        P (bubbleRestrict E E₁ n)} from hn), Set.indicator_of_mem hmem,
        bubble_currentWeight_restrict E E₁ h J n, mul_comm]
    · have hmem : (bubbleRestrict E (E \ E₁) n, bubbleRestrict E E₁ n) ∉
          {p : (↥(E \ E₁) → ℕ) × (E₁ → ℕ) |
            currentSources E₁ p.2 = symmDiff B (currentSources (E \ E₁) p.1) ∧ P p.2} := by
        rintro ⟨h1, h2⟩
        refine hn ⟨?_, h2⟩
        rw [hsrc, h1, symmDiff_symmDiff_cancel_right]
      rw [Set.indicator_of_notMem (show n ∉ {n : E → ℕ | currentSources E n = B ∧
        P (bubbleRestrict E E₁ n)} from hn), Set.indicator_of_notMem hmem]
  unfold bubbleCurrentSum
  rw [tsum_congr hfg, (bubbleLiebEquiv E E₁ h).tsum_eq g, hgs.tsum_prod]
  refine tsum_congr fun n₂ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun n₁ ↦ ?_
  rw [hg]
  by_cases hn : currentSources E₁ n₁ = symmDiff B (currentSources (E \ E₁) n₂) ∧ P n₁
  · rw [Set.indicator_of_mem (show (n₂, n₁) ∈ {p : (↥(E \ E₁) → ℕ) × (E₁ → ℕ) |
      currentSources E₁ p.2 = symmDiff B (currentSources (E \ E₁) p.1) ∧ P p.2} from hn),
      Set.indicator_of_mem (show n₁ ∈ {n : E₁ → ℕ | currentSources E₁ n =
        symmDiff B (currentSources (E \ E₁) n₂) ∧ P n} from hn)]
  · rw [Set.indicator_of_notMem (show (n₂, n₁) ∉ {p : (↥(E \ E₁) → ℕ) × (E₁ → ℕ) |
      currentSources E₁ p.2 = symmDiff B (currentSources (E \ E₁) p.1) ∧ P p.2} from hn),
      Set.indicator_of_notMem (show n₁ ∉ {n : E₁ → ℕ | currentSources E₁ n =
        symmDiff B (currentSources (E \ E₁) n₂) ∧ P n} from hn), mul_zero]

/-- The terms of the decomposition `bubbleLieb_currentSum_restrict` are summable. -/
theorem bubbleLieb_summable_restrict (E E₁ : Finset (Sym2 V)) (h : E₁ ⊆ E) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A : (↥(E \ E₁) → ℕ) → Set V) (P : (E₁ → ℕ) → Prop) :
    Summable fun n₂ : ↥(E \ E₁) → ℕ ↦ currentWeight (E \ E₁) J n₂ *
      bubbleCurrentSum E₁ J (A n₂) P := by
  have hJ₁ : ∀ e ∈ E₁, 0 ≤ J e := fun e he ↦ hJ e (h he)
  have hJ₂ : ∀ e ∈ E \ E₁, 0 ≤ J e := fun e he ↦ hJ e (Finset.mem_sdiff.1 he).1
  refine Summable.of_nonneg_of_le
    (fun n₂ ↦ mul_nonneg (currentWeight_nonneg _ J hJ₂ n₂) (bubbleCurrentSum_nonneg E₁ J hJ₁ _ P))
    (fun n₂ ↦ mul_le_mul_of_nonneg_left ?_ (currentWeight_nonneg _ J hJ₂ n₂))
    ((summable_currentWeight (E \ E₁) J hJ₂).mul_right (∑' n : E₁ → ℕ, currentWeight E₁ J n))
  exact Summable.tsum_le_tsum
    (fun n ↦ Set.indicator_le_self' (fun _ _ ↦ currentWeight_nonneg E₁ J hJ₁ _) n)
    (summable_bubbleCurrentSum E₁ J hJ₁ _ P) (summable_currentWeight E₁ J hJ₁)

omit [DecidableEq V] in
/-- The graph traced by a current grows when a second current is added. -/
theorem bubbleLieb_currentGraph_le_add (E : Finset (Sym2 V)) (n m : E → ℕ) :
    currentGraph E n ≤ currentGraph E (n + m) := by
  apply SimpleGraph.fromEdgeSet_mono
  rintro e ⟨he, hpos⟩
  exact ⟨he, lt_of_lt_of_le hpos (Nat.le_add_right _ _)⟩

/-- **Switching with a sourceless current.** For currents on a finite graph,
`Z^A[o ↔ u] Z^∅ ≤ Z^{A Δ ({o} Δ {u})} Z^{{o} Δ {u}}`: add an independent sourceless current
(the connection survives) and apply the switching lemma. -/
theorem bubbleLieb_switch_le (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) (o u : V) :
    bubbleCurrentSum E J A (fun n ↦ (currentGraph E n).Reachable o u) * currentSum E J ∅ ≤
      currentSum E J (symmDiff A (symmDiff ({o} : Set V) {u})) *
        currentSum E J (symmDiff ({o} : Set V) {u}) := by
  rcases eq_or_ne o u with rfl | hou
  · have h0 : symmDiff ({o} : Set V) {o} = ∅ := symmDiff_self _
    have h1 : symmDiff A (∅ : Set V) = A := symmDiff_bot _
    rw [h0, h1, ← bubbleCurrentSum_true E J A]
    exact mul_le_mul_of_nonneg_right
      (bubbleCurrentSum_mono E J hJ A fun _ _ _ ↦ trivial) (currentSum_nonneg E J hJ _)
  · have h0 : symmDiff ({o} : Set V) {u} = {o, u} := by
      ext w
      simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
        · exact Or.inl h1
        · exact Or.inr h1
      · rintro (rfl | rfl)
        · exact Or.inl ⟨rfl, hou⟩
        · exact Or.inr ⟨rfl, fun h ↦ hou h.symm⟩
    have hsw := doubleCurrentWeight_switch E J hE hJ (symmDiff A {o, u}) o u hou fun _ ↦ True
    rw [doubleCurrentWeight_true E J hJ, symmDiff_symmDiff_cancel_right] at hsw
    rw [h0, hsw]
    have hs₁ := summable_bubbleCurrentSum E J hJ A fun n ↦ (currentGraph E n).Reachable o u
    have hs₂ : Summable (Set.indicator {n : E → ℕ | currentSources E n = ∅}
        (currentWeight E J)) := (summable_currentWeight E J hJ).indicator _
    have hnn : ∀ (T : Set (E → ℕ)), 0 ≤ Set.indicator T (currentWeight E J) :=
      fun T n ↦ Set.indicator_nonneg (fun n _ ↦ currentWeight_nonneg E J hJ n) n
    unfold bubbleCurrentSum currentSum doubleCurrentWeight
    rw [hs₁.tsum_mul_tsum hs₂ (hs₁.mul_of_nonneg hs₂ (hnn _) (hnn _))]
    refine Summable.tsum_le_tsum (fun p ↦ ?_) (hs₁.mul_of_nonneg hs₂ (hnn _) (hnn _))
      (summable_doubleCurrent E J hJ _)
    by_cases hp : (currentSources E p.1 = A ∧ (currentGraph E p.1).Reachable o u) ∧
        currentSources E p.2 = ∅
    · rw [Set.indicator_of_mem (show p.1 ∈ {n : E → ℕ | currentSources E n = A ∧
        (currentGraph E n).Reachable o u} from hp.1),
        Set.indicator_of_mem (show p.2 ∈ {n : E → ℕ | currentSources E n = ∅} from hp.2),
        Set.indicator_of_mem (show p ∈ {p : (E → ℕ) × (E → ℕ) | currentSources E p.1 = A ∧
          currentSources E p.2 = ∅ ∧ (True ∧ (currentGraph E (p.1 + p.2)).Reachable o u)} from
            ⟨hp.1.1, hp.2, trivial,
              hp.1.2.mono (bubbleLieb_currentGraph_le_add E p.1 p.2)⟩)]
    · have hz : Set.indicator {n : E → ℕ | currentSources E n = A ∧
          (currentGraph E n).Reachable o u} (currentWeight E J) p.1 *
          Set.indicator {n : E → ℕ | currentSources E n = ∅} (currentWeight E J) p.2 = 0 := by
        by_cases h1 : currentSources E p.1 = A ∧ (currentGraph E p.1).Reachable o u
        · have h2 : ¬ currentSources E p.2 = ∅ := fun h2 ↦ hp ⟨h1, h2⟩
          rw [Set.indicator_of_notMem (show p.2 ∉ {n : E → ℕ | currentSources E n = ∅} from h2),
            mul_zero]
        · rw [Set.indicator_of_notMem (show p.1 ∉ {n : E → ℕ | currentSources E n = A ∧
            (currentGraph E n).Reachable o u} from h1), zero_mul]
      rw [hz]
      exact Set.indicator_nonneg (fun q _ ↦ mul_nonneg (currentWeight_nonneg E J hJ q.1)
        (currentWeight_nonneg E J hJ q.2)) p

/-- **Switching inside a sub-bond-set.** For `E₁ ⊆ E`, with the connection `o ↔ u` read in the
restriction of the current to `E₁`,
`Z^B_E[o ↔ u in n|E₁] Z^∅_{E₁} ≤ Z^{B Δ ({o} Δ {u})}_E Z^{{o} Δ {u}}_{E₁}`. -/
theorem bubbleLieb_restrict_switch_le (E E₁ : Finset (Sym2 V)) (h : E₁ ⊆ E) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 ≤ J e) (B : Set V) (o u : V) :
    bubbleCurrentSum E J B
        (fun n ↦ (currentGraph E₁ (bubbleRestrict E E₁ n)).Reachable o u) *
        currentSum E₁ J ∅ ≤
      currentSum E J (symmDiff B (symmDiff ({o} : Set V) {u})) *
        currentSum E₁ J (symmDiff ({o} : Set V) {u}) := by
  have hE₁ : ∀ e ∈ E₁, ¬ e.IsDiag := fun e he ↦ hE e (h he)
  have hJ₁ : ∀ e ∈ E₁, 0 ≤ J e := fun e he ↦ hJ e (h he)
  have hJ₂ : ∀ e ∈ E \ E₁, 0 ≤ J e := fun e he ↦ hJ e (Finset.mem_sdiff.1 he).1
  have hD := bubbleLieb_currentSum_restrict E E₁ h J hJ
    (symmDiff B (symmDiff ({o} : Set V) {u})) fun _ ↦ True
  simp only [bubbleCurrentSum_true] at hD
  rw [bubbleLieb_currentSum_restrict E E₁ h J hJ B fun m ↦ (currentGraph E₁ m).Reachable o u,
    hD, ← tsum_mul_right, ← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun n₂ ↦ ?_)
    ((bubbleLieb_summable_restrict E E₁ h J hJ _ _).mul_right _) ?_
  · rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (currentWeight_nonneg _ J hJ₂ n₂)
    rw [symmDiff_right_comm]
    exact bubbleLieb_switch_le E₁ J hE₁ hJ₁ _ o u
  · have hs := bubbleLieb_summable_restrict E E₁ h J hJ
      (fun n₂ ↦ symmDiff (symmDiff B (symmDiff ({o} : Set V) {u}))
        (currentSources (E \ E₁) n₂)) fun _ ↦ True
    simp only [bubbleCurrentSum_true] at hs
    exact hs.mul_right _

/-- **The exit bond.** A current with sources `{o} Δ {z}`, where `o ∈ S` and `z ∉ S`, charges
a bond `s(u, v)` with `v ∉ S` and `u ∈ S` connected to `o` by the part of the current inside
`S`: otherwise the cluster of `o` inside `S` would be closed and contain exactly one source. -/
theorem bubbleLieb_exists_exit (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (S : Finset V) (o z : V) (ho : o ∈ S)
    (hzS : z ∉ S) (n : E → ℕ) (hn : currentSources E n = symmDiff ({o} : Set V) {z}) :
    ∃ u ∈ S, ∃ v ∈ (Vs \ S).filter (fun v ↦ s(u, v) ∈ E), 0 < bubbleVal E n s(u, v) ∧
      (currentGraph (bubbleInduced E S)
        (bubbleRestrict E (bubbleInduced E S) n)).Reachable o u := by
  classical
  by_contra hcon
  push Not at hcon
  set Γ := currentGraph (bubbleInduced E S) (bubbleRestrict E (bubbleInduced E S) n) with hΓ
  set W : Finset V := S.filter fun w ↦ Γ.Reachable o w with hW
  have hclosed : ∀ e : E, 0 < n e → ∀ a ∈ (e : Sym2 V), ∀ b ∈ (e : Sym2 V),
      a ∈ W → b ∈ W := by
    intro e hpos a ha b hb haW
    rcases eq_or_ne a b with rfl | hab
    · exact haW
    have he : (e : Sym2 V) = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩
    rw [hW, Finset.mem_filter] at haW ⊢
    have hmem : s(a, b) ∈ E := he ▸ e.2
    have hval : bubbleVal E n s(a, b) = n e := by
      rw [← he]
      exact bubbleVal_coe E n e
    by_cases hbS : b ∈ S
    · refine ⟨hbS, haW.2.trans (SimpleGraph.Adj.reachable ?_)⟩
      have hind : s(a, b) ∈ bubbleInduced E S := mem_bubbleInduced.2 ⟨hmem, fun w hw ↦ by
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        · exact haW.1
        · exact hbS⟩
      rw [hΓ, currentGraph, SimpleGraph.fromEdgeSet_adj]
      refine ⟨⟨hind, ?_⟩, hab⟩
      change 0 < bubbleVal E n s(a, b)
      rw [hval]
      exact hpos
    · exfalso
      have hbV : b ∈ Vs := (hE _ hmem).2 b (Sym2.mem_mk_right a b)
      exact hcon a haW.1 b (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hbV, hbS⟩, hmem⟩)
        (by rw [hval]; exact hpos) haW.2
  have hev := bubble_even_card_sources_closed E (fun e he ↦ (hE e he).1) n W hclosed
  have hoz : o ≠ z := fun h ↦ hzS (h ▸ ho)
  have hfil : (W.filter fun v ↦ v ∈ currentSources E n) = {o} := by
    ext w
    rw [Finset.mem_filter, hn, Set.mem_symmDiff, Finset.mem_singleton, hW, Finset.mem_filter]
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hwS, -⟩, ⟨h1, -⟩ | ⟨h1, -⟩⟩
      · exact h1
      · exact absurd (h1 ▸ hwS) hzS
    · rintro rfl
      exact ⟨⟨ho, SimpleGraph.Reachable.refl _⟩, Or.inl ⟨rfl, hoz⟩⟩
  rw [hfil, Finset.card_singleton] at hev
  exact Nat.not_even_one hev

/-- **One exit bond.** For a bond `s(u, v)` with `u ∈ S` and `v ∉ S`: decrement the current at
the bond, then switch inside `S` with a sourceless current on the bonds of `S`,
`Z^{oz}[n_{uv} ≥ 1, o ↔ u in n|E(S)] Z^∅_S ≤ β Z^{ou}_S Z^{vz}`. -/
theorem bubbleLieb_exit_term_le (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (β : ℝ)
    (hβ : 0 ≤ β) (S : Finset V) (o z u v : V) (hu : u ∈ S) (hv : v ∉ S) (huv : s(u, v) ∈ E) :
    bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {z})
        (fun n ↦ 0 < bubbleVal E n s(u, v) ∧ (currentGraph (bubbleInduced E S)
          (bubbleRestrict E (bubbleInduced E S) n)).Reachable o u) *
        currentSum (bubbleInduced E S) (fun _ ↦ β) ∅ ≤
      β * (currentSum (bubbleInduced E S) (fun _ ↦ β) (symmDiff ({o} : Set V) {u}) *
        currentSum E (fun _ ↦ β) (symmDiff ({v} : Set V) {z})) := by
  have hJ : ∀ e ∈ E, 0 ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hJ₁ : ∀ e ∈ bubbleInduced E S, 0 ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
  have hnot : s(u, v) ∉ bubbleInduced E S := fun h ↦
    hv ((mem_bubbleInduced.1 h).2 v (Sym2.mem_mk_right u v))
  have hset : symmDiff (symmDiff (symmDiff ({o} : Set V) {z}) {u, v})
      (symmDiff ({o} : Set V) {u}) = symmDiff ({v} : Set V) {z} := by
    ext w
    simp only [Set.mem_symmDiff, Set.mem_singleton_iff, Set.mem_insert_iff]
    have h1 : w = u → w = v → False := fun h1 h2 ↦ hne (h1.symm.trans h2)
    tauto
  have hdec := bubbleLieb_currentSum_decrement E (fun _ ↦ β) hJ huv
    (symmDiff ({o} : Set V) {z}) fun n ↦ (currentGraph (bubbleInduced E S)
      (bubbleRestrict E (bubbleInduced E S) n)).Reachable o u
  simp only [bubbleLieb_restrict_add_unit E (bubbleInduced E S) hnot] at hdec
  have hsw := bubbleLieb_restrict_switch_le E (bubbleInduced E S) (bubbleInduced_subset E S)
    (fun _ ↦ β) hE hJ (symmDiff (symmDiff ({o} : Set V) {z}) {u, v}) o u
  rw [hset] at hsw
  refine (mul_le_mul_of_nonneg_right hdec (currentSum_nonneg _ _ hJ₁ _)).trans ?_
  rw [mul_assoc, mul_comm (currentSum (bubbleInduced E S) _ _)]
  exact mul_le_mul_of_nonneg_left hsw hβ

/-- **Lieb's inequality for current sums**: for `o ∈ S` and `z ∉ S`,
`Z^{oz} Z^∅_S ≤ β Σ_{u ∈ S} Σ_{v ∉ S, uv ∈ E} Z^{ou}_S Z^{vz}`. -/
theorem bubbleLieb_currentSum_le (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (β : ℝ) (hβ : 0 ≤ β) (S : Finset V)
    (o z : V) (ho : o ∈ S) (hzS : z ∉ S) :
    currentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {z}) *
        currentSum (bubbleInduced E S) (fun _ ↦ β) ∅ ≤
      β * ∑ u ∈ S, ∑ v ∈ (Vs \ S).filter (fun v ↦ s(u, v) ∈ E),
        currentSum (bubbleInduced E S) (fun _ ↦ β) (symmDiff ({o} : Set V) {u}) *
          currentSum E (fun _ ↦ β) (symmDiff ({v} : Set V) {z}) := by
  have hJ : ∀ e ∈ E, 0 ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (hE e he).1
  have hJ₁ : ∀ e ∈ bubbleInduced E S, 0 ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hZ₁ := currentSum_empty_pos (bubbleInduced E S) (fun _ ↦ β) hJ₁
  -- union bound over the exit bonds
  have hunion : currentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {z}) ≤
      ∑ u ∈ S, ∑ v ∈ (Vs \ S).filter (fun v ↦ s(u, v) ∈ E),
        bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {z})
          (fun n ↦ 0 < bubbleVal E n s(u, v) ∧ (currentGraph (bubbleInduced E S)
            (bubbleRestrict E (bubbleInduced E S) n)).Reachable o u) := by
    rw [← bubbleCurrentSum_true]
    refine (bubbleLieb_currentSum_le_sum E _ hJ _ _ S
      (fun u n ↦ ∃ v ∈ (Vs \ S).filter (fun v ↦ s(u, v) ∈ E), 0 < bubbleVal E n s(u, v) ∧
        (currentGraph (bubbleInduced E S)
          (bubbleRestrict E (bubbleInduced E S) n)).Reachable o u)
      fun n hn _ ↦ bubbleLieb_exists_exit Vs E hE S o z ho hzS n hn).trans ?_
    refine Finset.sum_le_sum fun u _ ↦ ?_
    exact bubbleLieb_currentSum_le_sum E _ hJ _ _ _ _ fun n _ hP ↦ hP
  refine (mul_le_mul_of_nonneg_right hunion hZ₁.le).trans ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  exact bubbleLieb_exit_term_le E hE' β hβ S o z u v hu
    (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).2 (Finset.mem_filter.1 hv).2

end Ising3D
