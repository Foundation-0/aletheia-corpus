import Ising.Shared.Criticality.BubbleDivergence.ReflSwitchCount

/-!
# Bubble divergence, stage S5 (L4): folding a current along a reflection structure

Tools for `bubble_reflected_switch` (`BubbleReflSwitch.lean`). In a reflection structure
`BubbleRS Vs E θ L H`, let `σ = bubbleReflBond E θ` be the reflection of bonds and
`M = bubbleReflLeftBonds E L` the bonds meeting `L`. By `bubbleReflSwitch_tsum_reindex` every
current is uniquely `n = (m - k) + k ∘ σ` with `k ≤ m`, `m = 0` on `σ M`, `k = 0` off `M`
(`k` is the reflection of the part of `n` on the right, `m` is the folded current plus the part
of `n` inside the plane). For such a pair:

* `bubbleReflSwitch_currentWeight_pair`: `w(n) = w(m) ∏_e C(m_e, k_e)` (constant coupling);
* `bubbleReflSwitch_foldGraph_pair`: the fold graph of `n` is the traced graph of `m` on `M`;
* `bubbleReflSwitch_sources_pair_iff`: for `A, B ⊆ L`, `∂n = A Δ (B ∪ θ B)` iff `∂m = A` and
  `∂k ∩ L = B`;
* `bubbleReflSwitch_currentSum_eq_tsum`: the resulting expansion of `Z^{A Δ (B ∪ θ B)}[x ↔ H]`
  as a sum over `m` of `w(m) 2^{Σ (m_e - 1)}` times the number of subsets of the left support
  of `m` whose sources in `L` are exactly `B`.
-/

open Filter Topology Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- The reflection of a bond of `E` (the bond itself if its image is not a bond of `E`). -/
def bubbleReflBond (E : Finset (Sym2 V)) (θ : V → V) (e : E) : E :=
  if h : Sym2.map θ (e : Sym2 V) ∈ E then ⟨Sym2.map θ (e : Sym2 V), h⟩ else e

/-- The bonds of `E` with an end in `L`. -/
def bubbleReflLeftBonds (E : Finset (Sym2 V)) (L : Finset V) : Set E :=
  {e | ∃ v ∈ (e : Sym2 V), v ∈ L}

omit [DecidableEq V] in
/-- A vertex all of whose bonds carry no current is not a source. -/
theorem bubble_notMem_currentSources_of_eq_zero (E : Finset (Sym2 V)) (n : E → ℕ) (v : V)
    (h : ∀ e : E, v ∈ (e : Sym2 V) → n e = 0) : v ∉ currentSources E n := by
  intro hv
  have h0 : (∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      by_cases he : v ∈ (e : Sym2 V)
      · rw [Set.indicator_of_mem (s := {e : E | v ∈ (e : Sym2 V)}) he, h e he]
      · exact Set.indicator_of_notMem (s := {e : E | v ∈ (e : Sym2 V)}) he _
  simp only [currentSources, Set.mem_ofPred_eq, h0] at hv
  exact absurd hv (by decide)

omit [DecidableEq V] in
/-- The weight of a sum of two currents with disjoint supports is the product of the weights. -/
theorem bubble_currentWeight_add_of_disjoint (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (a b : E → ℕ) (h : ∀ e, a e = 0 ∨ b e = 0) :
    currentWeight E J (a + b) = currentWeight E J a * currentWeight E J b := by
  unfold currentWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rcases h e with h0 | h0 <;> simp [h0]

variable {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V} {L H : Finset V}

/-- In a reflection structure the reflected bond is the image of the bond. -/
theorem bubbleReflBond_coe (hRS : BubbleRS Vs E θ L H) (e : E) :
    (bubbleReflBond E θ e : Sym2 V) = Sym2.map θ (e : Sym2 V) := by
  simp only [bubbleReflBond, hRS.map_mem e e.2, ↓reduceDIte]

/-- In a reflection structure the reflection of bonds is an involution. -/
theorem bubbleReflBond_involutive (hRS : BubbleRS Vs E θ L H) :
    Function.Involutive (bubbleReflBond E θ) := by
  intro e
  apply Subtype.ext
  rw [bubbleReflBond_coe hRS, bubbleReflBond_coe hRS, Sym2.map_map, hRS.invol.comp_self,
    Sym2.map_id, id_eq]

/-- The ends of the reflected bond are the reflections of the ends. -/
theorem mem_bubbleReflBond (hRS : BubbleRS Vs E θ L H) (e : E) (v : V) :
    v ∈ (bubbleReflBond E θ e : Sym2 V) ↔ θ v ∈ (e : Sym2 V) := by
  rw [bubbleReflBond_coe hRS, Sym2.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [hRS.invol a]
  · intro h
    exact ⟨θ v, h, hRS.invol v⟩

/-- The reflection of a bond meeting `L` does not meet `L`. -/
theorem bubbleReflBond_notMem_leftBonds (hRS : BubbleRS Vs E θ L H) (e : E)
    (he : e ∈ bubbleReflLeftBonds E L) : bubbleReflBond E θ e ∉ bubbleReflLeftBonds E L := by
  rintro ⟨w, hw, hwL⟩
  obtain ⟨u, hu, huL⟩ := he
  rw [mem_bubbleReflBond hRS] at hw
  exact hRS.no_cross e e.2 u hu (θ w) hw huL (Finset.mem_image_of_mem θ hwL)

/-- Sources of the reflected current: `v ∈ ∂(k ∘ σ) ↔ θ v ∈ ∂k`. -/
theorem bubbleReflBond_mem_currentSources_comp (hRS : BubbleRS Vs E θ L H) (k : E → ℕ) (v : V) :
    v ∈ currentSources E (k ∘ bubbleReflBond E θ) ↔ θ v ∈ currentSources E k := by
  simp only [currentSources, Set.mem_ofPred_eq]
  have hsum : ∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} (k ∘ bubbleReflBond E θ) e =
      ∑ e : E, Set.indicator {e : E | θ v ∈ (e : Sym2 V)} k e := by
    rw [← Equiv.sum_comp (bubbleReflBond_involutive hRS).toPerm
      (fun e ↦ Set.indicator {e : E | θ v ∈ (e : Sym2 V)} k e)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Function.Involutive.coe_toPerm, Set.indicator_apply, Set.mem_ofPred_eq,
      mem_bubbleReflBond hRS, hRS.invol v, Function.comp_apply]
  rw [hsum]

/-- With a constant coupling the reflected current has the same weight. -/
theorem bubbleReflBond_currentWeight_comp (hRS : BubbleRS Vs E θ L H) (β : ℝ) (k : E → ℕ) :
    currentWeight E (fun _ ↦ β) (k ∘ bubbleReflBond E θ) = currentWeight E (fun _ ↦ β) k := by
  unfold currentWeight
  exact Equiv.prod_comp (bubbleReflBond_involutive hRS).toPerm
    (fun e : E ↦ β ^ k e / ((k e).factorial : ℝ))

/-- The weight of the current `(m - k) + k ∘ σ` attached to a pair `k ≤ m` with `m = 0` on the
reflected left bonds and `k = 0` off the left bonds. -/
theorem bubbleReflSwitch_currentWeight_pair (hRS : BubbleRS Vs E θ L H) (β : ℝ) (m k : E → ℕ)
    (hk : k ≤ m) (hm : ∀ e, bubbleReflBond E θ e ∈ bubbleReflLeftBonds E L → m e = 0)
    (hk0 : ∀ e, e ∉ bubbleReflLeftBonds E L → k e = 0) :
    currentWeight E (fun _ ↦ β) (m - k + k ∘ bubbleReflBond E θ) =
      currentWeight E (fun _ ↦ β) m * ((∏ e, (m e).choose (k e) : ℕ) : ℝ) := by
  rw [bubble_currentWeight_add_of_disjoint, bubbleReflBond_currentWeight_comp hRS,
    currentWeight_sub_mul_eq E _ m k hk]
  intro e
  by_cases he : bubbleReflBond E θ e ∈ bubbleReflLeftBonds E L
  · left
    rw [Pi.sub_apply, hm e he, Nat.zero_sub]
  · right
    exact hk0 _ he

/-- The fold graph of the current `(m - k) + k ∘ σ` is the traced graph of `m` on the left
bonds. -/
theorem bubbleReflSwitch_foldGraph_pair (hRS : BubbleRS Vs E θ L H) (m k : E → ℕ)
    (hk : k ≤ m) (hm : ∀ e, bubbleReflBond E θ e ∈ bubbleReflLeftBonds E L → m e = 0)
    (hk0 : ∀ e, e ∉ bubbleReflLeftBonds E L → k e = 0) :
    bubbleFoldGraph E θ L (m - k + k ∘ bubbleReflBond E θ) =
      currentGraph E ((bubbleReflLeftBonds E L).indicator m) := by
  unfold bubbleFoldGraph currentGraph
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq]
  by_cases he : e ∈ E
  · have hσ := bubbleReflBond_involutive hRS (⟨e, he⟩ : E)
    have h1 : bubbleVal E (m - k + k ∘ bubbleReflBond E θ) e =
        m ⟨e, he⟩ - k ⟨e, he⟩ + k (bubbleReflBond E θ ⟨e, he⟩) := bubbleVal_of_mem E _ he
    have h2 : bubbleVal E (m - k + k ∘ bubbleReflBond E θ) (Sym2.map θ e) =
        m (bubbleReflBond E θ ⟨e, he⟩) - k (bubbleReflBond E θ ⟨e, he⟩) + k ⟨e, he⟩ := by
      have h3 : Sym2.map θ e = (bubbleReflBond E θ ⟨e, he⟩ : Sym2 V) :=
        (bubbleReflBond_coe hRS ⟨e, he⟩).symm
      rw [h3, bubbleVal_coe, Pi.add_apply, Function.comp_apply, hσ, Pi.sub_apply]
    have hle : k ⟨e, he⟩ ≤ m ⟨e, he⟩ := hk ⟨e, he⟩
    by_cases hM : (⟨e, he⟩ : E) ∈ bubbleReflLeftBonds E L
    · have h4 : k (bubbleReflBond E θ ⟨e, he⟩) = 0 :=
        hk0 _ (bubbleReflBond_notMem_leftBonds hRS _ hM)
      have h5 : m (bubbleReflBond E θ ⟨e, he⟩) = 0 := hm _ (by rwa [hσ])
      have h6 : ∃ v ∈ e, v ∈ L := hM
      rw [h1, h2, h4, h5]
      simp only [h6, true_and, he, exists_true_left, Set.indicator_of_mem hM]
      omega
    · have h6 : ¬ ∃ v ∈ e, v ∈ L := hM
      simp only [h6, false_and, he, exists_true_left, Set.indicator_of_notMem hM,
        lt_self_iff_false]
  · have h1 : bubbleVal E (m - k + k ∘ bubbleReflBond E θ) e = 0 := bubbleVal_of_notMem E _ he
    have h2 : bubbleVal E (m - k + k ∘ bubbleReflBond E θ) (Sym2.map θ e) = 0 := by
      refine bubbleVal_of_notMem E _ fun h ↦ he ?_
      have h3 := hRS.map_mem _ h
      rwa [Sym2.map_map, hRS.invol.comp_self, Sym2.map_id, id_eq] at h3
    simp only [h1, h2, lt_self_iff_false, or_self, and_false, he, IsEmpty.exists_iff]

/-- Membership in the sources of the current `(m - k) + k ∘ σ`, `k ≤ m`. -/
theorem bubbleReflSwitch_mem_sources_pair (hRS : BubbleRS Vs E θ L H) (m k : E → ℕ)
    (hk : k ≤ m) (v : V) :
    v ∈ currentSources E (m - k + k ∘ bubbleReflBond E θ) ↔
      ((v ∈ currentSources E m ↔ v ∈ currentSources E k) ↔ θ v ∈ currentSources E k) := by
  have hadd := currentSources_add E (m - k) k
  rw [tsub_add_cancel_of_le hk] at hadd
  rw [currentSources_add, Set.mem_symmDiff, bubbleReflBond_mem_currentSources_comp hRS, hadd,
    Set.mem_symmDiff]
  tauto

/-- **Sources of the folded pair.** For `k ≤ m` with `m = 0` on the reflected left bonds and
`k = 0` off the left bonds, `A ⊆ L` and `B ⊆ L`: the current `(m - k) + k ∘ σ` has sources
`A Δ (B ∪ θ B)` iff `∂m = A` and `∂k ∩ L = B`. -/
theorem bubbleReflSwitch_sources_pair_iff (hRS : BubbleRS Vs E θ L H) (m k : E → ℕ)
    (hk : k ≤ m) (hm : ∀ e, bubbleReflBond E θ e ∈ bubbleReflLeftBonds E L → m e = 0)
    (hk0 : ∀ e, e ∉ bubbleReflLeftBonds E L → k e = 0) (A : Finset V) (hA : A ⊆ L)
    (B : Set V) (hB : B ⊆ (L : Set V)) :
    currentSources E (m - k + k ∘ bubbleReflBond E θ) = symmDiff (A : Set V) (B ∪ θ '' B) ↔
      currentSources E m = (A : Set V) ∧ ∀ u ∈ L, (u ∈ currentSources E k ↔ u ∈ B) := by
  have hθ : ∀ u ∈ L, θ u ∉ currentSources E m ∧ θ u ∉ currentSources E k := by
    intro u hu
    have hmem : ∀ e : E, θ u ∈ (e : Sym2 V) → bubbleReflBond E θ e ∈ bubbleReflLeftBonds E L :=
      fun e he ↦ ⟨u, by rwa [mem_bubbleReflBond hRS], hu⟩
    refine ⟨bubble_notMem_currentSources_of_eq_zero E m _ fun e he ↦ hm e (hmem e he),
      bubble_notMem_currentSources_of_eq_zero E k _ fun e he ↦ hk0 e fun h ↦ ?_⟩
    exact bubbleReflBond_notMem_leftBonds hRS e h (hmem e he)
  have hout : ∀ (n : E → ℕ) (v : V), v ∉ Vs → v ∉ currentSources E n := fun n v hv ↦
    bubble_notMem_currentSources_of_eq_zero E n v fun e he ↦
      absurd ((hRS.valid e e.2).2 v he) hv
  have hLθ : ∀ u ∈ L, ∀ w ∈ L, u ≠ θ w := fun u hu w hw ↦ bubbleRS_ne_image hRS hu hw
  have hmemT : ∀ v, v ∈ symmDiff (A : Set V) (B ∪ θ '' B) ↔
      ¬ (v ∈ A ↔ (v ∈ B ∨ v ∈ θ '' B)) := by
    intro v
    rw [Set.mem_symmDiff, Set.mem_union, Finset.mem_coe]
    tauto
  have hcase : ∀ v, v ∈ L ∨ v ∈ H ∨ (∃ u ∈ L, θ u = v) ∨ v ∉ Vs := by
    intro v
    by_cases hv : v ∈ Vs
    · rw [hRS.verts] at hv
      simp only [Finset.mem_union, Finset.mem_image] at hv
      rcases hv with (hv | hv) | hv
      · exact Or.inl hv
      · exact Or.inr (Or.inl hv)
      · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr hv))
  have hHL : ∀ v ∈ H, v ∉ L := fun v hv hvL ↦ Finset.disjoint_left.1 hRS.disjoint_plane hvL hv
  have hHθ : ∀ v ∈ H, ∀ w ∈ L, θ w ≠ v := fun v hv w hw h ↦
    Finset.disjoint_left.1 (bubbleRS_disjoint_plane_image hRS) hv
      (h ▸ Finset.mem_image_of_mem θ hw)
  constructor
  · intro h
    have hv : ∀ v, ((v ∈ currentSources E m ↔ v ∈ currentSources E k) ↔
        θ v ∈ currentSources E k) ↔ ¬ (v ∈ A ↔ (v ∈ B ∨ v ∈ θ '' B)) := fun v ↦ by
      rw [← bubbleReflSwitch_mem_sources_pair hRS m k hk v, h, hmemT]
    have hkL : ∀ u ∈ L, (u ∈ currentSources E k ↔ u ∈ B) := by
      intro u hu
      have h1 := hv (θ u)
      rw [hRS.invol u] at h1
      have h2 := hθ u hu
      have h3 : θ u ∉ A := fun h' ↦ hLθ _ (hA h') u hu rfl
      have h4 : θ u ∉ B := fun h' ↦ hLθ _ (hB h') u hu rfl
      have h5 : (θ u ∈ θ '' B) ↔ u ∈ B :=
        ⟨fun ⟨b, hb, hbu⟩ ↦ hRS.invol.injective hbu ▸ hb, fun h' ↦ ⟨u, h', rfl⟩⟩
      tauto
    refine ⟨?_, hkL⟩
    ext v
    rw [Finset.mem_coe]
    rcases hcase v with hvL | hvH | ⟨u, hu, rfl⟩ | hvV
    · have h1 := hv v
      have h2 := hkL v hvL
      have h3 := (hθ v hvL).2
      have h4 : ¬ v ∈ θ '' B := fun ⟨b, hb, hbv⟩ ↦ hLθ v hvL b (hB hb) hbv.symm
      tauto
    · have h1 := hv v
      rw [hRS.fixed v hvH] at h1
      have h2 : v ∉ A := fun h' ↦ hHL v hvH (hA h')
      have h3 : v ∉ B := fun h' ↦ hHL v hvH (hB h')
      have h4 : ¬ v ∈ θ '' B := fun ⟨b, hb, hbv⟩ ↦ hHθ v hvH b (hB hb) hbv
      tauto
    · have h2 := (hθ u hu).1
      have h3 : θ u ∉ A := fun h' ↦ hLθ _ (hA h') u hu rfl
      tauto
    · have h2 := hout m v hvV
      have h3 : v ∉ A := fun h' ↦ hvV (bubbleRS_left_subset hRS (hA h'))
      tauto
  · rintro ⟨hmA, hkL⟩
    ext v
    rw [bubbleReflSwitch_mem_sources_pair hRS m k hk v, hmemT, hmA, Finset.mem_coe]
    rcases hcase v with hvL | hvH | ⟨u, hu, rfl⟩ | hvV
    · have h2 := hkL v hvL
      have h3 := (hθ v hvL).2
      have h4 : ¬ v ∈ θ '' B := fun ⟨b, hb, hbv⟩ ↦ hLθ v hvL b (hB hb) hbv.symm
      tauto
    · rw [hRS.fixed v hvH]
      have h2 : v ∉ A := fun h' ↦ hHL v hvH (hA h')
      have h3 : v ∉ B := fun h' ↦ hHL v hvH (hB h')
      have h4 : ¬ v ∈ θ '' B := fun ⟨b, hb, hbv⟩ ↦ hHθ v hvH b (hB hb) hbv
      tauto
    · rw [hRS.invol u]
      have h2 := hθ u hu
      have h3 : θ u ∉ A := fun h' ↦ hLθ _ (hA h') u hu rfl
      have h4 : θ u ∉ B := fun h' ↦ hLθ _ (hB h') u hu rfl
      have h5 : (θ u ∈ θ '' B) ↔ u ∈ B :=
        ⟨fun ⟨b, hb, hbu⟩ ↦ hRS.invol.injective hbu ▸ hb, fun h' ↦ ⟨u, h', rfl⟩⟩
      have h6 := hkL u hu
      tauto
    · have h2 := hout k v hvV
      have h3 : v ∉ A := fun h' ↦ hvV (bubbleRS_left_subset hRS (hA h'))
      have h4 : v ∉ B := fun h' ↦ hvV (bubbleRS_left_subset hRS (hB h'))
      have h5 : ¬ v ∈ θ '' B := fun ⟨b, hb, hbv⟩ ↦
        hvV (hbv ▸ bubbleRS_map_verts hRS (bubbleRS_left_subset hRS (hB hb)))
      have h6 : θ v ∉ currentSources E k := hout k _ fun h' ↦
        hvV (by simpa [hRS.invol v] using bubbleRS_map_verts hRS h')
      have h7 : v ∉ currentSources E m := by
        rw [hmA]
        exact h3
      tauto


open Classical in
/-- **Folded expansion of a current sum.** For `A ⊆ L`, `B ⊆ L` and `x`, the current sum
`Z^{A Δ (B ∪ θ B)}[x ↔ H]` is a sum over the folded currents `m` (vanishing on the reflected
left bonds, with sources `A`, connecting `x` to the plane through left bonds) of `w(m)` times
`2^{Σ (m_e - 1)}` times the number of subsets of the left support of `m` whose sources in `L`
are exactly `B`. -/
theorem bubbleReflSwitch_currentSum_eq_tsum (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β)
    (A : Finset V) (hA : A ⊆ L) (B : Set V) (hB : B ⊆ (L : Set V)) (x : V) :
    bubbleCurrentSum E (fun _ ↦ β) (symmDiff (A : Set V) (B ∪ θ '' B))
        (fun n ↦ bubbleConnH E θ L H n x) =
      ∑' m : E → ℕ,
        if (∀ e, bubbleReflBond E θ e ∈ bubbleReflLeftBonds E L → m e = 0) ∧
            (currentSources E m = (A : Set V) ∧ ∃ h ∈ H,
              (currentGraph E ((bubbleReflLeftBonds E L).indicator m)).Reachable x h) then
          currentWeight E (fun _ ↦ β) m *
            ((2 ^ (∑ e, ((bubbleReflLeftBonds E L).indicator m e - 1)) *
              #{K ∈ (univ.filter fun e : E ↦
                  0 < (bubbleReflLeftBonds E L).indicator m e).powerset |
                ∀ u ∈ L, (u ∈ currentSources E (indCurrent E K) ↔ u ∈ B)} : ℕ) : ℝ)
        else 0 := by
  have hJ : ∀ e ∈ E, (0 : ℝ) ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  unfold bubbleCurrentSum
  rw [bubbleReflSwitch_tsum_reindex E (bubbleReflBond E θ) (bubbleReflBond_involutive hRS)
    (bubbleReflLeftBonds E L) (bubbleReflBond_notMem_leftBonds hRS) _
    (summable_bubbleCurrentSum E _ hJ _ _)]
  refine tsum_congr fun m ↦ ?_
  by_cases hR : ∀ e, bubbleReflBond E θ e ∈ bubbleReflLeftBonds E L → m e = 0
  swap
  · rw [ite_eq_right fun h ↦ hR h.1]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hR h.1
  have hterm : ∀ k ∈ Fintype.piFinset fun e : E ↦ range (m e + 1),
      (if (∀ e, bubbleReflBond E θ e ∈ bubbleReflLeftBonds E L → m e = 0) ∧
          (∀ e, e ∉ bubbleReflLeftBonds E L → k e = 0) then
        Set.indicator {n : E → ℕ | currentSources E n = symmDiff (A : Set V) (B ∪ θ '' B) ∧
          bubbleConnH E θ L H n x} (currentWeight E fun _ ↦ β)
          (m - k + k ∘ bubbleReflBond E θ) else 0) =
      if (currentSources E m = (A : Set V) ∧ ∃ h ∈ H,
          (currentGraph E ((bubbleReflLeftBonds E L).indicator m)).Reachable x h) ∧
          ((∀ e, e ∉ bubbleReflLeftBonds E L → k e = 0) ∧
            ∀ u ∈ L, (u ∈ currentSources E (indCurrent E (univ.filter fun e ↦ Odd (k e))) ↔
              u ∈ B)) then
        currentWeight E (fun _ ↦ β) m * ((∏ e, (m e).choose (k e) : ℕ) : ℝ) else 0 := by
    intro k hk
    have hle : k ≤ m := le_of_mem_piFinset_range hk
    by_cases hk0 : ∀ e, e ∉ bubbleReflLeftBonds E L → k e = 0
    · rw [ite_eq_left ⟨hR, hk0⟩, Set.indicator_apply,
        bubbleReflSwitch_currentWeight_pair hRS β m k hle hR hk0]
      refine if_congr ?_ rfl rfl
      rw [Set.mem_ofPred_eq, bubbleReflSwitch_sources_pair_iff hRS m k hle hR hk0 A hA B hB,
        bubbleConnH, bubbleReflSwitch_foldGraph_pair hRS m k hle hR hk0,
        ← currentSources_eq_indCurrent]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h3⟩, hk0, h2⟩
      · rintro ⟨⟨h1, h3⟩, -, h2⟩
        exact ⟨⟨h1, h2⟩, h3⟩
    · rw [ite_eq_right fun h ↦ hk0 h.2, ite_eq_right fun h ↦ hk0 h.2.1]
  rw [Finset.sum_congr rfl hterm]
  by_cases hc : currentSources E m = (A : Set V) ∧ ∃ h ∈ H,
      (currentGraph E ((bubbleReflLeftBonds E L).indicator m)).Reachable x h
  · rw [ite_eq_left ⟨hR, hc⟩, ← bubbleReflSwitch_sum_choose_left, Nat.cast_sum, Finset.mul_sum,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ if_congr (and_iff_right hc) rfl rfl
  · rw [ite_eq_right fun h ↦ hc h.2]
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ hc h.1

end Ising3D
