import Ising.Shared.Lattice.CurrentResponse.Channels
import Ising.Shared.Lattice.CurrentResponse.TorusGeom

/-!
# Random-current responses: positivity of the crossing channel (stage U7, (P7), (P8))

* `curResp_crossing_lower` (locked, (P7)): on any finite graph, two vertex-disjoint paths
  `p : v₀ → v₂` and `p' : v₁ → v₃` with vertex set `W` give
  `Y = chan(02|13) ≥ (Π_p J)(Π_{p'} J) (Z_∅(E_W)/Z_∅(E))²`, where `E_W` is the set of bonds
  not touching `W`, together with `Z_∅(E) ≤ exp(Σ_{bonds touching W} J) Z_∅(E_W)`.
  Proof: restrict the double-current sum to the pairs `(1_{p ∪ p'} + r₁, r₂)` with `r₁, r₂`
  sourceless currents on `E_W` (`Summable.tsum_le_tsum_of_inj`). In their trace the vertices
  of `p` are joined only through bonds of `p`, so `v₀ ↮ v₁`. The comparison of partition
  functions is a comparison of spin sums.
* `curResp_torus_crossing` (locked, (P8)): on the torus `(ℤ/L)³`, `L ≥ 5`, with one plaquette
  removed, `Y ≥ K⁸ e^{-120K}` and the crossing defect is at least `2K⁸ e^{-120K}`.
-/

open Filter Topology Finset

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-! ### Currents along lists of bonds -/

/-- The current counting the occurrences of each bond in a duplicate-free list of bonds of `E`
has weight `Π_{e ∈ l} J_e`. -/
theorem curResp_currentWeight_list (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (l : List (Sym2 V))
    (hl : l.Nodup) (hlE : ∀ e ∈ l, e ∈ E) :
    currentWeight E J (fun e : E ↦ l.count (e : Sym2 V)) = (l.map J).prod := by
  classical
  unfold currentWeight
  have h : ∀ e : E, J e ^ l.count (e : Sym2 V) / ((l.count (e : Sym2 V)).factorial : ℝ) =
      if (e : Sym2 V) ∈ l then J e else 1 := by
    intro e
    by_cases he : (e : Sym2 V) ∈ l
    · rw [List.count_eq_one_of_mem hl he]
      simp [he]
    · rw [List.count_eq_zero_of_not_mem he]
      simp [he]
  rw [Finset.prod_congr rfl fun e _ ↦ h e,
    Finset.prod_coe_sort E fun e ↦ if e ∈ l then J e else 1, Finset.prod_ite,
    Finset.prod_const_one, mul_one]
  have hfil : E.filter (fun e ↦ e ∈ l) = l.toFinset := by
    ext e
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlE e h, h⟩⟩
  rw [hfil, List.prod_toFinset _ hl]

omit [DecidableEq V] in
/-- The traced graph is monotone in the current. -/
theorem curResp_currentGraph_mono (E : Finset (Sym2 V)) {n n' : E → ℕ} (h : n ≤ n') :
    currentGraph E n ≤ currentGraph E n' := by
  intro x y hxy
  rw [currentGraph, SimpleGraph.fromEdgeSet_adj] at hxy ⊢
  obtain ⟨⟨he, hpos⟩, hne⟩ := hxy
  exact ⟨⟨he, lt_of_lt_of_le hpos (h _)⟩, hne⟩

omit [DecidableEq V] in
/-- A set of vertices closed under adjacency contains everything reachable from it. -/
theorem curResp_mem_of_reachable (G : SimpleGraph V) (S : V → Prop)
    (hS : ∀ x y, S x → G.Adj x y → S y) {u w : V} (h : G.Reachable u w) (hu : S u) : S w := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hS _ _ hu hadj)

/-- Restriction of currents is additive. -/
theorem curResp_restrict_add (E E' : Finset (Sym2 V)) (n₁ n₂ : E → ℕ) :
    bubbleRestrict E E' (n₁ + n₂) = bubbleRestrict E E' n₁ + bubbleRestrict E E' n₂ := by
  funext e
  simp only [bubbleRestrict, bubbleVal, Pi.add_apply]
  split_ifs <;> simp

/-! ### The lower bound on general graphs -/

open Classical in
/-- **Positive crossing channel, general graphs (P7).** If `p : v₀ → v₂` and `p' : v₁ → v₃` are
vertex-disjoint paths of the graph of `E`, with `W` their vertex set and `E_W` the bonds not
touching `W`, then `chan(02|13) ≥ (Π_{p} J)(Π_{p'} J) (Z_∅(E_W)/Z_∅(E))²` and
`Z_∅(E) ≤ exp(Σ_{bonds touching W} J) Z_∅(E_W)`. -/
theorem curResp_crossing_lower (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 ≤ J e) (v : Fin 4 → V)
    (hv : Function.Injective v)
    (p : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Walk (v 0) (v 2))
    (p' : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Walk (v 1) (v 3))
    (hp : p.IsPath) (hp' : p'.IsPath) (hdisj : List.Disjoint p.support p'.support) :
    (p.edges.map J).prod * (p'.edges.map J).prod *
        (currentSum (E.filter fun e ↦ ∀ x ∈ e, x ∉ p.support ∧ x ∉ p'.support) J ∅ /
          currentSum E J ∅) ^ 2 ≤
        curResp_chan E J v (curResp_split (v 0) (v 2) (v 1) (v 3)) ∧
      currentSum E J ∅ ≤
        Real.exp (∑ e ∈ E.filter (fun e ↦ ∃ x ∈ e, x ∈ p.support ∨ x ∈ p'.support), J e) *
          currentSum (E.filter fun e ↦ ∀ x ∈ e, x ∉ p.support ∧ x ∉ p'.support) J ∅ := by
  set EW := E.filter fun e ↦ ∀ x ∈ e, x ∉ p.support ∧ x ∉ p'.support with hEW
  have hEWsub : EW ⊆ E := Finset.filter_subset _ _
  have hJW : ∀ e ∈ EW, 0 ≤ J e := fun e h ↦ hJ e (hEWsub h)
  have hne : ∀ i j : Fin 4, i ≠ j → v i ≠ v j := fun i j hij h ↦ hij (hv h)
  -- bonds of walks of the graph of `E`
  have hwalkE : ∀ {x y : V} (q : (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).Walk x y),
      ∀ e ∈ q.edges, e ∈ E ∧ ¬ e.IsDiag := by
    intro x y q e he
    have h := q.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at h
    exact ⟨h.1, h.2⟩
  constructor
  · -- the path current
    set l := p.edges ++ p'.edges with hl_def
    have hedisj : List.Disjoint p.edges p'.edges := by
      intro e he he'
      induction e using Sym2.ind with
      | _ x y =>
      exact hdisj (p.fst_mem_support_of_mem_edges he) (p'.fst_mem_support_of_mem_edges he')
    have hl : l.Nodup := List.Nodup.append
      (SimpleGraph.Walk.edges_nodup_of_support_nodup hp.support_nodup)
      (SimpleGraph.Walk.edges_nodup_of_support_nodup hp'.support_nodup) hedisj
    have hlE : ∀ e ∈ l, e ∈ E := by
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact (hwalkE p e he).1
      · exact (hwalkE p' e he).1
    set m : E → ℕ := fun e ↦ l.count (e : Sym2 V) with hm_def
    have hwm : currentWeight E J m = (p.edges.map J).prod * (p'.edges.map J).prod := by
      rw [hm_def, curResp_currentWeight_list E J l hl hlE, hl_def, List.map_append,
        List.prod_append]
    -- the path current traces both paths
    have hpm : ∀ e ∈ p.edges, e ∈ (currentGraph E m).edgeSet := by
      intro e he
      obtain ⟨heE, hd⟩ := hwalkE p e he
      have hpos : 0 < m ⟨e, heE⟩ := List.count_pos_iff.2 (List.mem_append_left _ he)
      exact curResp_mem_edgeSet_of_pos E m ⟨e, heE⟩ hd hpos
    have hpm' : ∀ e ∈ p'.edges, e ∈ (currentGraph E m).edgeSet := by
      intro e he
      obtain ⟨heE, hd⟩ := hwalkE p' e he
      have hpos : 0 < m ⟨e, heE⟩ := List.count_pos_iff.2 (List.mem_append_right _ he)
      exact curResp_mem_edgeSet_of_pos E m ⟨e, heE⟩ hd hpos
    -- its sources
    have hsm : currentSources E m = {v 0, v 1, v 2, v 3} := by
      have hsplit : m = (fun e : E ↦ (p.transfer _ hpm).edges.count (e : Sym2 V)) +
          fun e : E ↦ (p'.transfer _ hpm').edges.count (e : Sym2 V) := by
        funext e
        simp only [hm_def, hl_def, List.count_append, Pi.add_apply,
          SimpleGraph.Walk.edges_transfer]
      rw [hsplit, currentSources_add, currentSources_walk, currentSources_walk]
      simp only [hne 0 2 (by decide), hne 1 3 (by decide), ↓reduceIte]
      exact (curResp_pair_symmDiff v hv).2.2
    -- the path current vanishes on `E_W`
    have hm0 : ∀ e : E, (e : Sym2 V) ∈ EW → m e = 0 := by
      intro e he
      rw [hEW, Finset.mem_filter] at he
      refine List.count_eq_zero_of_not_mem fun hmem ↦ ?_
      obtain ⟨e, heE⟩ := e
      induction e using Sym2.ind with
      | _ x y =>
      rcases List.mem_append.1 hmem with h | h
      · exact (he.2 x (Sym2.mem_mk_left x y)).1 (p.fst_mem_support_of_mem_edges h)
      · exact (he.2 x (Sym2.mem_mk_left x y)).2 (p'.fst_mem_support_of_mem_edges h)
    have hrm : bubbleRestrict E EW m = 0 := by
      funext e
      simp only [bubbleRestrict, bubbleVal_of_mem E m (hEWsub e.2), Pi.zero_apply]
      exact hm0 _ e.2
    -- weights of the chosen pairs
    have hw : ∀ r : EW → ℕ, currentWeight E J (m + bubbleRestrict EW E r) =
        currentWeight E J m * currentWeight EW J r := by
      intro r
      rw [bubble_currentWeight_restrict E EW hEWsub, bubble_currentWeight_restrict E EW hEWsub J m,
        curResp_restrict_add, curResp_restrict_add, hrm, curResp_restrict_ext EW E hEWsub,
        curResp_restrict_ext_sdiff, zero_add, add_zero]
      have h0 : currentWeight EW J 0 = 1 := by simp [currentWeight]
      rw [h0]
      ring
    -- the trace of a chosen pair is in the channel `02|13`
    have hsplit : ∀ r₁ r₂ : EW → ℕ, curResp_split (v 0) (v 2) (v 1) (v 3)
        (currentGraph E (m + bubbleRestrict EW E r₁ + bubbleRestrict EW E r₂)) := by
      intro r₁ r₂
      set T := m + bubbleRestrict EW E r₁ + bubbleRestrict EW E r₂ with hT
      have hmT : m ≤ T := fun e ↦ by simp only [hT, Pi.add_apply]; omega
      have hle := curResp_currentGraph_mono E hmT
      refine ⟨((p.transfer _ hpm).reachable).mono hle,
        ((p'.transfer _ hpm').reachable).mono hle, fun h01 ↦ ?_⟩
      have hclosed : ∀ x y, x ∈ p.support → (currentGraph E T).Adj x y → y ∈ p.support := by
        intro x y hx hadj
        rw [currentGraph, SimpleGraph.fromEdgeSet_adj] at hadj
        obtain ⟨⟨heE, hpos⟩, -⟩ := hadj
        simp only [hT, Pi.add_apply] at hpos
        have hnotW : s(x, y) ∉ EW := by
          intro hW
          rw [hEW, Finset.mem_filter] at hW
          exact (hW.2 x (Sym2.mem_mk_left x y)).1 hx
        have hb1 : bubbleRestrict EW E r₁ ⟨s(x, y), heE⟩ = 0 := bubbleVal_of_notMem EW r₁ hnotW
        have hb2 : bubbleRestrict EW E r₂ ⟨s(x, y), heE⟩ = 0 := bubbleVal_of_notMem EW r₂ hnotW
        rw [hb1, hb2] at hpos
        have hmem : s(x, y) ∈ l := List.count_pos_iff.1 (by simpa [hm_def] using hpos)
        rcases List.mem_append.1 hmem with h | h
        · exact p.snd_mem_support_of_mem_edges h
        · exact absurd (p'.fst_mem_support_of_mem_edges h) (hdisj hx)
      have h1 := curResp_mem_of_reachable _ (· ∈ p.support) hclosed h01 p.start_mem_support
      exact hdisj h1 p'.start_mem_support
    -- the injection
    set ι : (EW → ℕ) × (EW → ℕ) → (E → ℕ) × (E → ℕ) :=
      fun r ↦ (m + bubbleRestrict EW E r.1, bubbleRestrict EW E r.2) with hι_def
    have hι : Function.Injective ι := by
      intro r r' h
      simp only [hι_def, Prod.mk.injEq] at h
      exact Prod.ext (curResp_ext_injective EW E hEWsub (add_left_cancel h.1))
        (curResp_ext_injective EW E hEWsub h.2)
    set Φ := Set.indicator {q : (E → ℕ) × (E → ℕ) | currentSources E q.1 =
        {v 0, v 1, v 2, v 3} ∧ currentSources E q.2 = ∅ ∧
          curResp_split (v 0) (v 2) (v 1) (v 3) (currentGraph E (q.1 + q.2))}
      (fun q ↦ currentWeight E J q.1 * currentWeight E J q.2) with hΦ
    set Ψ := Set.indicator {r : (EW → ℕ) × (EW → ℕ) | currentSources EW r.1 = ∅ ∧
        currentSources EW r.2 = ∅ ∧ True}
      (fun r ↦ currentWeight EW J r.1 * currentWeight EW J r.2) with hΨ
    have hΦ0 : ∀ q, 0 ≤ Φ q := fun q ↦ Set.indicator_nonneg (fun q _ ↦
      mul_nonneg (currentWeight_nonneg E J hJ q.1) (currentWeight_nonneg E J hJ q.2)) q
    have hpt : ∀ r, (p.edges.map J).prod * (p'.edges.map J).prod * Ψ r ≤ Φ (ι r) := by
      intro r
      by_cases hr : r ∈ {r : (EW → ℕ) × (EW → ℕ) | currentSources EW r.1 = ∅ ∧
          currentSources EW r.2 = ∅ ∧ True}
      · have hmem : ι r ∈ {q : (E → ℕ) × (E → ℕ) | currentSources E q.1 =
            {v 0, v 1, v 2, v 3} ∧ currentSources E q.2 = ∅ ∧
              curResp_split (v 0) (v 2) (v 1) (v 3) (currentGraph E (q.1 + q.2))} := by
          refine ⟨?_, ?_, ?_⟩
          · change currentSources E (m + bubbleRestrict EW E r.1) = _
            rw [currentSources_add, curResp_currentSources_ext EW E hEWsub, hr.1, hsm]
            simp
          · change currentSources E (bubbleRestrict EW E r.2) = _
            rw [curResp_currentSources_ext EW E hEWsub, hr.2.1]
          · change curResp_split _ _ _ _
              (currentGraph E (m + bubbleRestrict EW E r.1 + bubbleRestrict EW E r.2))
            exact hsplit r.1 r.2
        rw [hΨ, hΦ, Set.indicator_of_mem hr, Set.indicator_of_mem hmem]
        change _ ≤ currentWeight E J (m + bubbleRestrict EW E r.1) *
          currentWeight E J (bubbleRestrict EW E r.2)
        rw [hw, curResp_currentWeight_ext EW E hEWsub, hwm]
        apply le_of_eq
        ring
      · rw [hΨ, Set.indicator_of_notMem hr, mul_zero]
        exact hΦ0 _
    have hsumΨ : Summable Ψ := summable_doubleCurrent EW J hJW _
    have hsumΦ : Summable Φ := summable_doubleCurrent E J hJ _
    have hineq := Summable.tsum_le_tsum_of_inj ι hι (fun q _ ↦ hΦ0 q) hpt
      (hsumΨ.mul_left _) hsumΦ
    rw [tsum_mul_left] at hineq
    have hWΨ : ∑' r, Ψ r = currentSum EW J ∅ ^ 2 := by
      have h := doubleCurrentWeight_true EW J hJW ∅ ∅
      rw [sq, ← h]
      rfl
    have hWΦ : ∑' q, Φ q =
        doubleCurrentWeight E J {v 0, v 1, v 2, v 3} ∅ (curResp_split (v 0) (v 2) (v 1) (v 3)) :=
      rfl
    rw [hWΨ, hWΦ] at hineq
    unfold curResp_chan
    have hZ := currentSum_empty_pos E J hJ
    rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    exact hineq
  · -- comparison of the partition functions through spin sums
    set Vs : Finset V := E.biUnion Sym2.toFinset with hVs
    have hVE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs := fun e he ↦
      ⟨hE e he, fun v hv ↦ Finset.mem_biUnion.2 ⟨e, he, Sym2.mem_toFinset.2 hv⟩⟩
    have hVW : ∀ e ∈ EW, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs := fun e he ↦ hVE e (hEWsub he)
    have h1 := curResp_sum_spin_exp_eq Vs E J hVE ∅ (Finset.empty_subset _)
    have h2 := curResp_sum_spin_exp_eq Vs EW J hVW ∅ (Finset.empty_subset _)
    simp only [Finset.prod_empty, one_mul, Finset.coe_empty] at h1 h2
    have hT : E.filter (fun e ↦ ¬ ∀ x ∈ e, x ∉ p.support ∧ x ∉ p'.support) =
        E.filter (fun e ↦ ∃ x ∈ e, x ∈ p.support ∨ x ∈ p'.support) := by
      ext e
      simp only [Finset.mem_filter, not_forall, not_and_or, not_not]
      constructor
      · rintro ⟨he, x, hx, h⟩
        exact ⟨he, x, hx, h⟩
      · rintro ⟨he, x, hx, h⟩
        exact ⟨he, x, hx, h⟩
    have hle : ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ E, J e * pairSpin S e) ≤
        Real.exp (∑ e ∈ E.filter (fun e ↦ ∃ x ∈ e, x ∈ p.support ∨ x ∈ p'.support), J e) *
          ∑ S ∈ Vs.powerset, Real.exp (∑ e ∈ EW, J e * pairSpin S e) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ ↦ ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [← Finset.sum_filter_add_sum_filter_not E
        (fun e ↦ ∀ x ∈ e, x ∉ p.support ∧ x ∉ p'.support), hT, ← hEW, add_comm]
      refine add_le_add (Finset.sum_le_sum fun e he ↦ ?_) le_rfl
      have hσ : pairSpin S e ≤ 1 := (le_abs_self _).trans (abs_pairSpin S e).le
      exact mul_le_of_le_one_right (hJ e (Finset.mem_filter.1 he).1) hσ
    rw [h1, h2] at hle
    have h2n : (0 : ℝ) < 2 ^ Vs.card := by positivity
    nlinarith

/-! ### The holed torus -/

/-- The bonds of the holed torus are non-diagonal (their ends lie trivially in `univ`). -/
theorem curResp_torus_valid (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    ∀ e ∈ curResp_holedTorus L, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ (Finset.univ : Finset (InfraSite L)) :=
  fun e he ↦ infraEdges_valid L hL e (Finset.mem_sdiff.1 he).1

/-- The four corners of the elementary plaquette are distinct for `L ≥ 2`. -/
theorem curResp_corner_injective (L : ℕ) (hL : 2 ≤ L) : Function.Injective (curResp_corner L) := by
  have h10 : (1 : ZMod L) ≠ 0 := infra_one_ne_zero hL
  intro i j hij
  have h0 := congrFun hij 0
  have h1 := congrFun hij 1
  fin_cases i <;> fin_cases j <;>
    simp_all [curResp_corner_eq_zero, curResp_corner_eq_one, curResp_corner_eq_two,
      curResp_corner_eq_three]

/-- **Uniform positive crossing on cubic exteriors (P8).** On the torus `(ℤ/L)³`, `L ≥ 5`, with
one plaquette removed and coupling `K > 0`: `Y = chan(02|13) ≥ K⁸ e^{-120K}`, so the crossing
defect `c₀₁₂₃ - c₀₁c₂₃ - c₀₃c₁₂ + c₀₂c₁₃ ≥ 2K⁸ e^{-120K} > 0`, uniformly in `L`. -/
theorem curResp_torus_crossing (L : ℕ) [NeZero L] (hL : 5 ≤ L) {K : ℝ} (hK : 0 < K) :
    K ^ 8 * Real.exp (-(120 * K)) ≤
        curResp_chan (curResp_holedTorus L) (fun _ ↦ K) (curResp_corner L)
          (curResp_split (curResp_corner L 0) (curResp_corner L 2) (curResp_corner L 1)
            (curResp_corner L 3)) ∧
      2 * K ^ 8 * Real.exp (-(120 * K)) ≤
        curResp_corr Finset.univ (curResp_holedTorus L) (fun _ ↦ K)
            {curResp_corner L 0, curResp_corner L 1, curResp_corner L 2, curResp_corner L 3} -
          curResp_corr Finset.univ (curResp_holedTorus L) (fun _ ↦ K)
              {curResp_corner L 0, curResp_corner L 1} *
            curResp_corr Finset.univ (curResp_holedTorus L) (fun _ ↦ K)
              {curResp_corner L 2, curResp_corner L 3} -
          curResp_corr Finset.univ (curResp_holedTorus L) (fun _ ↦ K)
              {curResp_corner L 0, curResp_corner L 3} *
            curResp_corr Finset.univ (curResp_holedTorus L) (fun _ ↦ K)
              {curResp_corner L 1, curResp_corner L 2} +
          curResp_corr Finset.univ (curResp_holedTorus L) (fun _ ↦ K)
              {curResp_corner L 0, curResp_corner L 2} *
            curResp_corr Finset.univ (curResp_holedTorus L) (fun _ ↦ K)
              {curResp_corner L 1, curResp_corner L 3} := by
  have hval := curResp_torus_valid L (by omega)
  have hE' : ∀ e ∈ curResp_holedTorus L, ¬ e.IsDiag := fun e h ↦ (hval e h).1
  have hJ : ∀ e ∈ curResp_holedTorus L, 0 ≤ (fun _ ↦ K) e := fun _ _ ↦ hK.le
  have hinj := curResp_corner_injective L (by omega)
  obtain ⟨p, p', hp, hp', hdisj, hlen, hlen', hcard⟩ := curResp_torus_paths L hL
  obtain ⟨hlow, hZ⟩ := curResp_crossing_lower (curResp_holedTorus L) (fun _ ↦ K) hE' hJ
    (curResp_corner L) hinj p p' hp hp' hdisj
  have hprod : ∀ {x y : InfraSite L}
      (q : (SimpleGraph.fromEdgeSet (curResp_holedTorus L : Set _)).Walk x y),
      (q.edges.map fun _ ↦ K).prod = K ^ q.length := by
    intro x y q
    rw [List.map_const', List.prod_replicate, SimpleGraph.Walk.length_edges]
  rw [hprod p, hprod p', hlen, hlen'] at hlow
  rw [Finset.sum_const, nsmul_eq_mul] at hZ
  have hZE := currentSum_empty_pos (curResp_holedTorus L) (fun _ ↦ K) hJ
  have hexp : ∀ T : Finset (Sym2 (InfraSite L)), T.card ≤ 60 →
      Real.exp (↑T.card * K) ≤ Real.exp (60 * K) := fun T hT ↦ Real.exp_le_exp.2 (by
        have : (T.card : ℝ) ≤ 60 := by exact_mod_cast hT
        nlinarith)
  have hZ2 := hZ.trans (mul_le_mul_of_nonneg_right (hexp _
    ((curResp_card_touch_le L p p' _ Finset.sdiff_subset).trans
      (le_of_eq (by rw [hlen, hlen']))))
    (currentSum_nonneg _ _ (fun _ _ ↦ hK.le) _))
  -- `Z_∅(E_W) / Z_∅(E) ≥ e^{-60K}`
  have hkey : ∀ ZW ZE : ℝ, 0 < ZE → ZE ≤ Real.exp (60 * K) * ZW →
      Real.exp (-(60 * K)) ≤ ZW / ZE := by
    intro ZW ZE hZE' h1
    rw [le_div_iff₀ hZE']
    have h2 : Real.exp (-(60 * K)) * Real.exp (60 * K) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-(60 * K)) * ZE ≤ Real.exp (-(60 * K)) * (Real.exp (60 * K) * ZW) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = ZW := by rw [← mul_assoc, h2, one_mul]
  have hratio := hkey _ _ hZE hZ2
  have hY : K ^ 8 * Real.exp (-(120 * K)) ≤
      curResp_chan (curResp_holedTorus L) (fun _ ↦ K) (curResp_corner L)
        (curResp_split (curResp_corner L 0) (curResp_corner L 2) (curResp_corner L 1)
          (curResp_corner L 3)) := by
    refine le_trans ?_ hlow
    have hsq : Real.exp (-(120 * K)) = Real.exp (-(60 * K)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [hsq, show K ^ 4 * K ^ 4 = K ^ 8 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hratio 2)
      (by positivity)
  refine ⟨hY, ?_⟩
  obtain ⟨hdef, -⟩ := curResp_crossing_defect Finset.univ (curResp_holedTorus L) (fun _ ↦ K)
    hval hJ (curResp_corner L) hinj fun _ ↦ Finset.mem_univ _
  rw [hdef]
  linarith

end

end Ising3D
