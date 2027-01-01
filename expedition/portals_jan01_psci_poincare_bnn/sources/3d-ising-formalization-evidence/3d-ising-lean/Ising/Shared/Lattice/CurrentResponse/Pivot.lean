import Ising.Shared.Lattice.CurrentResponse.Spin
import Ising.Shared.Criticality.BoundaryConditions.Flip

/-!
# Random-current responses: covariances and the pivotal-edge formula (stages U2-U4)

For a bond `f = s(u, v)` of a finite graph with couplings `J ≥ 0`:

* `curResp_cov_eq` (locked, (6)): `⟨σ_{A Δ f}⟩ - ⟨σ_A⟩⟨σ_f⟩ = W^{A Δ f, ∅}[u ↮ v] / Z_∅²`.
* `curResp_oddPivotal_weight` (the fibre identity behind Lemmas 1 and 2 of the upstream text):
  `W^{A, ∅}[f is A-odd pivotal] = sinh J_f cosh J_f · W^{A Δ f, ∅}[u ↮ v]` for every `A`.
  Proof: split both currents at `f` as `n_i = r_i + k_i δ_f` with `r_i(f) = 0`. On the left the
  cut parity forces `k₁` odd and `k₂` even, and `(r₁, r₂)` runs exactly over the right-hand
  configurations; the `(k₁, k₂)`-series sums to `sinh J_f cosh J_f`
  (`tsum_eq_tsum_of_ne_zero_bij`).
* `curResp_cov_oddPivotal` (locked, (P14)), `curResp_cov_pivotal` (locked, (7)-(9)),
  `curResp_log_deriv` (locked, (9)), `curResp_homog_deriv` (locked, (10)).
-/

open Filter Topology Finset

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-! ### Graph facts -/

omit [DecidableEq V] in
/-- Splitting a walk at a bond `s(x, y)`: either the walk survives the deletion of the bond, or
its two ends are joined, after deletion, to the two ends of the bond. -/
theorem curResp_walk_split (G : SimpleGraph V) (x y : V) {a b : V} (w : G.Walk a b) :
    (G.deleteEdges {s(x, y)}).Reachable a b ∨
      ((G.deleteEdges {s(x, y)}).Reachable a x ∧ (G.deleteEdges {s(x, y)}).Reachable y b) ∨
      ((G.deleteEdges {s(x, y)}).Reachable a y ∧ (G.deleteEdges {s(x, y)}).Reachable x b) := by
  induction w with
  | nil => exact Or.inl SimpleGraph.Reachable.rfl
  | @cons a c b h w ih =>
    by_cases hac : s(a, c) = s(x, y)
    · rcases Sym2.eq_iff.1 hac with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1 h2
        rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, h1⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.rfl, h2⟩)
        · exact Or.inl h2
      · subst h1 h2
        rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, h1⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.rfl, h2⟩)
    · have hadj : (G.deleteEdges {s(x, y)}).Adj a c := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨h, by simpa using hac⟩
      rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hadj.reachable.trans h1)
      · exact Or.inr (Or.inl ⟨hadj.reachable.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hadj.reachable.trans h1, h2⟩)

open Classical in
/-- On a graph in which `a ↔ b`, a bond is pivotal for `a ↔ b` iff it is `{a, b}`-odd
pivotal. -/
theorem curResp_pivotal_iff_oddPivotal {a b : V} (hab : a ≠ b) (f : Sym2 V)
    (G : SimpleGraph V) (hG : G.Reachable a b) :
    curResp_pivotal a b f G ↔ curResp_oddPivotal {a, b} f G := by
  induction f using Sym2.ind with
  | _ x y =>
  unfold curResp_pivotal curResp_oddPivotal
  constructor
  · rintro ⟨hf, hnr⟩
    obtain ⟨w⟩ := hG
    rcases curResp_walk_split G x y w with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h hnr
    · refine ⟨hf, x, y, rfl, fun hxy ↦ hnr (h1.trans (hxy.trans h2)), ?_⟩
      have hb : ¬ (G.deleteEdges {s(x, y)}).Reachable x b := fun h ↦ hnr (h1.trans h)
      rw [Finset.filter_insert, Finset.filter_singleton]
      simp [h1.symm, hb]
    · refine ⟨hf, y, x, Sym2.eq_swap, fun hyx ↦ hnr (h1.trans (hyx.trans h2)), ?_⟩
      have hb : ¬ (G.deleteEdges {s(x, y)}).Reachable y b := fun h ↦ hnr (h1.trans h)
      rw [Finset.filter_insert, Finset.filter_singleton]
      simp [h1.symm, hb]
  · rintro ⟨hf, x', y', -, -, hodd⟩
    refine ⟨hf, fun hab' ↦ ?_⟩
    rw [Finset.filter_insert, Finset.filter_singleton] at hodd
    by_cases ha : (G.deleteEdges {s(x, y)}).Reachable x' a
    · have hb : (G.deleteEdges {s(x, y)}).Reachable x' b := ha.trans hab'
      simp [ha, hb, hab] at hodd
      exact (Nat.not_odd_iff_even.2 even_two) hodd
    · have hb : ¬ (G.deleteEdges {s(x, y)}).Reachable x' b := fun h ↦ ha (h.trans hab'.symm)
      simp [ha, hb] at hodd

/-- Parity of a filtered symmetric difference with a pair `{u, v}` such that `u` satisfies the
predicate and `v` does not. -/
theorem curResp_card_filter_symmDiff_pair (A : Finset V) (P : V → Prop) [DecidablePred P]
    {u v : V} (hu : P u) (hv : ¬ P v) :
    Even #{w ∈ symmDiff A {u, v} | P w} ↔ Odd #{w ∈ A | P w} := by
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  change Even ((symmDiff A {u, v}).filter P).card ↔ Odd (A.filter P).card
  have h1 : (symmDiff A {u, v}).filter P = symmDiff (A.filter P) {u} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hwu : w = u
    · subst hwu
      tauto
    · by_cases hwv : w = v
      · subst hwv
        tauto
      · tauto
  rw [h1]
  by_cases hA : u ∈ A.filter P
  · have h2 : symmDiff (A.filter P) {u} = (A.filter P).erase u := by
      ext w
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hwu : w = u
      · subst hwu
        tauto
      · tauto
    rw [h2, Finset.card_erase_of_mem hA]
    have hpos := Finset.card_pos.2 ⟨u, hA⟩
    rw [Nat.even_iff, Nat.odd_iff]
    omega
  · have h2 : symmDiff (A.filter P) {u} = insert u (A.filter P) := by
      ext w
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hwu : w = u
      · subst hwu
        tauto
      · tauto
    rw [h2, Finset.card_insert_of_notMem hA, Nat.even_add_one, Nat.not_even_iff_odd]

/-! ### Currents raised at one bond -/

omit [DecidableEq V] in
/-- The traced graph is monotone in the current: `G(r₂) ≤ G(r₁ + r₂)`. -/
theorem curResp_currentGraph_le_add (E : Finset (Sym2 V)) (r₁ r₂ : E → ℕ) :
    currentGraph E r₂ ≤ currentGraph E (r₁ + r₂) := by
  intro x y h
  rw [currentGraph, SimpleGraph.fromEdgeSet_adj] at h ⊢
  obtain ⟨⟨he, hpos⟩, hne⟩ := h
  exact ⟨⟨he, by simp only [Pi.add_apply]; omega⟩, hne⟩

/-- Raising a current that vanishes at `f = s(u, v)` at this bond and deleting `f` gives back
the traced graph of the current. -/
theorem curResp_deleteEdges_add_unit (E : Finset (Sym2 V)) {u v : V} (hf : s(u, v) ∈ E)
    (r : E → ℕ) (hr : r ⟨s(u, v), hf⟩ = 0) (k : ℕ) :
    (currentGraph E (r + k • adcsUnit E u v)).deleteEdges {s(u, v)} = currentGraph E r := by
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, currentGraph, SimpleGraph.fromEdgeSet_adj,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨he, hpos⟩, hne⟩, hxy⟩
    refine ⟨⟨he, ?_⟩, hne⟩
    rwa [Pi.add_apply, Pi.smul_apply, adcsUnit_of_ne E (Ne.symm hxy), smul_zero,
      add_zero] at hpos
  · rintro ⟨⟨he, hpos⟩, hne⟩
    have hxy : s(x, y) ≠ s(u, v) := by
      rintro h
      have h' : (⟨s(x, y), he⟩ : E) = ⟨s(u, v), hf⟩ := Subtype.ext h
      rw [h', hr] at hpos
      exact lt_irrefl 0 hpos
    refine ⟨⟨⟨he, ?_⟩, hne⟩, hxy⟩
    rwa [Pi.add_apply, Pi.smul_apply, adcsUnit_of_ne E (Ne.symm hxy), smul_zero, add_zero]

/-- Raising a current that vanishes at `f = s(u, v)` by `k` at this bond opens `f` iff
`k > 0`. -/
theorem curResp_mem_edgeSet_add_unit (E : Finset (Sym2 V)) {u v : V} (hf : s(u, v) ∈ E)
    (huv : u ≠ v) (r : E → ℕ) (hr : r ⟨s(u, v), hf⟩ = 0) (k : ℕ) :
    s(u, v) ∈ (currentGraph E (r + k • adcsUnit E u v)).edgeSet ↔ 0 < k := by
  rw [currentGraph, SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨⟨h, hpos⟩, -⟩
    rwa [adcsUnit_self E h, hr, mul_one, zero_add] at hpos
  · intro hk
    refine ⟨⟨hf, ?_⟩, huv⟩
    rwa [adcsUnit_self E hf, hr, mul_one, zero_add]

omit [DecidableEq V] in
/-- If `u ↮ v` in the traced graph of a current, the current vanishes on the bond
`s(u, v)`. -/
theorem curResp_eval_eq_zero_of_not_reachable (E : Finset (Sym2 V)) {u v : V}
    (hf : s(u, v) ∈ E) (r : E → ℕ) (h : ¬ (currentGraph E r).Reachable u v) :
    r ⟨s(u, v), hf⟩ = 0 := by
  by_contra hne
  have huv : u ≠ v := fun h' ↦ h (h' ▸ SimpleGraph.Reachable.refl u)
  refine h (SimpleGraph.Adj.reachable ?_)
  rw [currentGraph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨hf, Nat.pos_of_ne_zero hne⟩, huv⟩

/-- Every current is its value at `f = s(u, v)` times the unit current at `f` plus a current
vanishing at `f`. -/
theorem curResp_sub_add_unit (E : Finset (Sym2 V)) {u v : V} (hf : s(u, v) ∈ E)
    (m : E → ℕ) :
    (m - m ⟨s(u, v), hf⟩ • adcsUnit E u v) + m ⟨s(u, v), hf⟩ • adcsUnit E u v = m ∧
      (m - m ⟨s(u, v), hf⟩ • adcsUnit E u v) ⟨s(u, v), hf⟩ = 0 := by
  have hle : m ⟨s(u, v), hf⟩ • adcsUnit E u v ≤ m := by
    intro e
    by_cases hab : s(u, v) = (e : Sym2 V)
    · have hee : e = ⟨s(u, v), hf⟩ := Subtype.ext hab.symm
      subst hee
      simp only [Pi.smul_apply, smul_eq_mul, adcsUnit_self E hf, mul_one, le_refl]
    · simp only [Pi.smul_apply, smul_eq_mul, adcsUnit_of_ne E hab, mul_zero, zero_le]
  refine ⟨tsub_add_cancel_of_le hle, ?_⟩
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, adcsUnit_self E hf, mul_one, tsub_self]

/-! ### The fibre identity -/

open Classical in
/-- **Cut parity on one fibre.** For currents `r₁, r₂` vanishing at `f = s(u, v)` and
`k₁, k₂ ∈ ℕ`, the pair `(r₁ + k₁ δ_f, r₂ + k₂ δ_f)` has sources `(A, ∅)` and `f` is `A`-odd
pivotal in its trace iff `k₁` is odd, `k₂` is even, `(r₁, r₂)` has sources `(A Δ f, ∅)` and
`u ↮ v` in the trace of `r₁ + r₂`. -/
theorem curResp_oddPivotal_fibre_iff (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (A : Finset V) {u v : V} (hf : s(u, v) ∈ E) (r₁ r₂ : E → ℕ)
    (h₁ : r₁ ⟨s(u, v), hf⟩ = 0) (h₂ : r₂ ⟨s(u, v), hf⟩ = 0) (k₁ k₂ : ℕ) :
    (currentSources E (r₁ + k₁ • adcsUnit E u v) = ↑A ∧
      currentSources E (r₂ + k₂ • adcsUnit E u v) = ∅ ∧
      curResp_oddPivotal A s(u, v)
        (currentGraph E ((r₁ + k₁ • adcsUnit E u v) + (r₂ + k₂ • adcsUnit E u v)))) ↔
    (Odd k₁ ∧ Even k₂) ∧ (currentSources E r₁ = ↑(symmDiff A {u, v}) ∧
      currentSources E r₂ = ∅ ∧ ¬ (currentGraph E (r₁ + r₂)).Reachable u v) := by
  have huv : u ≠ v := fun h ↦ hE _ hf (Sym2.mk_isDiag_iff.2 h)
  have hsum : (r₁ + k₁ • adcsUnit E u v) + (r₂ + k₂ • adcsUnit E u v) =
      (r₁ + r₂) + (k₁ + k₂) • adcsUnit E u v := by
    rw [add_smul]
    abel
  have hr : (r₁ + r₂) ⟨s(u, v), hf⟩ = 0 := by simp [h₁, h₂]
  have hAset : (↑(symmDiff A {u, v}) : Set V) = symmDiff (↑A : Set V) {u, v} := by
    rw [Finset.coe_symmDiff, Finset.coe_pair]
  rw [hsum, adcs_currentSources_add_nsmul E hf, adcs_currentSources_add_nsmul E hf]
  unfold curResp_oddPivotal
  rw [curResp_deleteEdges_add_unit E hf _ hr, curResp_mem_edgeSet_add_unit E hf huv _ hr]
  constructor
  · rintro ⟨hs1, hs2, -, u', v', huv', hnr, hodd⟩
    have hnr' : ¬ (currentGraph E (r₁ + r₂)).Reachable u v := by
      rcases Sym2.eq_iff.1 huv' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        exact hnr
      · rw [h1, h2]
        exact fun h ↦ hnr h.symm
    have hk2 : Even k₂ := by
      by_contra hodd2
      rw [Nat.not_even_iff_odd] at hodd2
      simp only [hodd2, ↓reduceIte] at hs2
      have h2 : currentSources E r₂ = ↑({u, v} : Finset V) := by
        rw [Finset.coe_pair]
        exact symmDiff_eq_bot.1 hs2
      have hev := even_card_sources_reachable E hE r₂ {u, v} h2 u
      have hnr2 : ¬ (currentGraph E r₂).Reachable u v :=
        fun h ↦ hnr' (h.mono (curResp_currentGraph_le_add E r₁ r₂))
      rw [Finset.filter_insert, Finset.filter_singleton] at hev
      simp [hnr2] at hev
    have hk2' : ¬ Odd k₂ := Nat.not_odd_iff_even.2 hk2
    simp only [hk2', ↓reduceIte] at hs2
    have hk1 : Odd k₁ := by
      by_contra hk1
      simp only [hk1, ↓reduceIte] at hs1
      have hsrc : currentSources E (r₁ + r₂) = ↑A := by
        rw [currentSources_add, hs1, hs2]
        simp
      have hev := even_card_sources_reachable E hE (r₁ + r₂) A hsrc u'
      exact Nat.not_even_iff_odd.2 hodd hev
    refine ⟨⟨hk1, hk2⟩, ?_, hs2, hnr'⟩
    simp only [hk1, ↓reduceIte] at hs1
    rw [hAset, ← hs1, symmDiff_symmDiff_cancel_right]
  · rintro ⟨⟨hk1, hk2⟩, hs1, hs2, hnr⟩
    have hk2' : ¬ Odd k₂ := Nat.not_odd_iff_even.2 hk2
    refine ⟨?_, ?_, ?_, u, v, rfl, hnr, ?_⟩
    · simp only [hk1, ↓reduceIte, hs1, hAset, symmDiff_symmDiff_cancel_right]
    · simp only [hk2', ↓reduceIte, hs2]
    · exact Nat.add_pos_left hk1.pos k₂
    · have hsrc : currentSources E (r₁ + r₂) = ↑(symmDiff A {u, v}) := by
        rw [currentSources_add, hs1, hs2]
        simp
      have hev := even_card_sources_reachable E hE (r₁ + r₂) (symmDiff A {u, v}) hsrc u
      exact (curResp_card_filter_symmDiff_pair A _ (SimpleGraph.Reachable.refl u) hnr).1 hev

open Classical in
/-- **The fibre identity (Lemmas 1 and 2).** For every source set `A` and every bond
`f = s(u, v) ∈ E`: `W^{A, ∅}[f is A-odd pivotal] = sinh J_f cosh J_f · W^{A Δ f, ∅}[u ↮ v]`. -/
theorem curResp_oddPivotal_weight (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag) (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Finset V) {u v : V}
    (hf : s(u, v) ∈ E) :
    doubleCurrentWeight E J ↑A ∅ (curResp_oddPivotal A s(u, v)) =
      Real.sinh (J s(u, v)) * Real.cosh (J s(u, v)) *
        doubleCurrentWeight E J ↑(symmDiff A {u, v}) ∅ (fun G ↦ ¬ G.Reachable u v) := by
  set j := J s(u, v) with hj
  have hj0 : 0 ≤ j := hJ _ hf
  set a : ℕ → ℝ := fun k ↦ if Odd k then j ^ k / (k.factorial : ℝ) else 0 with ha_def
  set b : ℕ → ℝ := fun k ↦ if Even k then j ^ k / (k.factorial : ℝ) else 0 with hb_def
  have ha : HasSum a (Real.sinh j) := adcsFlip_hasSum_odd j
  have hb : HasSum b (Real.cosh j) := adcsFlip_hasSum_even j
  have hterm0 : ∀ k : ℕ, 0 ≤ j ^ k / (k.factorial : ℝ) := fun k ↦ by positivity
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ by
    simp only [ha_def]
    split_ifs
    · exact hterm0 k
    · exact le_rfl
  have hb0 : ∀ k, 0 ≤ b k := fun k ↦ by
    simp only [hb_def]
    split_ifs
    · exact hterm0 k
    · exact le_rfl
  set ΦL := Set.indicator {p : (E → ℕ) × (E → ℕ) | currentSources E p.1 = ↑A ∧
      currentSources E p.2 = ∅ ∧ curResp_oddPivotal A s(u, v) (currentGraph E (p.1 + p.2))}
    (fun p ↦ currentWeight E J p.1 * currentWeight E J p.2) with hΦL
  set ΦR := Set.indicator {p : (E → ℕ) × (E → ℕ) |
      currentSources E p.1 = ↑(symmDiff A {u, v}) ∧ currentSources E p.2 = ∅ ∧
        ¬ (currentGraph E (p.1 + p.2)).Reachable u v}
    (fun p ↦ currentWeight E J p.1 * currentWeight E J p.2) with hΦR
  have hΦR0 : ∀ p, 0 ≤ ΦR p := fun p ↦ Set.indicator_nonneg (fun q _ ↦
    mul_nonneg (currentWeight_nonneg E J hJ q.1) (currentWeight_nonneg E J hJ q.2)) p
  have hL : doubleCurrentWeight E J ↑A ∅ (curResp_oddPivotal A s(u, v)) = ∑' p, ΦL p := rfl
  have hR : doubleCurrentWeight E J ↑(symmDiff A {u, v}) ∅ (fun G ↦ ¬ G.Reachable u v) =
      ∑' p, ΦR p := rfl
  have hna : Summable fun k ↦ ‖a k‖ :=
    ha.summable.congr fun k ↦ (Real.norm_of_nonneg (ha0 k)).symm
  have hnb : Summable fun k ↦ ‖b k‖ :=
    hb.summable.congr fun k ↦ (Real.norm_of_nonneg (hb0 k)).symm
  have hnab : Summable fun z : ℕ × ℕ ↦ ‖a z.1 * b z.2‖ :=
    (summable_mul_of_summable_norm hna hnb).congr fun z ↦
      (Real.norm_of_nonneg (mul_nonneg (ha0 z.1) (hb0 z.2))).symm
  have hnR : Summable fun p ↦ ‖ΦR p‖ :=
    (summable_doubleCurrent E J hJ _).congr fun p ↦ (Real.norm_of_nonneg (hΦR0 p)).symm
  rw [hL, hR, ← ha.tsum_eq, ← hb.tsum_eq, tsum_mul_tsum_of_summable_norm hna hnb,
    tsum_mul_tsum_of_summable_norm hnab hnR]
  -- the value identity on the fibres
  have key : ∀ r₁ r₂ : E → ℕ, r₁ ⟨s(u, v), hf⟩ = 0 → r₂ ⟨s(u, v), hf⟩ = 0 → ∀ k₁ k₂ : ℕ,
      ΦL (r₁ + k₁ • adcsUnit E u v, r₂ + k₂ • adcsUnit E u v) = a k₁ * b k₂ * ΦR (r₁, r₂) := by
    intro r₁ r₂ h₁ h₂ k₁ k₂
    have hiff := curResp_oddPivotal_fibre_iff E hE A hf r₁ r₂ h₁ h₂ k₁ k₂
    by_cases hc : (Odd k₁ ∧ Even k₂) ∧ (currentSources E r₁ = ↑(symmDiff A {u, v}) ∧
        currentSources E r₂ = ∅ ∧ ¬ (currentGraph E (r₁ + r₂)).Reachable u v)
    · rw [hΦL, hΦR, Set.indicator_of_mem (hiff.2 hc), Set.indicator_of_mem hc.2]
      simp only
      rw [adcs_currentWeight_add_nsmul E J hf r₁ h₁, adcs_currentWeight_add_nsmul E J hf r₂ h₂]
      simp only [ha_def, hb_def, hc.1.1, hc.1.2, ↓reduceIte]
      ring
    · rw [hΦL, Set.indicator_of_notMem (fun h ↦ hc (hiff.1 h))]
      by_cases hc2 : currentSources E r₁ = ↑(symmDiff A {u, v}) ∧
          currentSources E r₂ = ∅ ∧ ¬ (currentGraph E (r₁ + r₂)).Reachable u v
      · have hk : ¬ (Odd k₁ ∧ Even k₂) := fun hk ↦ hc ⟨hk, hc2⟩
        by_cases hk1 : Odd k₁
        · have hk2 : ¬ Even k₂ := fun h ↦ hk ⟨hk1, h⟩
          simp [hb_def, hk2]
        · simp [ha_def, hk1]
      · rw [hΦR, Set.indicator_of_notMem hc2, mul_zero]
  have hR0 : ∀ p, ΦR p ≠ 0 → p.1 ⟨s(u, v), hf⟩ = 0 ∧ p.2 ⟨s(u, v), hf⟩ = 0 := by
    intro p hp
    have hmem : p ∈ {p : (E → ℕ) × (E → ℕ) |
        currentSources E p.1 = ↑(symmDiff A {u, v}) ∧ currentSources E p.2 = ∅ ∧
          ¬ (currentGraph E (p.1 + p.2)).Reachable u v} := by
      by_contra hn
      exact hp (Set.indicator_of_notMem hn _)
    have h1 := curResp_eval_eq_zero_of_not_reachable E hf _ hmem.2.2
    simp only [Pi.add_apply] at h1
    exact ⟨by omega, by omega⟩
  have hsupp : ∀ z : Function.support
      (fun z : (ℕ × ℕ) × ((E → ℕ) × (E → ℕ)) ↦ a z.1.1 * b z.1.2 * ΦR z.2),
      (z.1.2.1 ⟨s(u, v), hf⟩ = 0 ∧ z.1.2.2 ⟨s(u, v), hf⟩ = 0) := by
    intro z
    refine hR0 _ fun h ↦ z.2 ?_
    simp only [h, mul_zero]
  have hδf : adcsUnit E u v ⟨s(u, v), hf⟩ = 1 := adcsUnit_self E hf
  refine tsum_eq_tsum_of_ne_zero_bij
    (fun z ↦ (z.1.2.1 + z.1.1.1 • adcsUnit E u v, z.1.2.2 + z.1.1.2 • adcsUnit E u v)) ?_ ?_ ?_
  · intro z z' hzz
    obtain ⟨h1, h2⟩ := hsupp z
    obtain ⟨h1', h2'⟩ := hsupp z'
    simp only [Prod.mk.injEq] at hzz
    obtain ⟨e1, e2⟩ := hzz
    have k1 : z.1.1.1 = z'.1.1.1 := by
      have := congrFun e1 ⟨s(u, v), hf⟩
      simpa [h1, h1', hδf] using this
    have k2 : z.1.1.2 = z'.1.1.2 := by
      have := congrFun e2 ⟨s(u, v), hf⟩
      simpa [h2, h2', hδf] using this
    rw [k1] at e1
    rw [k2] at e2
    exact Subtype.ext (Prod.ext (Prod.ext k1 k2) (Prod.ext (add_right_cancel e1)
      (add_right_cancel e2)))
  · intro n hn
    obtain ⟨d1, z1⟩ := curResp_sub_add_unit E hf n.1
    obtain ⟨d2, z2⟩ := curResp_sub_add_unit E hf n.2
    have hval := key _ _ z1 z2 (n.1 ⟨s(u, v), hf⟩) (n.2 ⟨s(u, v), hf⟩)
    rw [d1, d2] at hval
    refine ⟨⟨((n.1 ⟨s(u, v), hf⟩, n.2 ⟨s(u, v), hf⟩),
      (n.1 - n.1 ⟨s(u, v), hf⟩ • adcsUnit E u v, n.2 - n.2 ⟨s(u, v), hf⟩ • adcsUnit E u v)),
      ?_⟩, ?_⟩
    · change a (n.1 ⟨s(u, v), hf⟩) * b (n.2 ⟨s(u, v), hf⟩) *
        ΦR (n.1 - n.1 ⟨s(u, v), hf⟩ • adcsUnit E u v,
          n.2 - n.2 ⟨s(u, v), hf⟩ • adcsUnit E u v) ≠ 0
      rw [← hval]
      exact hn
    · simp only [d1, d2]
  · intro z
    obtain ⟨h1, h2⟩ := hsupp z
    exact key _ _ h1 h2 _ _

/-! ### Covariances -/

omit [DecidableEq V] in
/-- Two events with the same truth value on the traces of all pairs of currents with sources
`(A, B)` have the same double-current weight. -/
theorem curResp_dcw_congr (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A B : Set V)
    {P Q : SimpleGraph V → Prop}
    (h : ∀ n₁ n₂ : E → ℕ, currentSources E n₁ = A → currentSources E n₂ = B →
      (P (currentGraph E (n₁ + n₂)) ↔ Q (currentGraph E (n₁ + n₂)))) :
    doubleCurrentWeight E J A B P = doubleCurrentWeight E J A B Q := by
  unfold doubleCurrentWeight
  refine tsum_congr fun p ↦ ?_
  congr 1
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (h q.1 q.2 h1 h2).1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (h q.1 q.2 h1 h2).2 h3⟩

open Classical in
/-- Under `P^{ab, ∅}` the two sources are connected in the trace. -/
theorem curResp_reachable_of_sources (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    {a b : V} (n₁ n₂ : E → ℕ) (h₁ : currentSources E n₁ = {a, b})
    (h₂ : currentSources E n₂ = ∅) : (currentGraph E (n₁ + n₂)).Reachable a b := by
  have hsrc : currentSources E (n₁ + n₂) = ↑({a, b} : Finset V) := by
    rw [currentSources_add, h₁, h₂, Finset.coe_pair]
    simp
  have hev := even_card_sources_reachable E hE (n₁ + n₂) {a, b} hsrc a
  by_contra hn
  rw [Finset.filter_insert, Finset.filter_singleton] at hev
  by_cases hab : a = b
  · exact hn (hab ▸ SimpleGraph.Reachable.refl a)
  · simp [hn] at hev

/-- **Covariance as a non-connection (6).** For `f = s(u, v) ∈ E`,
`⟨σ_{A △ f}⟩ - ⟨σ_A⟩⟨σ_f⟩ = W^{A △ f, ∅}[u ↮ v] / Z_∅²` (in particular it is `≥ 0`). -/
theorem curResp_cov_eq (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {u v : V}
    (hf : s(u, v) ∈ E) (A : Finset V) (hA : A ⊆ Vs) :
    curResp_corr Vs E J (symmDiff A {u, v}) -
        curResp_corr Vs E J A * curResp_corr Vs E J {u, v} =
      doubleCurrentWeight E J ↑(symmDiff A {u, v}) ∅ (fun G ↦ ¬ G.Reachable u v) /
        currentSum E J ∅ ^ 2 := by
  obtain ⟨huv, hu, hv⟩ := curResp_ends Vs E hE hf
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (hE e he).1
  have hp := curResp_pair_subset hu hv
  rw [curResp_corr_eq Vs E J hE hJ _ (curResp_symmDiff_subset hA hp),
    curResp_corr_eq Vs E J hE hJ _ hA, curResp_corr_eq Vs E J hE hJ _ hp]
  have hsw := doubleCurrentWeight_switch E J hE' hJ (↑A) u v huv fun _ ↦ True
  rw [doubleCurrentWeight_true E J hJ] at hsw
  have hsplit := SwitchingAux.weight_add E J hJ (symmDiff (↑A : Set V) {u, v}) ∅ (fun _ ↦ True)
    (fun G ↦ True ∧ G.Reachable u v) (fun G ↦ ¬ G.Reachable u v)
    (fun _ _ _ _ ↦ ⟨by tauto, by tauto⟩)
  rw [doubleCurrentWeight_true E J hJ, ← hsw] at hsplit
  have hset : (↑(symmDiff A {u, v}) : Set V) = symmDiff (↑A : Set V) {u, v} := by
    rw [Finset.coe_symmDiff, Finset.coe_pair]
  rw [hset, Finset.coe_pair]
  have h0 := (currentSum_empty_pos E J hJ).ne'
  field_simp
  linear_combination hsplit

/-- **Even-source response (P14).** For an even source set `A ⊆ Vs` with `⟨σ_A⟩ > 0`:
`Cov(σ_A, σ_f) = (2 ⟨σ_A⟩ / sinh 2J_f) P^{A,∅}(f is A-odd pivotal)`. (The parity of `|A|` is
not used: the identity holds for every `A`.) -/
theorem curResp_cov_oddPivotal (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Finset V)
    (hA : A ⊆ Vs) (heven : Even A.card) (hpos : 0 < curResp_corr Vs E J A) {u v : V}
    (hf : s(u, v) ∈ E) (hJf : 0 < J s(u, v)) :
    curResp_corr Vs E J (symmDiff A {u, v}) -
        curResp_corr Vs E J A * curResp_corr Vs E J {u, v} =
      2 * curResp_corr Vs E J A / Real.sinh (2 * J s(u, v)) *
        doubleCurrentProb E J ↑A ∅ (curResp_oddPivotal A s(u, v)) := by
  have _ := heven
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (hE e he).1
  have hcA := curResp_corr_eq Vs E J hE hJ A hA
  have hZ0 := currentSum_empty_pos E J hJ
  have hZA : currentSum E J ↑A ≠ 0 := by
    intro h
    rw [hcA, h, zero_div] at hpos
    exact lt_irrefl 0 hpos
  rw [curResp_cov_eq Vs E J hE hJ hf A hA, doubleCurrentProb,
    curResp_oddPivotal_weight E J hE' hJ A hf, doubleCurrentWeight_true E J hJ, hcA,
    Real.sinh_two_mul]
  have hs : 0 < Real.sinh (J s(u, v)) := Real.sinh_pos_iff.2 hJf
  have hc := Real.cosh_pos (J s(u, v))
  field_simp

/-- **Pivotal response, algebraic form (7)-(9).** For distinct `a, b` with `⟨σ_a σ_b⟩ > 0` and
`f = s(u, v) ∈ E` with `J_f > 0`:
`Cov(σ_a σ_b, σ_u σ_v) = (2 ⟨σ_a σ_b⟩ / sinh 2J_f) P^{ab,∅}(f pivotal)`. -/
theorem curResp_cov_pivotal (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {a b u v : V}
    (hab : a ≠ b) (ha : a ∈ Vs) (hb : b ∈ Vs) (hpos : 0 < curResp_corr Vs E J {a, b})
    (hf : s(u, v) ∈ E) (hJf : 0 < J s(u, v)) :
    curResp_corr Vs E J (symmDiff {a, b} {u, v}) -
        curResp_corr Vs E J {a, b} * curResp_corr Vs E J {u, v} =
      2 * curResp_corr Vs E J {a, b} / Real.sinh (2 * J s(u, v)) *
        doubleCurrentProb E J {a, b} ∅ (curResp_pivotal a b s(u, v)) := by
  have hE' : ∀ e ∈ E, ¬ e.IsDiag := fun e he ↦ (hE e he).1
  have hP : doubleCurrentProb E J {a, b} ∅ (curResp_pivotal a b s(u, v)) =
      doubleCurrentProb E J ↑({a, b} : Finset V) ∅ (curResp_oddPivotal {a, b} s(u, v)) := by
    rw [Finset.coe_pair, doubleCurrentProb, doubleCurrentProb]
    congr 1
    exact curResp_dcw_congr E J _ _ fun n₁ n₂ h₁ h₂ ↦ curResp_pivotal_iff_oddPivotal hab _ _
      (curResp_reachable_of_sources E hE' n₁ n₂ h₁ h₂)
  rw [hP]
  exact curResp_cov_oddPivotal Vs E J hE hJ {a, b} (curResp_pair_subset ha hb)
    (by rw [Finset.card_pair hab]; exact even_two) hpos hf hJf

/-- **The pivotal-edge formula (9).** `∂_{J_f} log ⟨σ_a σ_b⟩ = (2 / sinh 2J_f) P^{ab,∅}(f piv)`. -/
theorem curResp_log_deriv (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {a b u v : V}
    (hab : a ≠ b) (ha : a ∈ Vs) (hb : b ∈ Vs) (hpos : 0 < curResp_corr Vs E J {a, b})
    (hf : s(u, v) ∈ E) (hJf : 0 < J s(u, v)) :
    HasDerivAt (fun x ↦ Real.log (curResp_corr Vs E (Function.update J s(u, v) x) {a, b}))
      (2 / Real.sinh (2 * J s(u, v)) *
        doubleCurrentProb E J {a, b} ∅ (curResp_pivotal a b s(u, v))) (J s(u, v)) := by
  have hd := curResp_hasDerivAt_corr Vs E J hE hf {a, b}
  have hc : curResp_corr Vs E (Function.update J s(u, v) (J s(u, v))) {a, b} ≠ 0 := by
    rw [Function.update_eq_self]
    exact hpos.ne'
  have hl := hd.log hc
  simp only [Function.update_eq_self] at hl
  refine hl.congr_deriv ?_
  rw [curResp_cov_pivotal Vs E J hE hJ hab ha hb hpos hf hJf]
  field_simp

/-- **Homogeneous response (10).** At constant coupling `K > 0`,
`c_{ab}'(K) = (2 c_{ab} / sinh 2K) b_G(a, b)`. -/
theorem curResp_homog_deriv (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) {a b : V} (hab : a ≠ b) (ha : a ∈ Vs)
    (hb : b ∈ Vs) {K : ℝ} (hK : 0 < K) (hpos : 0 < curResp_corr Vs E (fun _ ↦ K) {a, b}) :
    HasDerivAt (fun K' ↦ curResp_corr Vs E (fun _ ↦ K') {a, b})
      (2 * curResp_corr Vs E (fun _ ↦ K) {a, b} / Real.sinh (2 * K) *
        curResp_meanPiv E (fun _ ↦ K) a b) K := by
  refine (curResp_hasDerivAt_corr_homog Vs E {a, b} K).congr_deriv ?_
  unfold curResp_meanPiv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  induction f using Sym2.ind with
  | _ x y =>
  rw [curResp_covBond_mk Vs E _ {a, b} (curResp_ends Vs E hE hf).1]
  exact curResp_cov_pivotal Vs E (fun _ ↦ K) hE (fun _ _ ↦ hK.le) hab ha hb hpos hf hK

end

end Ising3D
