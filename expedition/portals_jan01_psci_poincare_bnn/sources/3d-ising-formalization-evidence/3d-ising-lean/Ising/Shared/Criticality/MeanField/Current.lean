import Ising.Shared.Criticality.BoundaryConditions.Corr
import Ising.Shared.Lattice.Graphs.GraphGriffiths

/-!
# Mean-field bound for the magnetization, current layer: double currents and clusters

Generic tools for double random currents on a finite graph `(E, J)` with nonnegative couplings,
for the Duminil-Copin–Tassion differential inequality (notes
`IsingNonDFinite_data/evidence/c34_plan/mf_lt/NOTES_mf_lt.txt`, S2.4, items MF-W).

* `magMFNotConn Vs Γ z`: the vertices of `Vs` that are not connected to `z` in the graph `Γ`
  (the random set `𝒮_z` of the notes); `magMFOutside E S`: the bonds with no end in `S`.
* `magMF_dcw_mono_of`, `magMF_dcw_add_le`, `magMF_dcw_add_not`, `magMF_dcw_comm`: monotonicity
  (with access to the sources), additivity on disjoint events, complement, and symmetry of the
  double-current weight `W^{A,B}[P]`.
* `magMF_dcw_eq_sum`: decomposition of `W^{A,B}[Q(𝒮_z) ∧ P]` over the values of `𝒮_z`.
* `magMF_dcw_ratio`: for an event of the trace that forces the currents to vanish on the bonds
  crossing `S` and does not see the bonds inside `S`, the sources of the second current inside
  `S` factor out, `W^{A,B}[P] · Z_{E(S)}(B') = W^{A,B'}[P] · Z_{E(S)}(B)` for `B, B' ⊆ S`.
* `magMF_dcw_cluster_ratio`: the same for the cluster event `𝒮_z = S`, `z ∉ S`.
* `magMF_reachable_of_sources`: the two sources of a current are connected by it.
-/

open Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- The vertices of `Vs` that are not connected to `z` in the graph `Γ`. -/
noncomputable def magMFNotConn (Vs : Finset V) (Γ : SimpleGraph V) (z : V) : Finset V := by
  classical exact Vs.filter fun v ↦ ¬ Γ.Reachable z v

open Classical in
/-- The bonds of `E` with no end in `S`. -/
noncomputable def magMFOutside (E : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  E.filter fun e ↦ ∀ v ∈ e, v ∉ S

omit [DecidableEq V] in
/-- Membership in the set of the vertices not connected to `z`. -/
theorem mem_magMFNotConn {Vs : Finset V} {Γ : SimpleGraph V} {z v : V} :
    v ∈ magMFNotConn Vs Γ z ↔ v ∈ Vs ∧ ¬ Γ.Reachable z v := by
  classical
  simp only [magMFNotConn, Finset.mem_filter]

omit [DecidableEq V] in
/-- Membership in the set of the bonds with no end in `S`. -/
theorem mem_magMFOutside {E : Finset (Sym2 V)} {S : Finset V} {e : Sym2 V} :
    e ∈ magMFOutside E S ↔ e ∈ E ∧ ∀ v ∈ e, v ∉ S := by
  classical
  simp only [magMFOutside, Finset.mem_filter]

/-! ### Elementary properties of the double-current weight -/

/-- Double-current weights are monotone in the event; the implication between the events is
only needed on the traces of the pairs of currents with the prescribed sources. -/
theorem magMF_dcw_mono_of (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A B : Set V) {P Q : SimpleGraph V → Prop}
    (h : ∀ n₁ n₂ : E → ℕ, currentSources E n₁ = A → currentSources E n₂ = B →
      P (currentGraph E (n₁ + n₂)) → Q (currentGraph E (n₁ + n₂))) :
    doubleCurrentWeight E J A B P ≤ doubleCurrentWeight E J A B Q := by
  have hnn : ∀ q : (E → ℕ) × (E → ℕ), 0 ≤ currentWeight E J q.1 * currentWeight E J q.2 :=
    fun q ↦ mul_nonneg (currentWeight_nonneg E J hJ q.1) (currentWeight_nonneg E J hJ q.2)
  unfold doubleCurrentWeight
  refine Summable.tsum_le_tsum (fun p ↦ ?_) (summable_doubleCurrent E J hJ _)
    (summable_doubleCurrent E J hJ _)
  exact Set.indicator_le_indicator_of_subset
    (fun q hq ↦ by exact ⟨hq.1, hq.2.1, h q.1 q.2 hq.1 hq.2.1 hq.2.2⟩) hnn p

/-- Additivity on disjoint events: if `P` and `Q` are incompatible and both imply `R`, then
`W^{A,B}[P] + W^{A,B}[Q] ≤ W^{A,B}[R]`. -/
theorem magMF_dcw_add_le (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A B : Set V) {P Q R : SimpleGraph V → Prop} (hP : ∀ G, P G → R G) (hQ : ∀ G, Q G → R G)
    (hPQ : ∀ G, P G → Q G → False) :
    doubleCurrentWeight E J A B P + doubleCurrentWeight E J A B Q ≤
      doubleCurrentWeight E J A B R := by
  classical
  unfold doubleCurrentWeight
  rw [← (summable_doubleCurrent E J hJ _).tsum_add (summable_doubleCurrent E J hJ _)]
  refine Summable.tsum_le_tsum (fun p ↦ ?_)
    ((summable_doubleCurrent E J hJ _).add (summable_doubleCurrent E J hJ _))
    (summable_doubleCurrent E J hJ _)
  have h0 : 0 ≤ currentWeight E J p.1 * currentWeight E J p.2 :=
    mul_nonneg (currentWeight_nonneg E J hJ p.1) (currentWeight_nonneg E J hJ p.2)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases hs : currentSources E p.1 = A ∧ currentSources E p.2 = B
  · by_cases hp : P (currentGraph E (p.1 + p.2))
    · have hq : ¬ Q (currentGraph E (p.1 + p.2)) := fun hq ↦ hPQ _ hp hq
      simp only [hs.1, hs.2, hp, hq, hP _ hp, and_self, and_false, ↓reduceIte, add_zero,
        le_refl]
    · by_cases hq : Q (currentGraph E (p.1 + p.2))
      · simp only [hs.1, hs.2, hp, hq, hQ _ hq, and_self, and_false, ↓reduceIte, zero_add,
          le_refl]
      · simp only [hs.1, hs.2, hp, hq, and_false, true_and, ↓reduceIte, add_zero]
        split_ifs <;> linarith
  · have hf : ∀ T : Prop, ¬ (currentSources E p.1 = A ∧ currentSources E p.2 = B ∧ T) :=
      fun T hT ↦ hs ⟨hT.1, hT.2.1⟩
    simp only [hf, ↓reduceIte, add_zero, le_refl]

/-- Complement: `W^{A,B}[P] + W^{A,B}[¬ P] = Z_A Z_B`. -/
theorem magMF_dcw_add_not (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A B : Set V) (P : SimpleGraph V → Prop) :
    doubleCurrentWeight E J A B P + doubleCurrentWeight E J A B (fun G ↦ ¬ P G) =
      currentSum E J A * currentSum E J B := by
  classical
  rw [← doubleCurrentWeight_true E J hJ A B]
  unfold doubleCurrentWeight
  rw [← (summable_doubleCurrent E J hJ _).tsum_add (summable_doubleCurrent E J hJ _)]
  refine tsum_congr fun p ↦ ?_
  by_cases h1 : currentSources E p.1 = A <;> by_cases h2 : currentSources E p.2 = B <;>
    by_cases h3 : P (currentGraph E (p.1 + p.2)) <;>
    simp [h1, h2, h3]

omit [DecidableEq V] in
/-- Symmetry in the two currents: `W^{A,B}[P] = W^{B,A}[P]`. -/
theorem magMF_dcw_comm (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A B : Set V)
    (P : SimpleGraph V → Prop) :
    doubleCurrentWeight E J A B P = doubleCurrentWeight E J B A P := by
  classical
  unfold doubleCurrentWeight
  rw [← (Equiv.prodComm (E → ℕ) (E → ℕ)).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Equiv.prodComm_apply, Prod.fst_swap,
    Prod.snd_swap, add_comm p.2 p.1, mul_comm (currentWeight E J p.2)]
  refine if_congr ?_ rfl rfl
  tauto

/-- **Decomposition over the cluster.** The set `𝒮_z` of the vertices of `Vs` not connected to
`z` takes its values in the finite set `Vs.powerset`, so
`W^{A,B}[Q(𝒮_z) ∧ P] = Σ_{S ⊆ Vs, Q S} W^{A,B}[𝒮_z = S ∧ P]`. -/
theorem magMF_dcw_eq_sum (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (Vs : Finset V) (z : V) (A B : Set V) (P : SimpleGraph V → Prop) (Q : Finset V → Prop)
    [DecidablePred Q] :
    doubleCurrentWeight E J A B (fun Γ ↦ Q (magMFNotConn Vs Γ z) ∧ P Γ) =
      ∑ S ∈ Vs.powerset with Q S,
        doubleCurrentWeight E J A B (fun Γ ↦ magMFNotConn Vs Γ z = S ∧ P Γ) := by
  classical
  unfold doubleCurrentWeight
  rw [← Summable.tsum_finsetSum fun S _ ↦ summable_doubleCurrent E J hJ _]
  refine tsum_congr fun p ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hmem : magMFNotConn Vs (currentGraph E (p.1 + p.2)) z ∈ Vs.powerset :=
    Finset.mem_powerset.2 fun v hv ↦ (mem_magMFNotConn.1 hv).1
  by_cases hs : currentSources E p.1 = A ∧ currentSources E p.2 = B ∧
      P (currentGraph E (p.1 + p.2))
  · by_cases hQ : Q (magMFNotConn Vs (currentGraph E (p.1 + p.2)) z)
    · rw [Finset.sum_eq_single (magMFNotConn Vs (currentGraph E (p.1 + p.2)) z)]
      · simp [hs.1, hs.2.1, hs.2.2, hQ]
      · intro S _ hne
        simp [hne.symm]
      · intro hnot
        exact absurd (Finset.mem_filter.2 ⟨hmem, hQ⟩) hnot
    · rw [Finset.sum_eq_zero]
      · simp [hQ]
      · intro S hS
        have hne : magMFNotConn Vs (currentGraph E (p.1 + p.2)) z ≠ S :=
          fun h ↦ hQ (h ▸ (Finset.mem_filter.1 hS).2)
        simp [hne]
  · rw [Finset.sum_eq_zero]
    · rw [ite_eq_right]
      tauto
    · intro S _
      rw [ite_eq_right]
      tauto

/-- The same decomposition without an additional event:
`W^{A,B}[Q(𝒮_z)] = Σ_{S ⊆ Vs, Q S} W^{A,B}[𝒮_z = S]`. -/
theorem magMF_dcw_eq_sum_cluster (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (Vs : Finset V) (z : V) (A B : Set V) (Q : Finset V → Prop) [DecidablePred Q] :
    doubleCurrentWeight E J A B (fun Γ ↦ Q (magMFNotConn Vs Γ z)) =
      ∑ S ∈ Vs.powerset with Q S,
        doubleCurrentWeight E J A B (fun Γ ↦ magMFNotConn Vs Γ z = S) := by
  have h := magMF_dcw_eq_sum E J hJ Vs z A B (fun _ ↦ True) Q
  simpa only [and_true] using h

/-! ### The ratio lemma -/

/-- The double-current weight as an iterated sum, the first current being summed last:
`W^{A,B}[P] = Σ_{∂n₁ = A} w(n₁) Z^B[P(n₁ + ·)]`. -/
theorem magMFCur_dcw_eq_tsum (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A B : Set V) (P : SimpleGraph V → Prop) :
    doubleCurrentWeight E J A B P =
      ∑' n₁ : E → ℕ, Set.indicator {n : E → ℕ | currentSources E n = A} (currentWeight E J) n₁ *
        bubbleCurrentSum E J B (fun n₂ ↦ P (currentGraph E (n₁ + n₂))) := by
  classical
  unfold doubleCurrentWeight
  rw [(summable_doubleCurrent E J hJ _).tsum_prod]
  refine tsum_congr fun n₁ ↦ ?_
  unfold bubbleCurrentSum
  rw [← tsum_mul_left]
  refine tsum_congr fun n₂ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases h1 : currentSources E n₁ = A
  · simp only [h1, true_and, ↓reduceIte]
    split_ifs
    · rfl
    · rw [mul_zero]
  · simp only [h1, false_and, ↓reduceIte, zero_mul]

/-- A current that vanishes on the bonds with exactly one end in `S` agrees, off the bonds
inside `S`, with the current glued from the zero current inside `S` and its restriction to the
bonds outside `S`. -/
theorem magMFCur_glue_eq (E : Finset (Sym2 V)) (S : Finset V) (n : E → ℕ)
    (hn : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S → (e : Sym2 V) ∉ magMFOutside E S →
      n e = 0) (e : E) (he : (e : Sym2 V) ∉ bubbleInduced E S) :
    bubbleSplitGlue E (bubbleInduced E S) (magMFOutside E S)
      (0, bubbleRestrict E (magMFOutside E S) n) e = n e := by
  rw [bubbleSplitGlue]
  simp only [bubbleVal_of_notMem (bubbleInduced E S) _ he, zero_add]
  by_cases he₂ : (e : Sym2 V) ∈ magMFOutside E S
  · rw [bubbleVal_of_mem _ _ he₂, bubbleRestrict]
    exact bubbleVal_coe E n e
  · rw [bubbleVal_of_notMem _ _ he₂, hn e he he₂]

/-- **The inner sum of the ratio lemma.** Under (H1) and (H2), for a fixed first current `n₁`
and sources `B ⊆ S`, the sum over the second current factorises:
`Z^B[P(n₁ + ·)] = Z_{E(S)}(B) · Z^∅_{E₂}[P(n₁ + (0, ·))]`, where `E₂` are the bonds with no end
in `S`; the second factor does not depend on `B`. -/
theorem magMFCur_inner_split (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (S : Finset V) (P : SimpleGraph V → Prop)
    (H1 : ∀ m : E → ℕ, P (currentGraph E m) → ∀ e : E,
      (e : Sym2 V) ∉ bubbleInduced E S → (e : Sym2 V) ∉ magMFOutside E S → m e = 0)
    (H2 : ∀ m m' : E → ℕ, (∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S → m e = m' e) →
      (P (currentGraph E m) ↔ P (currentGraph E m')))
    (n₁ : E → ℕ) {B : Set V} (hB : B ⊆ (S : Set V)) :
    bubbleCurrentSum E J B (fun n₂ ↦ P (currentGraph E (n₁ + n₂))) =
      currentSum (bubbleInduced E S) J B *
        bubbleCurrentSum (magMFOutside E S) J ∅ (fun k ↦ P (currentGraph E
          (n₁ + bubbleSplitGlue E (bubbleInduced E S) (magMFOutside E S) (0, k)))) := by
  have hsplit := bubble_currentSum_split E J hJ S (bubbleInduced E S) (magMFOutside E S)
    (bubbleInduced_subset E S) (fun e he ↦ (mem_magMFOutside.1 he).1)
    (fun e he ↦ (mem_bubbleInduced.1 he).2) (fun e he ↦ (mem_magMFOutside.1 he).2)
    B ∅ hB (Set.empty_disjoint _) (fun _ ↦ True)
    (fun k ↦ P (currentGraph E
      (n₁ + bubbleSplitGlue E (bubbleInduced E S) (magMFOutside E S) (0, k))))
  rw [Set.union_empty, bubbleCurrentSum_true] at hsplit
  rw [← hsplit]
  refine bubbleCurrentSum_congr E J B fun n₂ _ ↦ ?_
  constructor
  · intro hP
    have hz : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S → (e : Sym2 V) ∉ magMFOutside E S →
        n₂ e = 0 := fun e he₁ he₂ ↦ (Nat.add_eq_zero_iff.1 (H1 _ hP e he₁ he₂)).2
    refine ⟨hz, trivial, (H2 _ _ fun e he ↦ ?_).1 hP⟩
    rw [Pi.add_apply, Pi.add_apply, magMFCur_glue_eq E S n₂ hz e he]
  · rintro ⟨hz, -, hP⟩
    refine (H2 _ _ fun e he ↦ ?_).2 hP
    rw [Pi.add_apply, Pi.add_apply, magMFCur_glue_eq E S n₂ hz e he]

/-- **The ratio lemma for the second current.** Let `E₁ = bubbleInduced E S` be the bonds inside
`S`. Let `P` be an event of the traced graph such that (H1) `P` forces the total current to
vanish on the bonds with exactly one end in `S`, and (H2) `P` does not depend on the current on
the bonds inside `S`. Then, for sources `B, B' ⊆ S` of the second current,
`W^{A,B}[P] · Z_{E₁}(B') = W^{A,B'}[P] · Z_{E₁}(B)`: for a fixed first current, the second one
splits into independent currents inside and outside `S` (`bubble_currentSum_split`), and the
inside part contributes the factor `Z_{E₁}(B)`. -/
theorem magMF_dcw_ratio (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (S : Finset V) (P : SimpleGraph V → Prop)
    (H1 : ∀ m : E → ℕ, P (currentGraph E m) → ∀ e : E,
      (e : Sym2 V) ∉ bubbleInduced E S → (e : Sym2 V) ∉ magMFOutside E S → m e = 0)
    (H2 : ∀ m m' : E → ℕ, (∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S → m e = m' e) →
      (P (currentGraph E m) ↔ P (currentGraph E m')))
    (A : Set V) {B B' : Set V} (hB : B ⊆ (S : Set V)) (hB' : B' ⊆ (S : Set V)) :
    doubleCurrentWeight E J A B P * currentSum (bubbleInduced E S) J B' =
      doubleCurrentWeight E J A B' P * currentSum (bubbleInduced E S) J B := by
  rw [magMFCur_dcw_eq_tsum E J hJ A B P, magMFCur_dcw_eq_tsum E J hJ A B' P,
    ← tsum_mul_right, ← tsum_mul_right]
  refine tsum_congr fun n₁ ↦ ?_
  rw [magMFCur_inner_split E J hJ S P H1 H2 n₁ hB, magMFCur_inner_split E J hJ S P H1 H2 n₁ hB']
  ring

/-- (H1) for the cluster event: if `𝒮_z = S` in the graph traced by `m`, then `m` vanishes on
every bond with exactly one end in `S` (the end outside `S` is connected to `z`, hence so is
the other one). -/
theorem magMF_notConn_cross_eq_zero (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (z : V) (S : Finset V) (m : E → ℕ)
    (h : magMFNotConn Vs (currentGraph E m) z = S) (e : E)
    (h1 : (e : Sym2 V) ∉ bubbleInduced E S) (h2 : (e : Sym2 V) ∉ magMFOutside E S) :
    m e = 0 := by
  by_contra hne
  have hpos : 0 < m e := Nat.pos_of_ne_zero hne
  have key : ∀ u w : V, u ∈ S → w ∈ Vs → w ∉ S → (currentGraph E m).Adj u w → False := by
    intro u w hu hw hwS hadj
    rw [← h] at hu hwS
    have hzw : (currentGraph E m).Reachable z w := by
      by_contra hcon
      exact hwS (mem_magMFNotConn.2 ⟨hw, hcon⟩)
    exact (mem_magMFNotConn.1 hu).2 (hzw.trans hadj.symm.reachable)
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a c =>
    have hac : a ≠ c := fun hac ↦ (hE _ he).1 (Sym2.mk_isDiag_iff.2 hac)
    have haV : a ∈ Vs := (hE _ he).2 a (Sym2.mem_mk_left a c)
    have hcV : c ∈ Vs := (hE _ he).2 c (Sym2.mem_mk_right a c)
    have hadj : (currentGraph E m).Adj a c := by
      rw [currentGraph, SimpleGraph.fromEdgeSet_adj]
      exact ⟨⟨he, hpos⟩, hac⟩
    by_cases ha : a ∈ S <;> by_cases hc : c ∈ S
    · refine h1 (mem_bubbleInduced.2 ⟨he, fun v hv ↦ ?_⟩)
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
    · exact key a c ha hcV hc hadj
    · exact key c a hc haV ha hadj.symm
    · refine h2 (mem_magMFOutside.2 ⟨he, fun v hv ↦ ?_⟩)
      rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption

omit [DecidableEq V] in
/-- Induction along a connection: a property that holds at `x` and is transported along every
bond of `Γ` holds at every vertex connected to `x`. -/
theorem magMFCur_reachable_induction {Γ : SimpleGraph V} {T : V → Prop} {x y : V}
    (h : Γ.Reachable x y) (hx : T x) (hT : ∀ u v, T u → Γ.Adj u v → T v) : T y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hT _ _ hx hadj)

/-- Two currents that agree off the bonds inside `S` trace the same bonds with an end outside
`S`. -/
theorem magMFCur_adj_of_eq (E : Finset (Sym2 V)) (S : Finset V) (m m' : E → ℕ)
    (hmm : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S → m e = m' e) {u v : V} (hu : u ∉ S)
    (hadj : (currentGraph E m).Adj u v) : (currentGraph E m').Adj u v := by
  rw [currentGraph, SimpleGraph.fromEdgeSet_adj] at hadj ⊢
  obtain ⟨⟨he, hpos⟩, huv⟩ := hadj
  refine ⟨⟨he, ?_⟩, huv⟩
  rw [← hmm ⟨s(u, v), he⟩ fun hind ↦ hu ((mem_bubbleInduced.1 hind).2 u (Sym2.mem_mk_left u v))]
  exact hpos

/-- If no vertex of `S` is connected to `z` by the current `m`, and `m'` agrees with `m` off
the bonds inside `S`, then `m` and `m'` connect `z` to the same vertices. -/
theorem magMFCur_reachable_iff (E : Finset (Sym2 V)) (z : V) (S : Finset V) (m m' : E → ℕ)
    (hmm : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S → m e = m' e)
    (hS : ∀ v ∈ S, ¬ (currentGraph E m).Reachable z v) (w : V) :
    (currentGraph E m).Reachable z w ↔ (currentGraph E m').Reachable z w := by
  constructor
  · intro h
    refine (magMFCur_reachable_induction (T := fun u ↦ (currentGraph E m).Reachable z u ∧
      (currentGraph E m').Reachable z u) h ⟨SimpleGraph.Reachable.refl z,
        SimpleGraph.Reachable.refl z⟩ fun u v hu hadj ↦ ?_).2
    exact ⟨hu.1.trans hadj.reachable, hu.2.trans
      (magMFCur_adj_of_eq E S m m' hmm (fun huS ↦ hS u huS hu.1) hadj).reachable⟩
  · intro h
    refine magMFCur_reachable_induction (T := fun u ↦ (currentGraph E m).Reachable z u) h
      (SimpleGraph.Reachable.refl z) fun u v hu hadj ↦ ?_
    exact hu.trans (magMFCur_adj_of_eq E S m' m (fun e he ↦ (hmm e he).symm)
      (fun huS ↦ hS u huS hu) hadj).reachable

/-- (H2) for the cluster event: if `z ∉ S`, the event `𝒮_z = S` does not depend on the current
on the bonds inside `S`. -/
theorem magMF_notConn_congr (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (z : V) (S : Finset V) (hzS : z ∉ S)
    (m m' : E → ℕ) (hmm : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S → m e = m' e) :
    magMFNotConn Vs (currentGraph E m) z = S ↔ magMFNotConn Vs (currentGraph E m') z = S := by
  -- `hE` and `z ∉ S` are not needed: when `𝒮_z = S` for one of the two currents, no vertex of
  -- `S` is connected to `z` by it, and then both currents connect `z` to the same vertices
  have _ := hE
  have _ := hzS
  have key : ∀ k k' : E → ℕ, (∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S → k e = k' e) →
      magMFNotConn Vs (currentGraph E k) z = S → magMFNotConn Vs (currentGraph E k') z = S := by
    intro k k' hkk h
    have hS : ∀ v ∈ S, ¬ (currentGraph E k).Reachable z v := fun v hv ↦ by
      rw [← h] at hv
      exact (mem_magMFNotConn.1 hv).2
    rw [← h]
    ext v
    rw [mem_magMFNotConn, mem_magMFNotConn, magMFCur_reachable_iff E z S k k' hkk hS v]
  exact ⟨key m m' hmm, key m' m fun e he ↦ (hmm e he).symm⟩

/-- **The ratio lemma for the cluster event.** For `z ∉ S` and sources `B, B' ⊆ S` of the
second current, `W^{A,B}[𝒮_z = S] · Z_{E(S)}(B') = W^{A,B'}[𝒮_z = S] · Z_{E(S)}(B)`, where
`E(S) = bubbleInduced E S` are the bonds inside `S`. -/
theorem magMF_dcw_cluster_ratio (Vs : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (z : V) (S : Finset V) (hzS : z ∉ S) (A : Set V) {B B' : Set V} (hB : B ⊆ (S : Set V))
    (hB' : B' ⊆ (S : Set V)) :
    doubleCurrentWeight E J A B (fun Γ ↦ magMFNotConn Vs Γ z = S) *
        currentSum (bubbleInduced E S) J B' =
      doubleCurrentWeight E J A B' (fun Γ ↦ magMFNotConn Vs Γ z = S) *
        currentSum (bubbleInduced E S) J B :=
  magMF_dcw_ratio E J hJ S _ (fun m h e ↦ magMF_notConn_cross_eq_zero Vs E hE z S m h e)
    (fun m m' hmm ↦ magMF_notConn_congr Vs E hE z S hzS m m' hmm) A hB hB'

/-- The two sources of a current are connected in its traced graph: if `∂m = {o} Δ {x}`, then
`o` and `x` are connected (trivially when `o = x`). -/
theorem magMF_reachable_of_sources (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (m : E → ℕ) (o x : V) (h : currentSources E m = symmDiff ({o} : Set V) {x}) :
    (currentGraph E m).Reachable o x := by
  rcases eq_or_ne o x with rfl | hox
  · exact SimpleGraph.Reachable.refl _
  · rw [← adcs_pair_eq_symmDiff hox] at h
    have hc := adcsConn_of_sources_pair E hE m h
    rwa [adcsConn, ← adcs_currentGraph_eq_fromEdgeSet] at hc

end Ising3D
