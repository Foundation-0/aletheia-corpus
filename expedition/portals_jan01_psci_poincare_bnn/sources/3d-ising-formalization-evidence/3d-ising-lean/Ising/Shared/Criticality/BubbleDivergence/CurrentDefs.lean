import Ising.Shared.Lattice.Graphs.GraphMonotone

/-!
# Bubble divergence, definitions I: currents with events, restrictions, reflection structures

Generic finite-graph definitions for the random-current proof of bubble divergence
(Duminil-Copin–Panis, arXiv:2404.05700v2, Section 2, in the finite form of the referee report
`IsingNonDFinite_data/evidence/c56_plan/REFEREE_REPORT.txt`).

* `bubbleVal`, `bubbleRestrict`, `bubbleInduced`: the value of a current at a bond (zero outside
  its bond set), the restriction of a current to another bond set, and the bonds induced by a
  vertex set.
* `bubbleCurrentExp E J A F = Σ_{∂n = A} w(n) F(n)` and `bubbleCurrentSum E J A P = Z^A[P]`:
  current sums with a weight functional or an event of the current itself (the library's
  `doubleCurrentWeight` only sees the traced graph of a sum of two currents);
  `bubbleMean E J F = Z^∅[F] / Z^∅` is the expectation under the sourceless current measure.
* `BubbleRS Vs E θ L H`: a reflection structure. The vertex set is the disjoint union of a left
  part `L`, a fixed plane `H` and the mirror image `θ L`; the involution `θ` maps bonds to bonds
  and fixes `H` pointwise; no bond joins `L` to `θ L`.
* `bubbleFoldGraph E θ L n`: the folded graph of a current. A bond `e` meeting `L` is open when
  `n_e > 0` or `n_{θ e} > 0`. (Bonds inside `H` are never in the fold graph.)
* `bubbleConnH E θ L H n z`: `z` is connected to the plane `H` in the fold graph. Points of `H`
  count as connected; points of `θ L` are never connected.
* `bubbleFree E θ L H U n`: the random set `S_U(n) = {z ∈ U : z ↮ H}`.
* `bubbleLocalCorr`: the functional `1[o, x ∈ S_U(n), y ↔ H] ⟨σ_o σ_x⟩_{S_U(n)}` of Lemma 2.5.

Source sets are always written as products of spins `spin S a * spin S b` on the Gibbs side
(so `a = b` gives the constant `1`), and as `{a, θ b}` or `symmDiff {a} {b}` on the current
side, never as an insert `{a, b}` of two points that may coincide.
-/

open Filter Topology

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- The value of a current at a bond; `0` at bonds outside its bond set. -/
def bubbleVal (E : Finset (Sym2 V)) (n : E → ℕ) (e : Sym2 V) : ℕ :=
  if h : e ∈ E then n ⟨e, h⟩ else 0

/-- The restriction of a current on `E` to the bond set `E'` (bonds of `E'` outside `E` get the
value `0`). -/
def bubbleRestrict (E E' : Finset (Sym2 V)) (n : E → ℕ) : E' → ℕ := fun e ↦ bubbleVal E n e

/-- The bonds of `E` with both ends in `S`. -/
def bubbleInduced (E : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  E.filter fun e ↦ e.toFinset ⊆ S

/-- The weighted current sum `Z^A[F] = Σ_{∂n = A} w(n) F(n)`. -/
noncomputable def bubbleCurrentExp (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Set V)
    (F : (E → ℕ) → ℝ) : ℝ :=
  ∑' n : E → ℕ, Set.indicator {n : E → ℕ | currentSources E n = A}
    (fun n ↦ currentWeight E J n * F n) n

/-- The current sum with an event, `Z^A[P] = Σ_{∂n = A} w(n) 1[P n]`. -/
noncomputable def bubbleCurrentSum (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Set V)
    (P : (E → ℕ) → Prop) : ℝ :=
  ∑' n : E → ℕ, Set.indicator {n : E → ℕ | currentSources E n = A ∧ P n} (currentWeight E J) n

/-- The expectation `E^∅[F] = Z^∅[F] / Z^∅` under the sourceless random current measure. -/
noncomputable def bubbleMean (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (F : (E → ℕ) → ℝ) : ℝ :=
  bubbleCurrentExp E J ∅ F / currentSum E J ∅

/-- A reflection structure on a finite graph: the vertex set `Vs` is the disjoint union of the
left part `L`, the plane `H` and the mirror image `θ L`; `θ` is an involution mapping bonds to
bonds and fixing `H` pointwise; no bond joins `L` to `θ L`. -/
structure BubbleRS (Vs : Finset V) (E : Finset (Sym2 V)) (θ : V → V) (L H : Finset V) :
    Prop where
  /-- The reflection is an involution. -/
  invol : Function.Involutive θ
  /-- Bonds are non-diagonal and lie inside the vertex set. -/
  valid : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs
  /-- The reflection maps bonds to bonds. -/
  map_mem : ∀ e ∈ E, Sym2.map θ e ∈ E
  /-- The vertex set is the union of the left part, the plane and the mirror image. -/
  verts : Vs = L ∪ H ∪ L.image θ
  /-- The left part does not meet the plane. -/
  disjoint_plane : Disjoint L H
  /-- The left part does not meet its mirror image. -/
  disjoint_image : Disjoint L (L.image θ)
  /-- The plane is fixed pointwise. -/
  fixed : ∀ h ∈ H, θ h = h
  /-- No bond joins the left part to its mirror image. -/
  no_cross : ∀ e ∈ E, ∀ u ∈ e, ∀ v ∈ e, u ∈ L → v ∉ L.image θ

/-- The fold graph of a current `n`: a bond `e` with an end in `L` is open when `n_e > 0` or
`n_{θ e} > 0`. -/
def bubbleFoldGraph (E : Finset (Sym2 V)) (θ : V → V) (L : Finset V) (n : E → ℕ) :
    SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | (∃ v ∈ e, v ∈ L) ∧
    (0 < bubbleVal E n e ∨ 0 < bubbleVal E n (Sym2.map θ e))}

/-- `z ↔ H`: the vertex `z` is connected to the plane `H` in the fold graph of `n`. -/
def bubbleConnH (E : Finset (Sym2 V)) (θ : V → V) (L H : Finset V) (n : E → ℕ) (z : V) : Prop :=
  ∃ h ∈ H, (bubbleFoldGraph E θ L n).Reachable z h

open Classical in
/-- The random set `S_U(n) = {z ∈ U : z ↮ H}` of the points of `U` not connected to the plane in
the fold graph of `n`. -/
noncomputable def bubbleFree (E : Finset (Sym2 V)) (θ : V → V) (L H U : Finset V)
    (n : E → ℕ) : Finset V :=
  U.filter fun z ↦ ¬ bubbleConnH E θ L H n z

/-- The functional `1[o ∈ S_U(n), x ∈ S_U(n), y ↔ H] ⟨σ_o σ_x⟩_{S_U(n)}` of Lemma 2.5: the
correlation is that of the Ising model on `S_U(n)` with all the bonds of `E` inside it. -/
noncomputable def bubbleLocalCorr (E : Finset (Sym2 V)) (θ : V → V) (L H U : Finset V) (β : ℝ)
    (o x y : V) (n : E → ℕ) : ℝ :=
  Set.indicator {n : E → ℕ | o ∈ bubbleFree E θ L H U n ∧ x ∈ bubbleFree E θ L H U n ∧
      bubbleConnH E θ L H n y}
    (fun n ↦ graphGibbs (bubbleFree E θ L H U n) (bubbleInduced E (bubbleFree E θ L H U n))
      (fun _ ↦ β) (fun S ↦ spin S o * spin S x)) n

/-! ### Basic facts -/

/-- The value of a current at one of its bonds. -/
theorem bubbleVal_of_mem (E : Finset (Sym2 V)) (n : E → ℕ) {e : Sym2 V} (h : e ∈ E) :
    bubbleVal E n e = n ⟨e, h⟩ := by
  simp [bubbleVal, h]

/-- The value of a current at its own bonds. -/
theorem bubbleVal_coe (E : Finset (Sym2 V)) (n : E → ℕ) (e : E) :
    bubbleVal E n (e : Sym2 V) = n e := by
  simp [bubbleVal]

/-- The value of a current outside its bond set is zero. -/
theorem bubbleVal_of_notMem (E : Finset (Sym2 V)) (n : E → ℕ) {e : Sym2 V} (h : e ∉ E) :
    bubbleVal E n e = 0 := by
  simp [bubbleVal, h]

/-- A bond with a positive value belongs to the bond set. -/
theorem mem_of_bubbleVal_pos (E : Finset (Sym2 V)) (n : E → ℕ) {e : Sym2 V}
    (h : 0 < bubbleVal E n e) : e ∈ E := by
  by_contra he
  rw [bubbleVal_of_notMem E n he] at h
  exact lt_irrefl 0 h

/-- Membership in the induced bond set. -/
theorem mem_bubbleInduced {E : Finset (Sym2 V)} {S : Finset V} {e : Sym2 V} :
    e ∈ bubbleInduced E S ↔ e ∈ E ∧ ∀ v ∈ e, v ∈ S := by
  simp only [bubbleInduced, Finset.mem_filter, Finset.subset_iff, Sym2.mem_toFinset]

/-- The induced bond set is a subset of the bond set. -/
theorem bubbleInduced_subset (E : Finset (Sym2 V)) (S : Finset V) : bubbleInduced E S ⊆ E :=
  Finset.filter_subset _ _

/-- The induced bond set is monotone in the vertex set. -/
theorem bubbleInduced_mono (E : Finset (Sym2 V)) {S T : Finset V} (h : S ⊆ T) :
    bubbleInduced E S ⊆ bubbleInduced E T := by
  intro e he
  rw [mem_bubbleInduced] at he ⊢
  exact ⟨he.1, fun v hv ↦ h (he.2 v hv)⟩

/-- Bonds induced by a vertex set are non-diagonal and inside it, when `E` is non-diagonal. -/
theorem bubbleInduced_valid {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (S : Finset V) :
    ∀ e ∈ bubbleInduced E S, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S := by
  intro e he
  rw [mem_bubbleInduced] at he
  exact ⟨hE e he.1, he.2⟩

omit [DecidableEq V] in
/-- Without an event, `Z^A[true]` is the current sum `Z^A` of the library. -/
theorem bubbleCurrentSum_true (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Set V) :
    bubbleCurrentSum E J A (fun _ ↦ True) = currentSum E J A := by
  simp only [bubbleCurrentSum, currentSum, and_true]

omit [DecidableEq V] in
/-- An event as a `0/1` weight: `Z^A[P] = Z^A[1_P]`. -/
theorem bubbleCurrentSum_eq_exp (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Set V)
    (P : (E → ℕ) → Prop) :
    bubbleCurrentSum E J A P =
      bubbleCurrentExp E J A (Set.indicator {n : E → ℕ | P n} fun _ ↦ 1) := by
  unfold bubbleCurrentSum bubbleCurrentExp
  refine tsum_congr fun n ↦ ?_
  by_cases h1 : currentSources E n = A <;> by_cases h2 : P n <;>
    simp [h1, h2]

/-- The terms of a weighted current sum are summable when the weight functional is bounded. -/
theorem summable_bubbleCurrentExp (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) (F : (E → ℕ) → ℝ) (C : ℝ) (hF : ∀ n, |F n| ≤ C) :
    Summable (Set.indicator {n : E → ℕ | currentSources E n = A}
      (fun n ↦ currentWeight E J n * F n)) := by
  refine Summable.indicator ?_ _
  refine Summable.of_norm_bounded ((summable_currentWeight E J hJ).mul_right C) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (currentWeight_nonneg E J hJ n)]
  exact mul_le_mul_of_nonneg_left (hF n) (currentWeight_nonneg E J hJ n)

/-- The terms of a current sum with an event are summable. -/
theorem summable_bubbleCurrentSum (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) (P : (E → ℕ) → Prop) :
    Summable (Set.indicator {n : E → ℕ | currentSources E n = A ∧ P n} (currentWeight E J)) :=
  (summable_currentWeight E J hJ).indicator _

omit [DecidableEq V] in
/-- Current sums with events are nonnegative. -/
theorem bubbleCurrentSum_nonneg (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) (P : (E → ℕ) → Prop) :
    0 ≤ bubbleCurrentSum E J A P :=
  tsum_nonneg fun n ↦ Set.indicator_nonneg (fun n _ ↦ currentWeight_nonneg E J hJ n) n

/-- Current sums are monotone in the event. -/
theorem bubbleCurrentSum_mono (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) {P Q : (E → ℕ) → Prop}
    (h : ∀ n, currentSources E n = A → P n → Q n) :
    bubbleCurrentSum E J A P ≤ bubbleCurrentSum E J A Q := by
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_bubbleCurrentSum E J hJ A P)
    (summable_bubbleCurrentSum E J hJ A Q)
  exact Set.indicator_le_indicator_of_subset (fun m hm ↦ by exact ⟨hm.1, h m hm.1 hm.2⟩)
    (fun m ↦ currentWeight_nonneg E J hJ m) n

/-- Splitting a current sum along an event: `Z^A[P] + Z^A[¬P] = Z^A`. -/
theorem bubbleCurrentSum_add_not (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) (P : (E → ℕ) → Prop) :
    bubbleCurrentSum E J A P + bubbleCurrentSum E J A (fun n ↦ ¬ P n) = currentSum E J A := by
  unfold bubbleCurrentSum currentSum
  rw [← (summable_bubbleCurrentSum E J hJ A P).tsum_add
    (summable_bubbleCurrentSum E J hJ A fun n ↦ ¬ P n)]
  refine tsum_congr fun n ↦ ?_
  by_cases h1 : currentSources E n = A <;> by_cases h2 : P n <;>
    simp [h1, h2]

omit [DecidableEq V] in
/-- Two events that agree on the currents with sources `A` have the same current sum. -/
theorem bubbleCurrentSum_congr (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Set V)
    {P Q : (E → ℕ) → Prop} (h : ∀ n, currentSources E n = A → (P n ↔ Q n)) :
    bubbleCurrentSum E J A P = bubbleCurrentSum E J A Q := by
  unfold bubbleCurrentSum
  refine tsum_congr fun n ↦ ?_
  by_cases h1 : currentSources E n = A
  · by_cases h2 : P n
    · have h3 : Q n := (h n h1).1 h2
      simp [h1, h2, h3]
    · have h3 : ¬ Q n := fun hq ↦ h2 ((h n h1).2 hq)
      simp [h1, h2, h3]
  · simp [h1]

/-- Points of the plane are connected to the plane. -/
theorem bubbleConnH_of_mem (E : Finset (Sym2 V)) (θ : V → V) (L : Finset V) {H : Finset V}
    (n : E → ℕ) {z : V} (hz : z ∈ H) : bubbleConnH E θ L H n z :=
  ⟨z, hz, SimpleGraph.Reachable.refl z⟩

/-- Membership in the random set `S_U(n)`. -/
theorem mem_bubbleFree {E : Finset (Sym2 V)} {θ : V → V} {L H U : Finset V} {n : E → ℕ}
    {z : V} : z ∈ bubbleFree E θ L H U n ↔ z ∈ U ∧ ¬ bubbleConnH E θ L H n z := by
  classical
  simp only [bubbleFree, Finset.mem_filter]

/-- The random set `S_U(n)` is a subset of `U`. -/
theorem bubbleFree_subset (E : Finset (Sym2 V)) (θ : V → V) (L H U : Finset V) (n : E → ℕ) :
    bubbleFree E θ L H U n ⊆ U := fun _ hz ↦ (mem_bubbleFree.1 hz).1

/-- The random set of a smaller set is the trace of the random set of a larger one. -/
theorem bubbleFree_inter (E : Finset (Sym2 V)) (θ : V → V) (L H : Finset V) {U U' : Finset V}
    (h : U' ⊆ U) (n : E → ℕ) :
    bubbleFree E θ L H U n ∩ U' = bubbleFree E θ L H U' n := by
  ext z
  simp only [Finset.mem_inter, mem_bubbleFree]
  constructor
  · rintro ⟨⟨_, h2⟩, h3⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h h1, h2⟩, h1⟩

/-- In a reflection structure the plane does not meet the mirror image of the left part. -/
theorem bubbleRS_disjoint_plane_image {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V}
    {L H : Finset V} (hRS : BubbleRS Vs E θ L H) : Disjoint H (L.image θ) := by
  rw [Finset.disjoint_left]
  intro h hH hI
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hI
  have h1 : θ (θ l) = θ l := hRS.fixed _ hH
  rw [hRS.invol l] at h1
  exact Finset.disjoint_left.1 hRS.disjoint_plane hl (h1 ▸ hH)

/-- In a reflection structure the reflection preserves the vertex set. -/
theorem bubbleRS_map_verts {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V}
    {L H : Finset V} (hRS : BubbleRS Vs E θ L H) {v : V} (hv : v ∈ Vs) : θ v ∈ Vs := by
  rw [hRS.verts] at hv ⊢
  simp only [Finset.mem_union, Finset.mem_image] at hv ⊢
  rcases hv with (hv | hv) | ⟨l, hl, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inl (Or.inr (by rwa [hRS.fixed v hv]))
  · exact Or.inl (Or.inl (by rwa [hRS.invol l]))

/-! ### Linearity of weighted current sums and the bridge to spin correlations -/

/-- Weighted current sums are additive on bounded weight functionals. -/
theorem bubbleCurrentExp_add (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A : Set V) (F G : (E → ℕ) → ℝ) (C D : ℝ) (hF : ∀ n, |F n| ≤ C) (hG : ∀ n, |G n| ≤ D) :
    bubbleCurrentExp E J A (fun n ↦ F n + G n) =
      bubbleCurrentExp E J A F + bubbleCurrentExp E J A G := by
  unfold bubbleCurrentExp
  rw [← (summable_bubbleCurrentExp E J hJ A F C hF).tsum_add
    (summable_bubbleCurrentExp E J hJ A G D hG)]
  refine tsum_congr fun n ↦ ?_
  by_cases h : currentSources E n = A <;> simp [h, mul_add]

omit [DecidableEq V] in
/-- Weighted current sums commute with multiplication by a constant. -/
theorem bubbleCurrentExp_const_mul (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Set V) (c : ℝ)
    (F : (E → ℕ) → ℝ) :
    bubbleCurrentExp E J A (fun n ↦ c * F n) = c * bubbleCurrentExp E J A F := by
  unfold bubbleCurrentExp
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  by_cases h : currentSources E n = A
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte]
    ring
  · simp [h]

/-- Weighted current sums commute with finite sums of bounded weight functionals. -/
theorem bubbleCurrentExp_finset_sum {ι : Type*} (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) (s : Finset ι) (F : ι → (E → ℕ) → ℝ) (C : ℝ)
    (hF : ∀ i ∈ s, ∀ n, |F i n| ≤ C) :
    bubbleCurrentExp E J A (fun n ↦ ∑ i ∈ s, F i n) = ∑ i ∈ s, bubbleCurrentExp E J A (F i) := by
  unfold bubbleCurrentExp
  rw [← Summable.tsum_finsetSum fun i hi ↦ summable_bubbleCurrentExp E J hJ A (F i) C (hF i hi)]
  refine tsum_congr fun n ↦ ?_
  by_cases h : currentSources E n = A <;> simp [h, Finset.mul_sum]

/-- Weighted current sums are monotone on bounded weight functionals. -/
theorem bubbleCurrentExp_mono (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e)
    (A : Set V) (F G : (E → ℕ) → ℝ) (C D : ℝ) (hF : ∀ n, |F n| ≤ C) (hG : ∀ n, |G n| ≤ D)
    (h : ∀ n, currentSources E n = A → F n ≤ G n) :
    bubbleCurrentExp E J A F ≤ bubbleCurrentExp E J A G := by
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_bubbleCurrentExp E J hJ A F C hF)
    (summable_bubbleCurrentExp E J hJ A G D hG)
  by_cases hn : currentSources E n = A
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hn, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (h n hn) (currentWeight_nonneg E J hJ n)
  · simp [hn]

omit [DecidableEq V] in
/-- The sourceless current sum with the constant weight `1` is `Z^∅`. -/
theorem bubbleCurrentExp_one (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Set V) :
    bubbleCurrentExp E J A (fun _ ↦ 1) = currentSum E J A := by
  simp only [bubbleCurrentExp, currentSum, mul_one]

omit [DecidableEq V] in
/-- The mean of the indicator of an event is the ratio `Z^∅[P] / Z^∅`. -/
theorem bubbleMean_indicator (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (P : (E → ℕ) → Prop) :
    bubbleMean E J (Set.indicator {n : E → ℕ | P n} fun _ ↦ 1) =
      bubbleCurrentSum E J ∅ P / currentSum E J ∅ := by
  rw [bubbleMean, bubbleCurrentSum_eq_exp]

/-- A two-point correlation as a ratio of current sums, with the sources written as a
symmetric difference: `⟨σ_a σ_b⟩ = Z^{{a} Δ {b}} / Z^∅` (also when `a = b`). -/
theorem bubble_graphGibbs_pair (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {a b : V}
    (ha : a ∈ Vs) (hb : b ∈ Vs) :
    graphGibbs Vs E J (fun S ↦ spin S a * spin S b) =
      currentSum E J (symmDiff ({a} : Set V) {b}) / currentSum E J ∅ := by
  have hf : (fun S : Finset V ↦ spin S a * spin S b) =
      fun S ↦ ∏ v ∈ symmDiff ({a} : Finset V) {b}, spin S v := by
    funext S
    rw [← prod_spin_mul_prod_spin, Finset.prod_singleton, Finset.prod_singleton]
  have hsub : symmDiff ({a} : Finset V) {b} ⊆ Vs := by
    intro v hv
    rcases Finset.mem_symmDiff.1 hv with ⟨h, -⟩ | ⟨h, -⟩
    · rwa [Finset.mem_singleton.1 h]
    · rwa [Finset.mem_singleton.1 h]
  rw [hf, graphGibbs_prod_spin_eq Vs E J hE hJ _ hsub, Finset.coe_symmDiff,
    Finset.coe_singleton, Finset.coe_singleton]

/-- Two-point correlations are at most `1` in absolute value. -/
theorem bubble_abs_graphGibbs_pair_le_one (Vs : Finset V) (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (a b : V) :
    |graphGibbs Vs E J (fun S ↦ spin S a * spin S b)| ≤ 1 := by
  have hf : (fun S : Finset V ↦ spin S a * spin S b) =
      fun S ↦ ∏ v ∈ symmDiff ({a} : Finset V) {b}, spin S v := by
    funext S
    rw [← prod_spin_mul_prod_spin, Finset.prod_singleton, Finset.prod_singleton]
  rw [hf]
  exact abs_graphGibbs_prod_spin_le_one Vs E J _

/-- Two-point correlations are nonnegative for ferromagnetic couplings. -/
theorem bubble_graphGibbs_pair_nonneg (Vs : Finset V) (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hE : ∀ e ∈ E, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Vs) (hJ : ∀ e ∈ E, 0 ≤ J e) {a b : V}
    (ha : a ∈ Vs) (hb : b ∈ Vs) : 0 ≤ graphGibbs Vs E J (fun S ↦ spin S a * spin S b) := by
  rw [bubble_graphGibbs_pair Vs E J hE hJ ha hb]
  exact div_nonneg (currentSum_nonneg E J hJ _) (currentSum_empty_pos E J hJ).le

/-- The functional of Lemma 2.5 is bounded by `1`. -/
theorem abs_bubbleLocalCorr_le_one (E : Finset (Sym2 V)) (θ : V → V) (L H U : Finset V) (β : ℝ)
    (o x y : V) (n : E → ℕ) : |bubbleLocalCorr E θ L H U β o x y n| ≤ 1 := by
  classical
  unfold bubbleLocalCorr
  rw [Set.indicator_apply]
  split_ifs
  · exact bubble_abs_graphGibbs_pair_le_one _ _ _ _ _
  · simp

/-- In a reflection structure a point of the left part is not its own mirror image. -/
theorem bubbleRS_ne_image {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V}
    {L H : Finset V} (hRS : BubbleRS Vs E θ L H) {a b : V} (ha : a ∈ L) (hb : b ∈ L) :
    a ≠ θ b := fun h ↦
  Finset.disjoint_left.1 hRS.disjoint_image ha (h ▸ Finset.mem_image_of_mem θ hb)

/-- In a reflection structure the left part lies in the vertex set. -/
theorem bubbleRS_left_subset {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V}
    {L H : Finset V} (hRS : BubbleRS Vs E θ L H) : L ⊆ Vs := by
  rw [hRS.verts]
  exact Finset.subset_union_left.trans Finset.subset_union_left

/-- In a reflection structure the plane lies in the vertex set. -/
theorem bubbleRS_plane_subset {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V}
    {L H : Finset V} (hRS : BubbleRS Vs E θ L H) : H ⊆ Vs := by
  rw [hRS.verts]
  exact Finset.subset_union_right.trans Finset.subset_union_left

end Ising3D
