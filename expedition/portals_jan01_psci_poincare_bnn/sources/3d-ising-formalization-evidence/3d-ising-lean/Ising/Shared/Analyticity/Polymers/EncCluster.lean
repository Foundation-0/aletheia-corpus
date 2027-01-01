import Ising.Shared.Analyticity.Polymers.EncDefs

/-!
# Stage F of the Ott route: combinatorics of the clusters (F0)

Properties of `ottEnc_badOf` and `ottEnc_clusterOf` for an arbitrary set `bad` of non-good boxes:

* `ottEnc_mem_badOf`: `Bad(Δ)` consists of the seeds and of the boxes of `bad` joined by a
  ∗-path inside `bad` to a box of `bad` equal or ∗-adjacent to a seed;
* `ottEnc_clusterOf_subset`, `ottEnc_clusterOf_empty`: `C_Δ ⊆ LL` and `C_∅ = ∅`;
* `ottEnc_clusterOf_biUnion` (**F0**): `C_Δ = ⋃_{x ∈ Δ} C_{x}`;
* `ottEnc_mem_clusterOf_self` (**F0**): `x ∈ C_{x}`;
* `ottEnc_clusterOf_connected` (**F0**): `C_{x}` is ∗-connected;
* `ottEnc_card_clusterOf_le`: `|C_Δ| ≤ 125 |Bad(Δ)|` in the non-giant case.
-/

namespace Ising3D

/-- The non-good boxes are space-time boxes. -/
theorem ottEnc_notGood_subset (l S L K N M : ℕ) (ν : OttNoise) :
    ottEnc_notGood l S L K N M ν ⊆ ottBox_boxes N M :=
  Finset.filter_subset _ _

/-- The cluster is a set of block indices of the coarse lattice. -/
theorem ottEnc_clusterOf_subset (N M : ℕ) (bad : Finset (Site × ℕ)) (Δ : Finset Site) :
    ottEnc_clusterOf N M bad Δ ⊆ ottBox_coarse N := by
  unfold ottEnc_clusterOf
  split_ifs
  · exact subset_rfl
  · exact Finset.filter_subset _ _

/-- The iterated growth only adds boxes: `A ⊆ grow^[n] A`. -/
theorem ottEnc_subset_iterate_grow (bad A : Finset (Site × ℕ)) (n : ℕ) :
    A ⊆ (ottEnc_grow bad)^[n] A := by
  induction n with
  | zero => exact subset_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans Finset.subset_union_left

/-- The iterated growth of a subset of `bad` stays inside `bad`. -/
theorem ottEnc_iterate_grow_subset {bad A : Finset (Site × ℕ)} (hA : A ⊆ bad) (n : ℕ) :
    (ottEnc_grow bad)^[n] A ⊆ bad := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.union_subset ih (Finset.filter_subset _ _)

/-- Stabilisation of the growth: after `n` rounds, either the growth has stopped or the grown
set has at least `n` boxes. -/
theorem ottEnc_iterate_grow_stable (bad A : Finset (Site × ℕ)) (n : ℕ) :
    ottEnc_grow bad ((ottEnc_grow bad)^[n] A) = (ottEnc_grow bad)^[n] A ∨
      n ≤ ((ottEnc_grow bad)^[n] A).card := by
  induction n with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h' : ottEnc_grow bad ((ottEnc_grow bad)^[n] A) = (ottEnc_grow bad)^[n] A
    · left
      rw [h', h']
    · right
      have hss : (ottEnc_grow bad)^[n] A ⊂ ottEnc_grow bad ((ottEnc_grow bad)^[n] A) :=
        Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, Ne.symm h'⟩
      have hlt := Finset.card_lt_card hss
      rcases ih with h | h
      · exact absurd h h'
      · omega

/-- After `|bad|` rounds the grown set is closed under passing to a ∗-adjacent box of `bad`. -/
theorem ottEnc_iterate_grow_closed {bad A : Finset (Site × ℕ)} (hA : A ⊆ bad)
    {a a' : Site × ℕ} (ha : a ∈ (ottEnc_grow bad)^[bad.card] A) (h : ottBox_stGraph.Adj a a')
    (ha' : a' ∈ bad) : a' ∈ (ottEnc_grow bad)^[bad.card] A := by
  rcases ottEnc_iterate_grow_stable bad A bad.card with hs | hs
  · rw [← hs]
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha', a, ha, h⟩)
  · rw [Finset.eq_of_subset_of_card_le (ottEnc_iterate_grow_subset hA bad.card) hs]
    exact ha'

/-- Every box reached by the iterated growth is joined to a box of the starting set by a
∗-path whose later boxes lie in `bad`. -/
theorem ottEnc_exists_of_mem_iterate_grow {bad A : Finset (Site × ℕ)} (n : ℕ) {b : Site × ℕ}
    (hb : b ∈ (ottEnc_grow bad)^[n] A) :
    ∃ b₀ ∈ A, Relation.ReflTransGen (fun a a' ↦ ottBox_stGraph.Adj a a' ∧ a' ∈ bad) b₀ b := by
  induction n generalizing b with
  | zero => exact ⟨b, hb, Relation.ReflTransGen.refl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hb
    rcases Finset.mem_union.1 hb with hb | hb
    · exact ih hb
    · obtain ⟨hbad, a, ha, hab⟩ := Finset.mem_filter.1 hb
      obtain ⟨b₀, hb₀, hr⟩ := ih ha
      exact ⟨b₀, hb₀, hr.tail ⟨hab, hbad⟩⟩

/-- **Path characterisation of `Bad(Δ)`.** A box belongs to `Bad(Δ)` iff it is a seed, or it is a
box of `bad` joined by a ∗-path of boxes of `bad` to a box of `bad` that is a seed or ∗-adjacent
to a seed (the `|bad|` rounds of `ottEnc_grow` exhaust the components). -/
theorem ottEnc_mem_badOf {M : ℕ} {bad : Finset (Site × ℕ)} {Δ : Finset Site} {b : Site × ℕ} :
    b ∈ ottEnc_badOf M bad Δ ↔ b ∈ ottEnc_seeds M Δ ∨
      ∃ b₀ ∈ bad, (∃ s ∈ ottEnc_seeds M Δ, s = b₀ ∨ ottBox_stGraph.Adj s b₀) ∧
        Relation.ReflTransGen (fun a a' ↦ ottBox_stGraph.Adj a a' ∧ a' ∈ bad) b₀ b := by
  unfold ottEnc_badOf
  rw [Finset.mem_union]
  refine or_congr Iff.rfl ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨b₀, hb₀, hr⟩ := ottEnc_exists_of_mem_iterate_grow _ hb
    obtain ⟨hb₀bad, hs⟩ := Finset.mem_filter.1 hb₀
    exact ⟨b₀, hb₀bad, hs, hr⟩
  · obtain ⟨b₀, hb₀, hs, hr⟩ := hb
    have hA : (bad.filter fun b ↦ ∃ s ∈ ottEnc_seeds M Δ, s = b ∨ ottBox_stGraph.Adj s b) ⊆
        bad := Finset.filter_subset _ _
    have hb₀A : b₀ ∈ bad.filter fun b ↦ ∃ s ∈ ottEnc_seeds M Δ, s = b ∨
        ottBox_stGraph.Adj s b := Finset.mem_filter.2 ⟨hb₀, hs⟩
    have h0 := ottEnc_subset_iterate_grow bad _ bad.card hb₀A
    induction hr with
    | refl => exact h0
    | tail _ hst ih => exact ottEnc_iterate_grow_closed hA ih hst.1 hst.2

/-- `C_∅ = ∅`. -/
theorem ottEnc_clusterOf_empty (N M : ℕ) (bad : Finset (Site × ℕ)) :
    ottEnc_clusterOf N M bad ∅ = ∅ := by
  have hgrow : ∀ n : ℕ, (ottEnc_grow bad)^[n] ∅ = ∅ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [ottEnc_grow]
  have hbad : ottEnc_badOf M bad ∅ = ∅ := by
    simp [ottEnc_badOf, ottEnc_seeds, hgrow]
  simp [ottEnc_clusterOf, ottEnc_giantOf, hbad]

/-- `Bad(Δ) = ⋃_{x ∈ Δ} Bad({x})`, elementwise. -/
theorem ottEnc_mem_badOf_iff_exists {M : ℕ} {bad : Finset (Site × ℕ)} {Δ : Finset Site}
    {b : Site × ℕ} : b ∈ ottEnc_badOf M bad Δ ↔ ∃ x ∈ Δ, b ∈ ottEnc_badOf M bad {x} := by
  simp only [ottEnc_mem_badOf, ottEnc_seeds, Finset.mem_product, Finset.mem_singleton]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨b₀, hb₀, ⟨s, ⟨hs1, hs2⟩, hs⟩, hr⟩)
    · exact ⟨b.1, h1, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨s.1, hs1, Or.inr ⟨b₀, hb₀, ⟨s, ⟨rfl, hs2⟩, hs⟩, hr⟩⟩
  · rintro ⟨x, hx, ⟨h1, h2⟩ | ⟨b₀, hb₀, ⟨s, ⟨hs1, hs2⟩, hs⟩, hr⟩⟩
    · exact Or.inl ⟨h1 ▸ hx, h2⟩
    · exact Or.inr ⟨b₀, hb₀, ⟨s, ⟨hs1 ▸ hx, hs2⟩, hs⟩, hr⟩

/-- The giant event for `Δ` is the union of the giant events for the blocks of `Δ`. -/
theorem ottEnc_giantOf_iff_exists {M : ℕ} {bad : Finset (Site × ℕ)} {Δ : Finset Site} :
    ottEnc_giantOf M bad Δ ↔ ∃ x ∈ Δ, ottEnc_giantOf M bad {x} := by
  unfold ottEnc_giantOf
  constructor
  · rintro ⟨b, hb, h2⟩
    obtain ⟨x, hx, hbx⟩ := ottEnc_mem_badOf_iff_exists.1 hb
    exact ⟨x, hx, b, hbx, h2⟩
  · rintro ⟨x, hx, b, hbx, h2⟩
    exact ⟨b, ottEnc_mem_badOf_iff_exists.2 ⟨x, hx, hbx⟩, h2⟩

/-- **F0 (union).** `C_Δ = ⋃_{x ∈ Δ} C_{x}`. -/
theorem ottEnc_clusterOf_biUnion (N M : ℕ) (bad : Finset (Site × ℕ)) (Δ : Finset Site) :
    ottEnc_clusterOf N M bad Δ = Δ.biUnion fun x ↦ ottEnc_clusterOf N M bad {x} := by
  by_cases hg : ottEnc_giantOf M bad Δ
  · obtain ⟨x, hx, hgx⟩ := ottEnc_giantOf_iff_exists.1 hg
    apply Finset.Subset.antisymm
    · intro j hj
      simp only [ottEnc_clusterOf, hg, ↓reduceIte] at hj
      refine Finset.mem_biUnion.2 ⟨x, hx, ?_⟩
      simp only [ottEnc_clusterOf, hgx, ↓reduceIte]
      exact hj
    · refine Finset.biUnion_subset.2 fun y _ ↦ ?_
      simp only [ottEnc_clusterOf, hg, ↓reduceIte]
      exact ottEnc_clusterOf_subset N M bad {y}
  · have hgx : ∀ x ∈ Δ, ¬ottEnc_giantOf M bad {x} := fun x hx h ↦
      hg (ottEnc_giantOf_iff_exists.2 ⟨x, hx, h⟩)
    ext j
    simp only [Finset.mem_biUnion, ottEnc_clusterOf, hg, ↓reduceIte, Finset.mem_filter]
    constructor
    · rintro ⟨hj, b, hb, hjb⟩
      obtain ⟨x, hx, hbx⟩ := ottEnc_mem_badOf_iff_exists.1 hb
      refine ⟨x, hx, ?_⟩
      simp only [hgx x hx, ↓reduceIte, Finset.mem_filter]
      exact ⟨hj, b, hbx, hjb⟩
    · rintro ⟨x, hx, hj⟩
      simp only [hgx x hx, ↓reduceIte, Finset.mem_filter] at hj
      obtain ⟨hj, b, hbx, hjb⟩ := hj
      exact ⟨hj, b, ottEnc_mem_badOf_iff_exists.2 ⟨x, hx, hbx⟩, hjb⟩

/-- **F0 (membership).** `x ∈ C_{x}` for every block `x` of the coarse lattice. -/
theorem ottEnc_mem_clusterOf_self {N M : ℕ} (bad : Finset (Site × ℕ)) {x : Site}
    (hx : x ∈ ottBox_coarse N) : x ∈ ottEnc_clusterOf N M bad {x} := by
  have hseed : (x, M) ∈ ottEnc_badOf M bad {x} :=
    Finset.mem_union_left _ (by simp [ottEnc_seeds])
  unfold ottEnc_clusterOf
  split_ifs
  · exact hx
  · exact Finset.mem_filter.2 ⟨hx, (x, M), hseed, ottBlock_self_mem_ball x 2⟩

/-- Two sites `y`, `z` of a set `S` are joined by a ∗-path inside `S` as soon as `S` contains every
site lying coordinatewise between `y` and `z` (induction on the `ℓ¹` distance, stepping
diagonally towards `z`). -/
theorem ottEnc_starGraph_reachable (S : Set Site) (n : ℕ) :
    ∀ (y z : Site) (hy : y ∈ S) (hz : z ∈ S), ∑ i, (y i - z i).natAbs ≤ n →
      (∀ w : Site, (∀ i, min (y i) (z i) ≤ w i ∧ w i ≤ max (y i) (z i)) → w ∈ S) →
      (ottBox_starGraph.induce S).Reachable ⟨y, hy⟩ ⟨z, hz⟩ := by
  induction n with
  | zero =>
    intro y z hy hz hn _
    have hyz : y = z := funext fun i ↦ by
      have := Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hn) i (Finset.mem_univ i)
      omega
    subst hyz
    exact SimpleGraph.Reachable.refl _
  | succ n ih =>
    intro y z hy hz hn hS
    by_cases hyz : y = z
    · subst hyz
      exact SimpleGraph.Reachable.refl _
    obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ z i := by
      by_contra h
      push Not at h
      exact hyz (funext h)
    let y' : Site := fun i ↦ if y i < z i then y i + 1 else if z i < y i then y i - 1 else y i
    have hy'i : ∀ i, y' i = if y i < z i then y i + 1 else if z i < y i then y i - 1 else y i :=
      fun i ↦ rfl
    have hbet : ∀ i, min (y i) (z i) ≤ y' i ∧ y' i ≤ max (y i) (z i) := fun i ↦ by
      rw [hy'i]
      split_ifs <;> omega
    have hy' : y' ∈ S := hS y' hbet
    have hadj : ottBox_starGraph.Adj y y' := by
      refine ⟨fun h ↦ ?_, fun i ↦ ?_⟩
      · have h' := congrFun h i₀
        rw [hy'i] at h'
        split_ifs at h' <;> omega
      · rw [hy'i, abs_le]
        split_ifs <;> constructor <;> omega
    have hlt : ∑ i, (y' i - z i).natAbs < ∑ i, (y i - z i).natAbs := by
      apply Finset.sum_lt_sum
      · intro i _
        rw [hy'i]
        split_ifs <;> omega
      · refine ⟨i₀, Finset.mem_univ _, ?_⟩
        rw [hy'i]
        split_ifs <;> omega
    have hS' : ∀ w : Site, (∀ i, min (y' i) (z i) ≤ w i ∧ w i ≤ max (y' i) (z i)) → w ∈ S :=
      fun w hw ↦ hS w fun i ↦ by
        have h1 := hw i
        have h2 := hbet i
        omega
    have hstep : (ottBox_starGraph.induce S).Adj ⟨y, hy⟩ ⟨y', hy'⟩ := SimpleGraph.induce_adj.2 hadj
    exact hstep.reachable.trans (ih y' z hy' hz (by omega) hS')

/-- The coarse lattice contains every site lying coordinatewise between two of its sites. -/
theorem ottEnc_mem_coarse_of_between {N : ℕ} {y z w : Site} (hy : y ∈ ottBox_coarse N)
    (hz : z ∈ ottBox_coarse N) (hw : ∀ i, min (y i) (z i) ≤ w i ∧ w i ≤ max (y i) (z i)) :
    w ∈ ottBox_coarse N := by
  simp only [ottBox_coarse, box, Fintype.mem_piFinset, Finset.mem_Ico] at hy hz ⊢
  intro i
  have h1 := hy i
  have h2 := hz i
  have h3 := hw i
  omega

/-- A sup-norm ball contains every site lying coordinatewise between two of its sites. -/
theorem ottEnc_mem_ball_of_between {p y z w : Site} {r : ℕ} (hy : y ∈ ottBlock_ball p r)
    (hz : z ∈ ottBlock_ball p r) (hw : ∀ i, min (y i) (z i) ≤ w i ∧ w i ≤ max (y i) (z i)) :
    w ∈ ottBlock_ball p r := by
  rw [ottBlock_mem_ball] at hy hz ⊢
  intro i
  have h1 := abs_le.1 (hy i)
  have h2 := abs_le.1 (hz i)
  have h3 := hw i
  rw [abs_le]
  constructor <;> omega

/-- The blocks of two ∗-adjacent space-time boxes are within sup-distance `2`. -/
theorem ottEnc_mem_ball_of_adj {c c' : Site × ℕ} (h : ottBox_stGraph.Adj c c') :
    c.1 ∈ ottBlock_ball c'.1 2 :=
  ottBlock_mem_ball.2 fun i ↦ by
    have h1 := abs_le.1 (h.2.1 i)
    rw [abs_le]
    constructor <;> push_cast <;> omega

/-- **F0 (connectedness).** If `bad` consists of space-time boxes, then for every block `x` of the
coarse lattice the cluster `C_{x}` is ∗-connected. -/
theorem ottEnc_clusterOf_connected {N M : ℕ} {bad : Finset (Site × ℕ)}
    (hbad : bad ⊆ ottBox_boxes N M) {x : Site} (hx : x ∈ ottBox_coarse N) :
    (ottBox_starGraph.induce (ottEnc_clusterOf N M bad {x} : Set Site)).Connected := by
  have hxC : x ∈ ottEnc_clusterOf N M bad {x} := ottEnc_mem_clusterOf_self bad hx
  suffices h : ∀ (j : Site) (hj : j ∈ (ottEnc_clusterOf N M bad {x} : Set Site)),
      (ottBox_starGraph.induce (ottEnc_clusterOf N M bad {x} : Set Site)).Reachable
        ⟨x, hxC⟩ ⟨j, hj⟩ by
    rw [SimpleGraph.connected_iff]
    exact ⟨fun u v ↦ (h u u.2).symm.trans (h v v.2), ⟨⟨x, hxC⟩⟩⟩
  by_cases hg : ottEnc_giantOf M bad {x}
  · have hC : ottEnc_clusterOf N M bad {x} = ottBox_coarse N := by
      simp only [ottEnc_clusterOf, hg, ↓reduceIte]
    intro j hj
    have hj' : j ∈ ottBox_coarse N := hC ▸ hj
    refine ottEnc_starGraph_reachable _ _ x j hxC hj le_rfl fun w hw ↦ ?_
    rw [Finset.mem_coe, hC]
    exact ottEnc_mem_coarse_of_between hx hj' hw
  have hmem : ∀ w, w ∈ ottEnc_clusterOf N M bad {x} ↔
      w ∈ ottBox_coarse N ∧ ∃ b ∈ ottEnc_badOf M bad {x}, w ∈ ottBlock_ball b.1 2 := by
    intro w
    simp only [ottEnc_clusterOf, hg, ↓reduceIte, Finset.mem_filter]
  have hproj : ∀ b ∈ ottEnc_badOf M bad {x}, b.1 ∈ ottEnc_clusterOf N M bad {x} := by
    intro b hb
    refine (hmem b.1).2 ⟨?_, b, hb, ottBlock_self_mem_ball _ _⟩
    rcases ottEnc_mem_badOf.1 hb with hb | ⟨b₀, hb₀, -, hr⟩
    · simp only [ottEnc_seeds, Finset.mem_product, Finset.mem_singleton] at hb
      rw [hb.1]
      exact hx
    · have hbb : b ∈ bad := by
        rcases hr.cases_tail with h | ⟨c, -, hc⟩
        · rw [h]
          exact hb₀
        · exact hc.2
      exact (Finset.mem_product.1 (hbad hbb)).1
  have hloc : ∀ b (hb : b ∈ ottEnc_badOf M bad {x}) (y : Site)
      (hy : y ∈ (ottEnc_clusterOf N M bad {x} : Set Site)), y ∈ ottBlock_ball b.1 2 →
      (ottBox_starGraph.induce (ottEnc_clusterOf N M bad {x} : Set Site)).Reachable
        ⟨b.1, hproj b hb⟩ ⟨y, hy⟩ := by
    intro b hb y hy hyb
    refine ottEnc_starGraph_reachable _ _ b.1 y (hproj b hb) hy le_rfl fun w hw ↦ ?_
    refine (hmem w).2 ⟨ottEnc_mem_coarse_of_between ((hmem _).1 (hproj b hb)).1
      ((hmem y).1 hy).1 hw, b, hb, ottEnc_mem_ball_of_between (ottBlock_self_mem_ball _ _) hyb hw⟩
  have hreach : ∀ b (hb : b ∈ ottEnc_badOf M bad {x}),
      (ottBox_starGraph.induce (ottEnc_clusterOf N M bad {x} : Set Site)).Reachable
        ⟨x, hxC⟩ ⟨b.1, hproj b hb⟩ := by
    intro b hb
    rcases ottEnc_mem_badOf.1 hb with hs | ⟨b₀, hb₀, ⟨s, hs, hsb⟩, hr⟩
    · simp only [ottEnc_seeds, Finset.mem_product, Finset.mem_singleton] at hs
      exact (hloc b hb x hxC (hs.1 ▸ ottBlock_self_mem_ball _ _)).symm
    · have hsx : s.1 = x := by
        simp only [ottEnc_seeds, Finset.mem_product, Finset.mem_singleton] at hs
        exact hs.1
      have hmemB : ∀ c, Relation.ReflTransGen (fun a a' ↦ ottBox_stGraph.Adj a a' ∧ a' ∈ bad)
          b₀ c → c ∈ ottEnc_badOf M bad {x} := fun c hc ↦
        ottEnc_mem_badOf.2 (Or.inr ⟨b₀, hb₀, ⟨s, hs, hsb⟩, hc⟩)
      have hclaim : ∀ c (hc : Relation.ReflTransGen
          (fun a a' ↦ ottBox_stGraph.Adj a a' ∧ a' ∈ bad) b₀ c),
          (ottBox_starGraph.induce (ottEnc_clusterOf N M bad {x} : Set Site)).Reachable
            ⟨x, hxC⟩ ⟨c.1, hproj c (hmemB c hc)⟩ := by
        intro c hc
        induction hc with
        | refl =>
          refine (hloc b₀ (hmemB b₀ .refl) x hxC ?_).symm
          rcases hsb with h | h
          · rw [← h, hsx]
            exact ottBlock_self_mem_ball _ _
          · rw [← hsx]
            exact ottEnc_mem_ball_of_adj h
        | tail hr' hst ih =>
          exact ih.trans (hloc _ (hmemB _ (hr'.tail hst)) _ (hproj _ (hmemB _ hr'))
            (ottEnc_mem_ball_of_adj hst.1)).symm
      exact hclaim b hr
  intro j hj
  obtain ⟨-, b, hb, hjb⟩ := (hmem j).1 hj
  exact (hreach b hb).trans (hloc b hb j hj hjb)

/-- In the non-giant case the cluster has at most `125 |Bad(Δ)|` blocks (`125 = 5³` blocks lie
within sup-distance `2` of a block). -/
theorem ottEnc_card_clusterOf_le {N M : ℕ} {bad : Finset (Site × ℕ)} {Δ : Finset Site}
    (h : ¬ottEnc_giantOf M bad Δ) :
    (ottEnc_clusterOf N M bad Δ).card ≤ 125 * (ottEnc_badOf M bad Δ).card := by
  have hsub : ottEnc_clusterOf N M bad Δ ⊆
      (ottEnc_badOf M bad Δ).biUnion fun b ↦ ottBlock_ball b.1 2 := by
    intro j hj
    simp only [ottEnc_clusterOf, h, ↓reduceIte] at hj
    obtain ⟨-, b, hb, hjb⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_biUnion.2 ⟨b, hb, hjb⟩
  calc (ottEnc_clusterOf N M bad Δ).card
      ≤ ((ottEnc_badOf M bad Δ).biUnion fun b ↦ ottBlock_ball b.1 2).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ b ∈ ottEnc_badOf M bad Δ, (ottBlock_ball b.1 2).card := Finset.card_biUnion_le
    _ = 125 * (ottEnc_badOf M bad Δ).card := by
        simp only [ottBlock_card_ball, Finset.sum_const, smul_eq_mul]
        ring

end Ising3D
