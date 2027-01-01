import Ising.Shared.Criticality.BubbleDivergence.ReflSwitch
import Ising.Shared.Criticality.BubbleDivergence.Lemma25Reduce

/-!
# Bubble divergence, stage S7b (L5, second half): conditioning on the cluster of the origin

`bubble_lemma25_cluster` (locked, to be proved): in a reflection structure, for `o, x ∈ L` and
`y ∈ L ∪ H`,

`Z^{o Δ x}[o ↮ H, y ↔ H] ≤ (Z^{o Δ x} - Z^{o, θ x}) ⟨σ_y σ_{θ y}⟩`.

These are the steps (2.25)–(2.27) of Duminil-Copin–Panis: conditioning on the set `C(o)` (the
fold cluster of `o` and its mirror image), the factorisation
`Z^{o Δ x}[C(o) = S, y ↔ H] = Z^{o Δ x}[C(o) = S] · Z^∅_{Vs \ S}[y ↔ H] / Z^∅_{Vs \ S}`,
Lemma 2.4 on the reflection structure induced on `Vs \ S` (`bubble_connH_currentSum`),
Griffiths' inequality, and `bubble_notConnH_currentSum`.
-/

open Filter Topology

namespace Ising3D

variable {V : Type*} [DecidableEq V] {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V}
  {L H : Finset V}

/-! ### Current sums: impossible events and decomposition along a finite-valued function -/

omit [DecidableEq V] in
/-- An impossible event has current sum zero. -/
theorem bubbleCluster_currentSum_false (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (A : Set V) :
    bubbleCurrentSum E J A (fun _ ↦ False) = 0 := by
  simp [bubbleCurrentSum]

/-- Decomposition of a current sum along the values of a function of the current that takes
its values in a finite set. -/
theorem bubbleCluster_currentSum_fiberwise {ι : Type*} [DecidableEq ι] (E : Finset (Sym2 V))
    (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J e) (A : Set V) (P : (E → ℕ) → Prop)
    (c : (E → ℕ) → ι) (T : Finset ι) (hc : ∀ n, c n ∈ T) :
    bubbleCurrentSum E J A P =
      ∑ i ∈ T, bubbleCurrentSum E J A (fun n ↦ P n ∧ c n = i) := by
  unfold bubbleCurrentSum
  rw [← Summable.tsum_finsetSum fun i _ ↦
    summable_bubbleCurrentSum E J hJ A fun n ↦ P n ∧ c n = i]
  refine tsum_congr fun n ↦ ?_
  by_cases h : currentSources E n = A ∧ P n
  · have h1 : ∀ i ∈ T,
        Set.indicator {n : E → ℕ | currentSources E n = A ∧ P n ∧ c n = i}
          (currentWeight E J) n = if c n = i then currentWeight E J n else 0 := by
      intro i _
      by_cases hi : c n = i <;> simp [h.1, h.2, hi]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq, Set.indicator_of_mem (by exact h)]
    simp only [hc n, ↓reduceIte]
  · have h1 : ∀ i ∈ T,
        Set.indicator {n : E → ℕ | currentSources E n = A ∧ P n ∧ c n = i}
          (currentWeight E J) n = 0 := fun i _ ↦
      Set.indicator_of_notMem (fun hm : currentSources E n = A ∧ P n ∧ c n = i ↦
        h ⟨hm.1, hm.2.1⟩) _
    rw [Finset.sum_eq_zero h1, Set.indicator_of_notMem (by exact h)]

/-! ### The cluster of the origin -/

/-- For a current on bonds that avoid a `θ`-invariant set `S`, the fold graph does not see the
points of `L` in `S`. -/
theorem bubbleCluster_foldGraph_sdiff (E' : Finset (Sym2 V)) (θ : V → V) (L S : Finset V)
    (m : E' → ℕ) (hS : ∀ w, θ w ∈ S ↔ w ∈ S) (hE' : ∀ e ∈ E', ∀ v ∈ e, v ∉ S) :
    bubbleFoldGraph E' θ (L \ S) m = bubbleFoldGraph E' θ L m := by
  ext u v
  rw [bubbleReduce_foldGraph_adj, bubbleReduce_foldGraph_adj]
  constructor
  · rintro ⟨⟨hL, hpos⟩, hne⟩
    exact ⟨⟨hL.imp (fun h ↦ (Finset.mem_sdiff.1 h).1) (fun h ↦ (Finset.mem_sdiff.1 h).1),
      hpos⟩, hne⟩
  · rintro ⟨⟨hL, hpos⟩, hne⟩
    have hu : u ∉ S ∧ v ∉ S := by
      rcases hpos with h | h
      · have h' := hE' _ (mem_of_bubbleVal_pos E' m h)
        exact ⟨h' u (Sym2.mem_mk_left _ _), h' v (Sym2.mem_mk_right _ _)⟩
      · have h' := hE' _ (mem_of_bubbleVal_pos E' m h)
        exact ⟨fun hu ↦ h' (θ u) (Sym2.mem_mk_left _ _) ((hS u).2 hu),
          fun hv ↦ h' (θ v) (Sym2.mem_mk_right _ _) ((hS v).2 hv)⟩
    exact ⟨⟨hL.imp (fun h ↦ Finset.mem_sdiff.2 ⟨h, hu.1⟩)
      (fun h ↦ Finset.mem_sdiff.2 ⟨h, hu.2⟩), hpos⟩, hne⟩

open Classical in
/-- The part in `L` of the fold cluster of `o`: the points of `L` connected to `o` in the fold
graph of `n`. -/
noncomputable def bubbleCluster (E : Finset (Sym2 V)) (θ : V → V) (L : Finset V) (n : E → ℕ)
    (o : V) : Finset V :=
  L.filter fun z ↦ (bubbleFoldGraph E θ L n).Reachable o z

/-- Membership in the cluster of `o`. -/
theorem mem_bubbleCluster {n : E → ℕ} {o z : V} :
    z ∈ bubbleCluster E θ L n o ↔ z ∈ L ∧ (bubbleFoldGraph E θ L n).Reachable o z := by
  classical
  simp only [bubbleCluster, Finset.mem_filter]

/-- A point of `L ∪ H` outside `C ⊆ L` is outside the symmetric set `C ∪ θ C`. -/
theorem bubbleCluster_sym_notMem (hRS : BubbleRS Vs E θ L H) {C : Finset V} (hC : C ⊆ L)
    {y : V} (hy : y ∈ L ∪ H) (hyC : y ∉ C) : y ∉ C ∪ C.image θ := by
  intro hyS
  rcases Finset.mem_union.1 hyS with h | h
  · exact hyC h
  · have hI : y ∈ L.image θ := Finset.image_subset_image hC h
    rcases Finset.mem_union.1 hy with h' | h'
    · exact Finset.disjoint_left.1 hRS.disjoint_image h' hI
    · exact Finset.disjoint_left.1 (bubbleRS_disjoint_plane_image hRS) h' hI

/-- The symmetric set `C ∪ θ C` of a subset `C` of the left part lies in the vertex set. -/
theorem bubbleCluster_sym_subset (hRS : BubbleRS Vs E θ L H) {C : Finset V} (hC : C ⊆ L) :
    C ∪ C.image θ ⊆ Vs := by
  intro v hv
  rcases Finset.mem_union.1 hv with h | h
  · exact bubbleRS_left_subset hRS (hC h)
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
    exact bubbleRS_map_verts hRS (bubbleRS_left_subset hRS (hC hc))

/-- **The cluster is closed.** When `o` is not connected to the plane, a bond carrying current
with one end in `C(o) ∪ θ C(o)` has its other end there too. -/
theorem bubbleCluster_closed (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) (o : V)
    (hno : ¬ bubbleConnH E θ L H n o) {u v : V} (hpos : 0 < bubbleVal E n s(u, v))
    (hu : u ∈ bubbleCluster E θ L n o ∪ (bubbleCluster E θ L n o).image θ) :
    v ∈ bubbleCluster E θ L n o ∪ (bubbleCluster E θ L n o).image θ := by
  have hE := mem_of_bubbleVal_pos E n hpos
  have hne : u ≠ v := fun h ↦ (hRS.valid _ hE).1 (Sym2.mk_isDiag_iff.2 h)
  have key : ∀ a b : V, a ∈ bubbleCluster E θ L n o → (bubbleFoldGraph E θ L n).Adj a b →
      s(a, b) ∈ E → b ∈ bubbleCluster E θ L n o := by
    intro a b ha hab hEab
    rw [mem_bubbleCluster] at ha ⊢
    have hr : (bubbleFoldGraph E θ L n).Reachable o b := ha.2.trans hab.reachable
    have hbV := (hRS.valid _ hEab).2 b (Sym2.mem_mk_right a b)
    rw [hRS.verts, Finset.mem_union, Finset.mem_union] at hbV
    rcases hbV with (hb | hb) | hb
    · exact ⟨hb, hr⟩
    · exact absurd ⟨b, hb, hr⟩ hno
    · exact absurd hb
        (hRS.no_cross _ hEab a (Sym2.mem_mk_left a b) b (Sym2.mem_mk_right a b) ha.1)
  rcases Finset.mem_union.1 hu with hu | hu
  · refine Finset.mem_union_left _ (key u v hu ?_ hE)
    rw [bubbleReduce_foldGraph_adj]
    exact ⟨⟨Or.inl (mem_bubbleCluster.1 hu).1, Or.inl hpos⟩, hne⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
    have hmap : s(c, θ v) ∈ E := by
      have h := hRS.map_mem _ hE
      rwa [Sym2.map_mk, hRS.invol c] at h
    have hadj : (bubbleFoldGraph E θ L n).Adj c (θ v) := by
      rw [bubbleReduce_foldGraph_adj]
      refine ⟨⟨Or.inl (mem_bubbleCluster.1 hc).1, Or.inr ?_⟩, fun h ↦ hne ?_⟩
      · rwa [hRS.invol v]
      · rw [h, hRS.invol v]
    exact Finset.mem_union_right _
      (Finset.mem_image.2 ⟨θ v, key c (θ v) hc hadj hmap, hRS.invol v⟩)

/-- When `o` is not connected to the plane, the current vanishes on the bonds that are neither
inside `C(o) ∪ θ C(o)` nor inside its complement. -/
theorem bubbleCluster_off_zero (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) (o : V)
    (hno : ¬ bubbleConnH E θ L H n o) (e : E)
    (h1 : (e : Sym2 V) ∉
      bubbleInduced E (bubbleCluster E θ L n o ∪ (bubbleCluster E θ L n o).image θ))
    (h2 : (e : Sym2 V) ∉
      bubbleInduced E (Vs \ (bubbleCluster E θ L n o ∪ (bubbleCluster E θ L n o).image θ))) :
    n e = 0 := by
  by_contra hne
  have hpos : 0 < bubbleVal E n (e : Sym2 V) := by
    rw [bubbleVal_coe]
    exact Nat.pos_of_ne_zero hne
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    have hV := (hRS.valid _ he).2
    have huv := bubbleCluster_closed hRS n o hno (u := u) (v := v) hpos
    have hvu := bubbleCluster_closed hRS n o hno (u := v) (v := u) (by rwa [Sym2.eq_swap])
    by_cases hu : u ∈ bubbleCluster E θ L n o ∪ (bubbleCluster E θ L n o).image θ
    · refine h1 (mem_bubbleInduced.2 ⟨he, fun w hw ↦ ?_⟩)
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hu
      · exact huv hu
    · refine h2 (mem_bubbleInduced.2 ⟨he, fun w hw ↦ Finset.mem_sdiff.2 ⟨hV w hw, ?_⟩⟩)
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hu
      · exact fun hv ↦ hu (hvu hv)

/-- **Reachability inside a symmetric set.** For a current vanishing on the bonds leaving a
`θ`-symmetric set `S ⊆ Vs`, reachability from a point of `S` in the fold graph is reachability
in the fold graph of the current restricted to the bonds inside `S`
(`bubbleReduce_reachable_restrict` applied to the complement of `S`). -/
theorem bubbleCluster_reachable_inside (hRS : BubbleRS Vs E θ L H) (S : Finset V)
    (hSV : S ⊆ Vs) (hS : ∀ w, θ w ∈ S ↔ w ∈ S) (n : E → ℕ)
    (hn : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S →
      (e : Sym2 V) ∉ bubbleInduced E (Vs \ S) → n e = 0) {u : V} (hu : u ∈ S) (v : V) :
    (bubbleFoldGraph E θ L n).Reachable u v ↔
      (bubbleFoldGraph (bubbleInduced E S) θ L
        (bubbleRestrict E (bubbleInduced E S) n)).Reachable u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono (bubbleReduce_foldGraph_restrict_le E _ θ L n)⟩
  have hdd : Vs \ (Vs \ S) = S := Finset.sdiff_sdiff_eq_self hSV
  have hVθ : ∀ w, θ w ∈ Vs ↔ w ∈ Vs := fun w ↦
    ⟨fun h ↦ by
      have h' := bubbleRS_map_verts hRS h
      rwa [hRS.invol w] at h', bubbleRS_map_verts hRS⟩
  have hS' : ∀ w, θ w ∈ Vs \ S ↔ w ∈ Vs \ S := fun w ↦ by
    rw [Finset.mem_sdiff, Finset.mem_sdiff, hVθ w, hS w]
  have hn' : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E (Vs \ S) →
      (e : Sym2 V) ∉ bubbleInduced E (Vs \ (Vs \ S)) → n e = 0 := by
    intro e h1 h2
    rw [hdd] at h2
    exact hn e h2 h1
  have h2 := (bubbleReduce_reachable_restrict (Vs \ S) hS' n hn' h).2
    fun hu' ↦ (Finset.mem_sdiff.1 hu').2 hu
  rwa [hdd] at h2

/-- **The event `{o ↮ H, C(o) = C}` is an event of the restriction to `C ∪ θ C`**: it holds iff
the current vanishes on the bonds leaving `C ∪ θ C` and its restriction to the bonds inside
`C ∪ θ C` has the same property. -/
theorem bubbleCluster_event_iff (hRS : BubbleRS Vs E θ L H) {C : Finset V} (hC : C ⊆ L)
    (n : E → ℕ) {o : V} (hoC : o ∈ C) :
    (¬ bubbleConnH E θ L H n o ∧ bubbleCluster E θ L n o = C) ↔
      ((∀ e : E, (e : Sym2 V) ∉ bubbleInduced E (C ∪ C.image θ) →
          (e : Sym2 V) ∉ bubbleInduced E (Vs \ (C ∪ C.image θ)) → n e = 0) ∧
        ¬ bubbleConnH (bubbleInduced E (C ∪ C.image θ)) θ L H
          (bubbleRestrict E (bubbleInduced E (C ∪ C.image θ)) n) o ∧
        bubbleCluster (bubbleInduced E (C ∪ C.image θ)) θ L
          (bubbleRestrict E (bubbleInduced E (C ∪ C.image θ)) n) o = C) := by
  have hreach : ∀ D : Finset V, D ⊆ L → o ∈ D →
      (∀ e : E, (e : Sym2 V) ∉ bubbleInduced E (D ∪ D.image θ) →
        (e : Sym2 V) ∉ bubbleInduced E (Vs \ (D ∪ D.image θ)) → n e = 0) →
      ∀ b, (bubbleFoldGraph E θ L n).Reachable o b ↔
        (bubbleFoldGraph (bubbleInduced E (D ∪ D.image θ)) θ L
          (bubbleRestrict E (bubbleInduced E (D ∪ D.image θ)) n)).Reachable o b :=
    fun D hD hoD hoff b ↦ bubbleCluster_reachable_inside hRS _
      (bubbleCluster_sym_subset hRS hD) (bubbleReduce_sym_invariant hRS.invol D) n hoff
      (Finset.mem_union_left _ hoD) b
  have hconn : ∀ D : Finset V, D ⊆ L → o ∈ D →
      (∀ e : E, (e : Sym2 V) ∉ bubbleInduced E (D ∪ D.image θ) →
        (e : Sym2 V) ∉ bubbleInduced E (Vs \ (D ∪ D.image θ)) → n e = 0) →
      (bubbleConnH E θ L H n o ↔ bubbleConnH (bubbleInduced E (D ∪ D.image θ)) θ L H
        (bubbleRestrict E (bubbleInduced E (D ∪ D.image θ)) n) o) := by
    intro D hD hoD hoff
    unfold bubbleConnH
    simp only [hreach D hD hoD hoff]
  have hclus : ∀ D : Finset V, D ⊆ L → o ∈ D →
      (∀ e : E, (e : Sym2 V) ∉ bubbleInduced E (D ∪ D.image θ) →
        (e : Sym2 V) ∉ bubbleInduced E (Vs \ (D ∪ D.image θ)) → n e = 0) →
      bubbleCluster E θ L n o = bubbleCluster (bubbleInduced E (D ∪ D.image θ)) θ L
        (bubbleRestrict E (bubbleInduced E (D ∪ D.image θ)) n) o := by
    intro D hD hoD hoff
    ext z
    rw [mem_bubbleCluster, mem_bubbleCluster, hreach D hD hoD hoff z]
  constructor
  · rintro ⟨hno, rfl⟩
    have hoff := fun e ↦ bubbleCluster_off_zero hRS n o hno e
    exact ⟨hoff, fun h ↦ hno ((hconn _ hC hoC hoff).2 h), (hclus _ hC hoC hoff).symm⟩
  · rintro ⟨hoff, hno, hc⟩
    exact ⟨fun h ↦ hno ((hconn C hC hoC hoff).1 h), (hclus C hC hoC hoff).trans hc⟩

/-! ### The complement of a symmetric set: reflection structure, Lemma 2.4 and Griffiths -/

/-- The reflection structure induced on the complement of a `θ`-invariant set that does not
meet the plane. -/
theorem bubbleCluster_RS_sdiff (hRS : BubbleRS Vs E θ L H) (S : Finset V)
    (hS : ∀ w, θ w ∈ S ↔ w ∈ S) (hSH : ∀ w ∈ S, w ∉ H) :
    BubbleRS (Vs \ S) (bubbleInduced E (Vs \ S)) θ (L \ S) H where
  invol := hRS.invol
  valid := bubbleInduced_valid (fun e he ↦ (hRS.valid e he).1) _
  map_mem := by
    intro e he
    rw [mem_bubbleInduced] at he ⊢
    refine ⟨hRS.map_mem e he.1, fun v hv ↦ ?_⟩
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.1 hv
    have h := Finset.mem_sdiff.1 (he.2 w hw)
    exact Finset.mem_sdiff.2 ⟨bubbleRS_map_verts hRS h.1, fun h' ↦ h.2 ((hS w).1 h')⟩
  verts := by
    ext v
    have hV : v ∈ Vs ↔ (v ∈ L ∨ v ∈ H) ∨ ∃ l ∈ L, θ l = v := by
      rw [hRS.verts]
      simp only [Finset.mem_union, Finset.mem_image]
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, hV]
    constructor
    · rintro ⟨(hv | hv) | ⟨l, hl, rfl⟩, hvS⟩
      · exact Or.inl (Or.inl ⟨hv, hvS⟩)
      · exact Or.inl (Or.inr hv)
      · exact Or.inr ⟨l, ⟨hl, fun h ↦ hvS ((hS l).2 h)⟩, rfl⟩
    · rintro ((⟨hv, hvS⟩ | hv) | ⟨l, ⟨hl, hlS⟩, rfl⟩)
      · exact ⟨Or.inl (Or.inl hv), hvS⟩
      · exact ⟨Or.inl (Or.inr hv), fun h ↦ hSH v h hv⟩
      · exact ⟨Or.inr ⟨l, hl, rfl⟩, fun h ↦ hlS ((hS l).1 h)⟩
  disjoint_plane := hRS.disjoint_plane.mono_left Finset.sdiff_subset
  disjoint_image := hRS.disjoint_image.mono Finset.sdiff_subset
    (Finset.image_subset_image Finset.sdiff_subset)
  fixed := hRS.fixed
  no_cross := fun e he u hu v hv huL hvI ↦
    hRS.no_cross e (bubbleInduced_subset E _ he) u hu v hv (Finset.mem_sdiff.1 huL).1
      (Finset.image_subset_image Finset.sdiff_subset hvI)

/-- **Lemma 2.4 on the complement and Griffiths' inequality** ((2.26) of Duminil-Copin–Panis):
for a `θ`-invariant set `S` that does not meet the plane and `y ∈ (L ∪ H) \ S`,
`Z^∅_{Vs \ S}[y ↔ H] ≤ Z^∅_{Vs \ S} ⟨σ_y σ_{θ y}⟩_{Vs}`. -/
theorem bubbleCluster_connH_sdiff_le (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β)
    (S : Finset V) (hS : ∀ w, θ w ∈ S ↔ w ∈ S) (hSH : ∀ w ∈ S, w ∉ H) (y : V)
    (hy : y ∈ L ∪ H) (hyS : y ∉ S) :
    bubbleCurrentSum (bubbleInduced E (Vs \ S)) (fun _ ↦ β) ∅
        (fun m ↦ bubbleConnH (bubbleInduced E (Vs \ S)) θ L H m y) ≤
      currentSum (bubbleInduced E (Vs \ S)) (fun _ ↦ β) ∅ *
        graphGibbs Vs E (fun _ ↦ β) (fun T ↦ spin T y * spin T (θ y)) := by
  have hJ : ∀ e ∈ E, (0 : ℝ) ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hJ₂ : ∀ e ∈ bubbleInduced E (Vs \ S), (0 : ℝ) ≤ (fun _ : Sym2 V ↦ β) e :=
    fun _ _ ↦ hβ
  rcases Finset.mem_union.1 hy with hyL | hyH
  · have hRS₂ := bubbleCluster_RS_sdiff hRS S hS hSH
    have hy₂ : y ∈ L \ S := Finset.mem_sdiff.2 ⟨hyL, hyS⟩
    have hyV : y ∈ Vs \ S := bubbleRS_left_subset hRS₂ hy₂
    have hθyV : θ y ∈ Vs \ S := bubbleRS_map_verts hRS₂ hyV
    have hL : ∀ m : bubbleInduced E (Vs \ S) → ℕ,
        bubbleConnH (bubbleInduced E (Vs \ S)) θ L H m y ↔
          bubbleConnH (bubbleInduced E (Vs \ S)) θ (L \ S) H m y := by
      intro m
      unfold bubbleConnH
      rw [bubbleCluster_foldGraph_sdiff _ θ L S m hS fun e he v hv ↦
        (Finset.mem_sdiff.1 ((mem_bubbleInduced.1 he).2 v hv)).2]
    have hEV : bubbleInduced E Vs = E := Finset.ext fun e ↦ by
      rw [mem_bubbleInduced]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hRS.valid e h).2⟩⟩
    have h2 := SwitchingAux.gibbs_two (Vs \ S) (bubbleInduced E (Vs \ S)) (fun _ ↦ β)
      hRS₂.valid hJ₂ (bubbleRS_ne_image hRS₂ hy₂ hy₂) hyV hθyV
    have hpos := currentSum_empty_pos (bubbleInduced E (Vs \ S)) (fun _ ↦ β) hJ₂
    have hle := bubbleReduce_griffiths E (fun e he ↦ (hRS.valid e he).1) β hβ
      (Finset.sdiff_subset : Vs \ S ⊆ Vs) hyV hθyV
    rw [hEV, h2, div_le_iff₀ hpos] at hle
    rw [bubbleCurrentSum_congr _ _ _ fun m _ ↦ hL m,
      bubble_connH_currentSum hRS₂ β hβ y hy₂, mul_comm]
    exact hle
  · have hyV : y ∈ Vs := bubbleRS_plane_subset hRS hyH
    have hg : graphGibbs Vs E (fun _ ↦ β) (fun T ↦ spin T y * spin T (θ y)) = 1 := by
      rw [hRS.fixed y hyH, bubble_graphGibbs_pair Vs E _ hRS.valid hJ hyV hyV, symmDiff_self,
        Set.bot_eq_empty, div_self (currentSum_empty_pos E _ hJ).ne']
    rw [hg, mul_one, ← bubbleCurrentSum_true]
    exact bubbleCurrentSum_mono _ _ hJ₂ _ fun _ _ _ ↦ trivial

/-! ### The inequality on a fibre of the cluster, and Lemma 2.5 (second half) -/

/-- **Lemma 2.5, second half, on the event `{C(o) = C}`** ((2.25)–(2.26) of
Duminil-Copin–Panis): for `C ⊆ L`,
`Z^{o Δ x}[o ↮ H, y ↔ H, C(o) = C] ≤ Z^{o Δ x}[o ↮ H, C(o) = C] ⟨σ_y σ_{θ y}⟩`. -/
theorem bubbleCluster_fiber_le (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β) (o x y : V)
    (ho : o ∈ L) (hx : x ∈ L) (hy : y ∈ L ∪ H) (C : Finset V) (hC : C ⊆ L) :
    bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
        (fun n ↦ (¬ bubbleConnH E θ L H n o ∧ bubbleConnH E θ L H n y) ∧
          bubbleCluster E θ L n o = C) ≤
      bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
          (fun n ↦ ¬ bubbleConnH E θ L H n o ∧ bubbleCluster E θ L n o = C) *
        graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S y * spin S (θ y)) := by
  have hJ : ∀ e ∈ E, (0 : ℝ) ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hyV : y ∈ Vs := by
    rcases Finset.mem_union.1 hy with h | h
    · exact bubbleRS_left_subset hRS h
    · exact bubbleRS_plane_subset hRS h
  have hg : 0 ≤ graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S y * spin S (θ y)) :=
    bubble_graphGibbs_pair_nonneg Vs E _ hRS.valid hJ hyV (bubbleRS_map_verts hRS hyV)
  by_cases hgood : o ∈ C ∧ x ∈ C ∧ y ∉ C
  · obtain ⟨hoC, hxC, hyC⟩ := hgood
    have hS := bubbleReduce_sym_invariant (θ := θ) hRS.invol C
    have hSH := bubbleReduce_sym_not_plane hRS hC
    have hyS : y ∉ C ∪ C.image θ := bubbleCluster_sym_notMem hRS hC hy hyC
    have hA : symmDiff ({o} : Set V) {x} ⊆ ((C ∪ C.image θ : Finset V) : Set V) := by
      intro v hv
      rcases hv with ⟨h, -⟩ | ⟨h, -⟩
      · rw [Set.mem_singleton_iff.1 h]
        exact Finset.mem_coe.2 (Finset.mem_union_left _ hoC)
      · rw [Set.mem_singleton_iff.1 h]
        exact Finset.mem_coe.2 (Finset.mem_union_left _ hxC)
    have hsplit := fun P ↦ bubble_currentSum_split E (fun _ ↦ β) hJ (C ∪ C.image θ)
      (bubbleInduced E (C ∪ C.image θ)) (bubbleInduced E (Vs \ (C ∪ C.image θ)))
      (bubbleInduced_subset E _) (bubbleInduced_subset E _)
      (fun e he ↦ (mem_bubbleInduced.1 he).2)
      (fun e he v hv ↦ (Finset.mem_sdiff.1 ((mem_bubbleInduced.1 he).2 v hv)).2)
      (symmDiff ({o} : Set V) {x}) ∅ hA (Set.empty_disjoint _)
      (fun m ↦ ¬ bubbleConnH (bubbleInduced E (C ∪ C.image θ)) θ L H m o ∧
        bubbleCluster (bubbleInduced E (C ∪ C.image θ)) θ L m o = C) P
    simp only [Set.union_empty] at hsplit
    have h2 : bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
        (fun n ↦ ¬ bubbleConnH E θ L H n o ∧ bubbleCluster E θ L n o = C) = _ :=
      (bubbleCurrentSum_congr E _ _ fun n _ ↦ by
        rw [bubbleCluster_event_iff hRS hC n hoC, and_true]).trans (hsplit fun _ ↦ True)
    rw [bubbleCurrentSum_true] at h2
    refine (le_of_eq ((bubbleCurrentSum_congr E _ _ fun n _ ↦ ?_).trans (hsplit fun m ↦
      bubbleConnH (bubbleInduced E (Vs \ (C ∪ C.image θ))) θ L H m y))).trans ?_
    · rw [and_right_comm, bubbleCluster_event_iff hRS hC n hoC]
      constructor
      · rintro ⟨⟨hoff, hq⟩, hy'⟩
        exact ⟨hoff, hq, (bubbleReduce_connH_iff _ hS hSH n hoff y).1 hy'⟩
      · rintro ⟨hoff, hq, hy'⟩
        exact ⟨⟨hoff, hq⟩, (bubbleReduce_connH_iff _ hS hSH n hoff y).2 hy'⟩
    · rw [h2, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (bubbleCluster_connH_sdiff_le hRS β hβ _ hS hSH y hy hyS)
        (bubbleCurrentSum_nonneg _ _ (fun _ _ ↦ hβ) _ _)
  · have h0 : bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
        (fun n ↦ (¬ bubbleConnH E θ L H n o ∧ bubbleConnH E θ L H n y) ∧
          bubbleCluster E θ L n o = C) = 0 := by
      rw [← bubbleCluster_currentSum_false E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})]
      refine bubbleCurrentSum_congr E _ _ fun n hn ↦ iff_false_intro ?_
      rintro ⟨⟨hno, hny⟩, rfl⟩
      refine hgood ⟨mem_bubbleCluster.2 ⟨ho, SimpleGraph.Reachable.refl o⟩,
        mem_bubbleCluster.2 ⟨hx, (bubble_fold_parity_same hRS n o x ho hx hn).2 hno⟩,
        fun hyC ↦ hno ?_⟩
      obtain ⟨h, hh, hr⟩ := hny
      exact ⟨h, hh, (mem_bubbleCluster.1 hyC).2.trans hr⟩
    rw [h0]
    exact mul_nonneg (bubbleCurrentSum_nonneg E _ hJ _ _) hg

/-- **Lemma 2.5, second half** (locked): conditioning on the cluster of `o`, reflected switching
on its complement and Griffiths' inequality give
`Z^{o Δ x}[o ↮ H, y ↔ H] ≤ (Z^{o Δ x} - Z^{o, θ x}) ⟨σ_y σ_{θ y}⟩`. -/
theorem bubble_lemma25_cluster (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β) (o x y : V)
    (ho : o ∈ L) (hx : x ∈ L) (hy : y ∈ L ∪ H) :
    bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
        (fun n ↦ ¬ bubbleConnH E θ L H n o ∧ bubbleConnH E θ L H n y) ≤
      (currentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x}) -
          currentSum E (fun _ ↦ β) {o, θ x}) *
        graphGibbs Vs E (fun _ ↦ β) (fun S ↦ spin S y * spin S (θ y)) := by
  have hJ : ∀ e ∈ E, (0 : ℝ) ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hc : ∀ n : E → ℕ, bubbleCluster E θ L n o ∈ L.powerset := fun n ↦
    Finset.mem_powerset.2 fun z hz ↦ (mem_bubbleCluster.1 hz).1
  have h1 := bubbleCluster_currentSum_fiberwise E (fun _ ↦ β) hJ (symmDiff ({o} : Set V) {x})
    (fun n ↦ ¬ bubbleConnH E θ L H n o ∧ bubbleConnH E θ L H n y)
    (fun n ↦ bubbleCluster E θ L n o) L.powerset hc
  have h2 := bubbleCluster_currentSum_fiberwise E (fun _ ↦ β) hJ (symmDiff ({o} : Set V) {x})
    (fun n ↦ ¬ bubbleConnH E θ L H n o) (fun n ↦ bubbleCluster E θ L n o) L.powerset hc
  rw [← bubble_notConnH_currentSum hRS β hβ o x ho hx, h1, h2, Finset.sum_mul]
  exact Finset.sum_le_sum fun C hC ↦
    bubbleCluster_fiber_le hRS β hβ o x y ho hx hy C (Finset.mem_powerset.1 hC)

end Ising3D
