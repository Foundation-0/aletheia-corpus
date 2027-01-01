import Ising.Shared.Criticality.BubbleDivergence.ReflSwitch

/-!
# Bubble divergence, stage S7a (L5, first half): reduction to a current sum

`bubble_lemma25_reduce` (locked, to be proved): in a reflection structure, for `U ⊆ L`,
`o, x ∈ L`, `y ∈ L ∪ H`, with `S_U(n) = {z ∈ U : z ↮ H}`,

`E^∅[1[o ∈ S_U, x ∈ S_U, y ↔ H] ⟨σ_o σ_x⟩_{S_U}] ≤ Z^{o Δ x}[o ↮ H, x ↮ H, y ↔ H] / Z^∅`.

These are the steps (2.20)–(2.24) of Duminil-Copin–Panis: Griffiths' inequality from `S_U(n)` to
the symmetric set `G(n) = {z ∈ L : z ↮ H} ∪ θ {z ∈ L : z ↮ H}`, conditioning on `G(n) = S`
(which forces `n = 0` on the bonds leaving `S`), and the factorisation
`Z^A[G = S] = Z^A_{E(S)} · W(S)` for `A ⊆ S` (`bubble_currentSum_split`).
-/

open Filter Topology

namespace Ising3D

variable {V : Type*} [DecidableEq V] {Vs : Finset V} {E : Finset (Sym2 V)} {θ : V → V}
  {L H : Finset V}

/-! ### Restricted currents and their fold graphs -/

/-- The value of a restricted current: the value of the current at the bonds of the smaller
set, `0` elsewhere. -/
theorem bubbleReduce_val_restrict (E E' : Finset (Sym2 V)) (n : E → ℕ) (e : Sym2 V) :
    bubbleVal E' (bubbleRestrict E E' n) e = if e ∈ E' then bubbleVal E n e else 0 := by
  by_cases h : e ∈ E'
  · rw [bubbleVal_of_mem E' _ h]
    simp only [h, ↓reduceIte, bubbleRestrict]
  · rw [bubbleVal_of_notMem E' _ h]
    simp only [h, ↓reduceIte]

/-- A positive value of a restricted current is a positive value of the current. -/
theorem bubbleReduce_val_restrict_pos (E E' : Finset (Sym2 V)) (n : E → ℕ) {e : Sym2 V}
    (h : 0 < bubbleVal E' (bubbleRestrict E E' n) e) : 0 < bubbleVal E n e := by
  rw [bubbleReduce_val_restrict] at h
  split_ifs at h with h1
  · exact h
  · exact absurd h (lt_irrefl 0)

/-- The fold graph of a restricted current is a subgraph of the fold graph of the current. -/
theorem bubbleReduce_foldGraph_restrict_le (E E' : Finset (Sym2 V)) (θ : V → V) (L : Finset V)
    (n : E → ℕ) :
    bubbleFoldGraph E' θ L (bubbleRestrict E E' n) ≤ bubbleFoldGraph E θ L n := by
  unfold bubbleFoldGraph
  refine SimpleGraph.fromEdgeSet_mono ?_
  rintro e ⟨h1, h2 | h2⟩
  · exact ⟨h1, Or.inl (bubbleReduce_val_restrict_pos E E' n h2)⟩
  · exact ⟨h1, Or.inr (bubbleReduce_val_restrict_pos E E' n h2)⟩

/-- A point connected to the plane by a restricted current is connected to it by the
current. -/
theorem bubbleReduce_connH_of_restrict (E E' : Finset (Sym2 V)) (θ : V → V) (L H : Finset V)
    (n : E → ℕ) {z : V} (h : bubbleConnH E' θ L H (bubbleRestrict E E' n) z) :
    bubbleConnH E θ L H n z := by
  obtain ⟨w, hw, hr⟩ := h
  exact ⟨w, hw, hr.mono (bubbleReduce_foldGraph_restrict_le E E' θ L n)⟩

/-- Adjacency in the fold graph of a current. -/
theorem bubbleReduce_foldGraph_adj (E : Finset (Sym2 V)) (θ : V → V) (L : Finset V)
    (n : E → ℕ) (u v : V) :
    (bubbleFoldGraph E θ L n).Adj u v ↔
      ((u ∈ L ∨ v ∈ L) ∧ (0 < bubbleVal E n s(u, v) ∨ 0 < bubbleVal E n s(θ u, θ v))) ∧
        u ≠ v := by
  unfold bubbleFoldGraph
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_ofPred_eq, Sym2.mem_iff, exists_eq_or_imp, exists_eq_left,
    Sym2.map_mk]

/-- If a current vanishes off the bonds inside `S` and the bonds inside `Vs \ S`, a bond with a
positive value lies inside `S` or inside `Vs \ S`. -/
theorem bubbleReduce_val_pos_cases (S : Finset V) (n : E → ℕ)
    (hn : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S →
      (e : Sym2 V) ∉ bubbleInduced E (Vs \ S) → n e = 0)
    {e : Sym2 V} (h : 0 < bubbleVal E n e) :
    e ∈ bubbleInduced E S ∨ e ∈ bubbleInduced E (Vs \ S) := by
  have he := mem_of_bubbleVal_pos E n h
  by_contra hc
  push Not at hc
  rw [bubbleVal_of_mem E n he, hn ⟨e, he⟩ hc.1 hc.2] at h
  exact lt_irrefl 0 h

/-- For a current vanishing on the bonds leaving a `θ`-symmetric set `S`, a bond of the fold
graph lies inside `S` or outside it, and in the second case it is a bond of the fold graph of
the current restricted to the bonds inside `Vs \ S`. -/
theorem bubbleReduce_adj_restrict (S : Finset V) (hS : ∀ w, θ w ∈ S ↔ w ∈ S) (n : E → ℕ)
    (hn : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S →
      (e : Sym2 V) ∉ bubbleInduced E (Vs \ S) → n e = 0)
    {u v : V} (h : (bubbleFoldGraph E θ L n).Adj u v) :
    (u ∈ S ↔ v ∈ S) ∧ (u ∉ S → (bubbleFoldGraph (bubbleInduced E (Vs \ S)) θ L
      (bubbleRestrict E (bubbleInduced E (Vs \ S)) n)).Adj u v) := by
  rw [bubbleReduce_foldGraph_adj] at h
  obtain ⟨⟨hL, hpos⟩, hne⟩ := h
  rcases hpos with hp | hp
  · rcases bubbleReduce_val_pos_cases S n hn hp with h1 | h2
    · have h1' := (mem_bubbleInduced.1 h1).2
      have hu := h1' u (Sym2.mem_mk_left u v)
      have hv := h1' v (Sym2.mem_mk_right u v)
      exact ⟨iff_of_true hu hv, fun h ↦ absurd hu h⟩
    · have h2' := (mem_bubbleInduced.1 h2).2
      have hu := (Finset.mem_sdiff.1 (h2' u (Sym2.mem_mk_left u v))).2
      have hv := (Finset.mem_sdiff.1 (h2' v (Sym2.mem_mk_right u v))).2
      refine ⟨iff_of_false hu hv, fun _ ↦ ?_⟩
      rw [bubbleReduce_foldGraph_adj]
      refine ⟨⟨hL, Or.inl ?_⟩, hne⟩
      rw [bubbleReduce_val_restrict]
      simp only [h2, ↓reduceIte]
      exact hp
  · rcases bubbleReduce_val_pos_cases S n hn hp with h1 | h2
    · have h1' := (mem_bubbleInduced.1 h1).2
      have hu := (hS u).1 (h1' (θ u) (Sym2.mem_mk_left _ _))
      have hv := (hS v).1 (h1' (θ v) (Sym2.mem_mk_right _ _))
      exact ⟨iff_of_true hu hv, fun h ↦ absurd hu h⟩
    · have h2' := (mem_bubbleInduced.1 h2).2
      have hu : u ∉ S := fun h ↦
        (Finset.mem_sdiff.1 (h2' (θ u) (Sym2.mem_mk_left _ _))).2 ((hS u).2 h)
      have hv : v ∉ S := fun h ↦
        (Finset.mem_sdiff.1 (h2' (θ v) (Sym2.mem_mk_right _ _))).2 ((hS v).2 h)
      refine ⟨iff_of_false hu hv, fun _ ↦ ?_⟩
      rw [bubbleReduce_foldGraph_adj]
      refine ⟨⟨hL, Or.inr ?_⟩, hne⟩
      rw [bubbleReduce_val_restrict]
      simp only [h2, ↓reduceIte]
      exact hp

/-- For a current vanishing on the bonds leaving a `θ`-symmetric set `S`, the fold graph does
not connect `S` to its complement, and outside `S` it connects the same points as the fold
graph of the current restricted to the bonds inside `Vs \ S`. -/
theorem bubbleReduce_reachable_restrict (S : Finset V) (hS : ∀ w, θ w ∈ S ↔ w ∈ S) (n : E → ℕ)
    (hn : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S →
      (e : Sym2 V) ∉ bubbleInduced E (Vs \ S) → n e = 0)
    {u v : V} (h : (bubbleFoldGraph E θ L n).Reachable u v) :
    (u ∈ S ↔ v ∈ S) ∧ (u ∉ S → (bubbleFoldGraph (bubbleInduced E (Vs \ S)) θ L
      (bubbleRestrict E (bubbleInduced E (Vs \ S)) n)).Reachable u v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨Iff.rfl, fun _ ↦ SimpleGraph.Reachable.refl _⟩
  | cons hadj p ih =>
    obtain ⟨h1, h2⟩ := bubbleReduce_adj_restrict S hS n hn hadj
    exact ⟨h1.trans ih.1, fun hu ↦ (h2 hu).reachable.trans (ih.2 fun hw ↦ hu (h1.2 hw))⟩

/-- For a current vanishing on the bonds leaving a `θ`-symmetric set `S` which does not meet the
plane, the points of `S` are not connected to the plane. -/
theorem bubbleReduce_not_connH (S : Finset V) (hS : ∀ w, θ w ∈ S ↔ w ∈ S)
    (hSH : ∀ w ∈ S, w ∉ H) (n : E → ℕ)
    (hn : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S →
      (e : Sym2 V) ∉ bubbleInduced E (Vs \ S) → n e = 0)
    {z : V} (hz : z ∈ S) : ¬ bubbleConnH E θ L H n z := by
  rintro ⟨w, hw, hr⟩
  exact hSH w ((bubbleReduce_reachable_restrict S hS n hn hr).1.1 hz) hw

/-- For a current vanishing on the bonds leaving a `θ`-symmetric set `S` which does not meet the
plane, being connected to the plane is decided by the current restricted to the bonds inside
`Vs \ S`. -/
theorem bubbleReduce_connH_iff (S : Finset V) (hS : ∀ w, θ w ∈ S ↔ w ∈ S)
    (hSH : ∀ w ∈ S, w ∉ H) (n : E → ℕ)
    (hn : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E S →
      (e : Sym2 V) ∉ bubbleInduced E (Vs \ S) → n e = 0) (z : V) :
    bubbleConnH E θ L H n z ↔ bubbleConnH (bubbleInduced E (Vs \ S)) θ L H
      (bubbleRestrict E (bubbleInduced E (Vs \ S)) n) z := by
  constructor
  · rintro ⟨w, hw, hr⟩
    obtain ⟨h1, h2⟩ := bubbleReduce_reachable_restrict S hS n hn hr
    exact ⟨w, hw, h2 fun hz ↦ hSH w (h1.1 hz) hw⟩
  · exact bubbleReduce_connH_of_restrict _ _ θ L H n

/-! ### The symmetric set of the points not connected to the plane -/

/-- The symmetric set `T ∪ θ T` is invariant under the reflection. -/
theorem bubbleReduce_sym_invariant (hθ : Function.Involutive θ) (T : Finset V) (w : V) :
    θ w ∈ T ∪ T.image θ ↔ w ∈ T ∪ T.image θ := by
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (h | ⟨t, ht, h⟩)
    · exact Or.inr ⟨θ w, h, hθ w⟩
    · exact Or.inl (hθ.injective h ▸ ht)
  · rintro (h | ⟨t, ht, rfl⟩)
    · exact Or.inr ⟨w, h, rfl⟩
    · exact Or.inl (by rwa [hθ t])

/-- The symmetric set `T ∪ θ T` of a subset `T` of the left part does not meet the plane. -/
theorem bubbleReduce_sym_not_plane (hRS : BubbleRS Vs E θ L H) {T : Finset V} (hT : T ⊆ L)
    (w : V) (hw : w ∈ T ∪ T.image θ) : w ∉ H := by
  intro hH
  rcases Finset.mem_union.1 hw with h | h
  · exact Finset.disjoint_left.1 hRS.disjoint_plane (hT h) hH
  · exact Finset.disjoint_left.1 (bubbleRS_disjoint_plane_image hRS) hH
      (Finset.image_subset_image hT h)

/-- A fold neighbour, outside the mirror image of the left part, of a point of the left part
which is not connected to the plane is again such a point. -/
theorem bubbleReduce_free_adj (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) {t w : V}
    (ht : t ∈ bubbleFree E θ L H L n) (hw : w ∈ Vs) (hwL : w ∉ L.image θ)
    (hadj : (bubbleFoldGraph E θ L n).Adj t w) : w ∈ bubbleFree E θ L H L n := by
  rw [mem_bubbleFree] at ht ⊢
  rw [hRS.verts] at hw
  rcases Finset.mem_union.1 hw with hw' | hw'
  · rcases Finset.mem_union.1 hw' with hwL' | hwH
    · refine ⟨hwL', ?_⟩
      rintro ⟨h, hh, hr⟩
      exact ht.2 ⟨h, hh, hadj.reachable.trans hr⟩
    · exact absurd ⟨w, hwH, hadj.reachable⟩ ht.2
  · exact absurd hw' hwL

/-- The symmetric set `G(n) = T(n) ∪ θ T(n)`, `T(n) = {z ∈ L : z ↮ H}`, is closed under the
bonds carrying current. -/
theorem bubbleReduce_closed (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) {u v : V}
    (hpos : 0 < bubbleVal E n s(u, v))
    (hu : u ∈ bubbleFree E θ L H L n ∪ (bubbleFree E θ L H L n).image θ) :
    v ∈ bubbleFree E θ L H L n ∪ (bubbleFree E θ L H L n).image θ := by
  have he := mem_of_bubbleVal_pos E n hpos
  have hval := hRS.valid _ he
  have hne : u ≠ v := fun h ↦ hval.1 (Sym2.mk_isDiag_iff.2 h)
  rcases Finset.mem_union.1 hu with hu | hu
  · have huL := (mem_bubbleFree.1 hu).1
    have hadj : (bubbleFoldGraph E θ L n).Adj u v := by
      rw [bubbleReduce_foldGraph_adj]
      exact ⟨⟨Or.inl huL, Or.inl hpos⟩, hne⟩
    exact Finset.mem_union_left _ (bubbleReduce_free_adj hRS n hu
      (hval.2 v (Sym2.mem_mk_right u v))
      (hRS.no_cross _ he u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v) huL) hadj)
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    have htL := (mem_bubbleFree.1 ht).1
    have he' : s(t, θ v) ∈ E := by
      have h := hRS.map_mem _ he
      rwa [Sym2.map_mk, hRS.invol t] at h
    have hval' := hRS.valid _ he'
    have hadj : (bubbleFoldGraph E θ L n).Adj t (θ v) := by
      rw [bubbleReduce_foldGraph_adj]
      refine ⟨⟨Or.inl htL, Or.inr ?_⟩, fun h ↦ hne ?_⟩
      · rwa [hRS.invol v]
      · rw [h, hRS.invol v]
    have hfree := bubbleReduce_free_adj hRS n ht (hval'.2 _ (Sym2.mem_mk_right _ _))
      (hRS.no_cross _ he' t (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _) htL) hadj
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨θ v, hfree, hRS.invol v⟩)

/-- **The current vanishes on the bonds leaving `G(n)`**: a bond which is neither inside
`G(n) = T(n) ∪ θ T(n)` nor inside `Vs \ G(n)` carries no current. -/
theorem bubbleReduce_vanish (hRS : BubbleRS Vs E θ L H) (n : E → ℕ) (e : E)
    (h1 : (e : Sym2 V) ∉
      bubbleInduced E (bubbleFree E θ L H L n ∪ (bubbleFree E θ L H L n).image θ))
    (h2 : (e : Sym2 V) ∉
      bubbleInduced E (Vs \ (bubbleFree E θ L H L n ∪ (bubbleFree E θ L H L n).image θ))) :
    n e = 0 := by
  by_contra hne
  have hpos : 0 < bubbleVal E n (e : Sym2 V) := by
    rw [bubbleVal_coe]
    exact Nat.pos_of_ne_zero hne
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    have hval := hRS.valid _ he
    have huv := bubbleReduce_closed hRS n (u := u) (v := v) hpos
    have hvu := bubbleReduce_closed hRS n (u := v) (v := u) (by rwa [Sym2.eq_swap])
    by_cases hu : u ∈ bubbleFree E θ L H L n ∪ (bubbleFree E θ L H L n).image θ
    · refine h1 (mem_bubbleInduced.2 ⟨he, fun w hw ↦ ?_⟩)
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hu
      · exact huv hu
    · refine h2 (mem_bubbleInduced.2 ⟨he, fun w hw ↦ Finset.mem_sdiff.2 ⟨hval.2 w hw, ?_⟩⟩)
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hu
      · exact fun hv ↦ hu (hvu hv)

/-- **The event `{T(n) = T, y ↔ H}` is a product event**: the set `T(n) = {z ∈ L : z ↮ H}`
equals `T` and `y` is connected to the plane iff the current vanishes on the bonds leaving
`S = T ∪ θ T` and its restriction to the bonds inside `Vs \ S` connects every point of `L \ T`
and the point `y` to the plane. -/
theorem bubbleReduce_event_iff (hRS : BubbleRS Vs E θ L H) {T : Finset V} (hT : T ⊆ L) (y : V)
    (n : E → ℕ) :
    (bubbleFree E θ L H L n = T ∧ bubbleConnH E θ L H n y) ↔
      ((∀ e : E, (e : Sym2 V) ∉ bubbleInduced E (T ∪ T.image θ) →
          (e : Sym2 V) ∉ bubbleInduced E (Vs \ (T ∪ T.image θ)) → n e = 0) ∧ True ∧
        ((∀ z ∈ L \ T, bubbleConnH (bubbleInduced E (Vs \ (T ∪ T.image θ))) θ L H
            (bubbleRestrict E (bubbleInduced E (Vs \ (T ∪ T.image θ))) n) z) ∧
          bubbleConnH (bubbleInduced E (Vs \ (T ∪ T.image θ))) θ L H
            (bubbleRestrict E (bubbleInduced E (Vs \ (T ∪ T.image θ))) n) y)) := by
  have hS := bubbleReduce_sym_invariant (θ := θ) hRS.invol T
  have hSH := bubbleReduce_sym_not_plane hRS hT
  constructor
  · rintro ⟨hfree, hy⟩
    have hn : ∀ e : E, (e : Sym2 V) ∉ bubbleInduced E (T ∪ T.image θ) →
        (e : Sym2 V) ∉ bubbleInduced E (Vs \ (T ∪ T.image θ)) → n e = 0 := by
      intro e h1 h2
      rw [← hfree] at h1 h2
      exact bubbleReduce_vanish hRS n e h1 h2
    refine ⟨hn, trivial, fun z hz ↦ ?_, (bubbleReduce_connH_iff _ hS hSH n hn y).1 hy⟩
    refine (bubbleReduce_connH_iff _ hS hSH n hn z).1 ?_
    by_contra hc
    have hzT : z ∈ bubbleFree E θ L H L n := mem_bubbleFree.2 ⟨(Finset.mem_sdiff.1 hz).1, hc⟩
    rw [hfree] at hzT
    exact (Finset.mem_sdiff.1 hz).2 hzT
  · rintro ⟨hn, -, hz, hy⟩
    refine ⟨?_, bubbleReduce_connH_of_restrict _ _ θ L H n hy⟩
    ext z
    rw [mem_bubbleFree]
    constructor
    · rintro ⟨hzL, hnc⟩
      by_contra hzT
      exact hnc (bubbleReduce_connH_of_restrict _ _ θ L H n
        (hz z (Finset.mem_sdiff.2 ⟨hzL, hzT⟩)))
    · intro hzT
      exact ⟨hT hzT, bubbleReduce_not_connH _ hS hSH n hn (Finset.mem_union_left _ hzT)⟩

/-! ### Factorisation and insertion of the sources -/

/-- **Factorisation** (the paper's (2.22)): for sources `A` inside `S = T ∪ θ T`,
`Z^A[T(n) = T, y ↔ H] = Z^A_{E(S)} · W`, where `W` is a current sum on the bonds inside
`Vs \ S` which does not depend on `A`. -/
theorem bubbleReduce_factor (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β) {T : Finset V}
    (hT : T ⊆ L) (y : V) (A : Set V) (hA : A ⊆ ((T ∪ T.image θ : Finset V) : Set V)) :
    bubbleCurrentSum E (fun _ ↦ β) A
        (fun n ↦ bubbleFree E θ L H L n = T ∧ bubbleConnH E θ L H n y) =
      currentSum (bubbleInduced E (T ∪ T.image θ)) (fun _ ↦ β) A *
        bubbleCurrentSum (bubbleInduced E (Vs \ (T ∪ T.image θ))) (fun _ ↦ β) ∅
          (fun m ↦ (∀ z ∈ L \ T,
              bubbleConnH (bubbleInduced E (Vs \ (T ∪ T.image θ))) θ L H m z) ∧
            bubbleConnH (bubbleInduced E (Vs \ (T ∪ T.image θ))) θ L H m y) := by
  have h := bubble_currentSum_split E (fun _ ↦ β) (fun _ _ ↦ hβ) (T ∪ T.image θ)
    (bubbleInduced E (T ∪ T.image θ)) (bubbleInduced E (Vs \ (T ∪ T.image θ)))
    (bubbleInduced_subset _ _) (bubbleInduced_subset _ _)
    (fun e he ↦ (mem_bubbleInduced.1 he).2)
    (fun e he v hv ↦ (Finset.mem_sdiff.1 ((mem_bubbleInduced.1 he).2 v hv)).2)
    A ∅ hA (Set.empty_disjoint _) (fun _ ↦ True)
    (fun m ↦ (∀ z ∈ L \ T,
        bubbleConnH (bubbleInduced E (Vs \ (T ∪ T.image θ))) θ L H m z) ∧
      bubbleConnH (bubbleInduced E (Vs \ (T ∪ T.image θ))) θ L H m y)
  rw [Set.union_empty, bubbleCurrentSum_true] at h
  rw [← h]
  exact bubbleCurrentSum_congr E _ _ fun n _ ↦ bubbleReduce_event_iff hRS hT y n

/-- **Insertion of the sources** (the paper's (2.23)): for `o, x ∈ T`,
`⟨σ_o σ_x⟩_S · Z^∅[T(n) = T, y ↔ H] = Z^{o Δ x}[T(n) = T, y ↔ H]`, `S = T ∪ θ T`. -/
theorem bubbleReduce_insert_sources (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β)
    {T : Finset V} (hT : T ⊆ L) {o x : V} (ho : o ∈ T) (hx : x ∈ T) (y : V) :
    graphGibbs (T ∪ T.image θ) (bubbleInduced E (T ∪ T.image θ)) (fun _ ↦ β)
        (fun S ↦ spin S o * spin S x) *
      bubbleCurrentSum E (fun _ ↦ β) ∅
        (fun n ↦ bubbleFree E θ L H L n = T ∧ bubbleConnH E θ L H n y) =
      bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
        (fun n ↦ bubbleFree E θ L H L n = T ∧ bubbleConnH E θ L H n y) := by
  have hJ : ∀ e ∈ bubbleInduced E (T ∪ T.image θ), (0 : ℝ) ≤ (fun _ : Sym2 V ↦ β) e :=
    fun _ _ ↦ hβ
  have hoS : o ∈ T ∪ T.image θ := Finset.mem_union_left _ ho
  have hxS : x ∈ T ∪ T.image θ := Finset.mem_union_left _ hx
  have hA : symmDiff ({o} : Set V) {x} ⊆ ((T ∪ T.image θ : Finset V) : Set V) := by
    intro v hv
    rcases hv with ⟨h, -⟩ | ⟨h, -⟩
    · rw [Set.mem_singleton_iff.1 h]
      exact hoS
    · rw [Set.mem_singleton_iff.1 h]
      exact hxS
  rw [bubbleReduce_factor hRS β hβ hT y ∅ (Set.empty_subset _),
    bubbleReduce_factor hRS β hβ hT y _ hA,
    bubble_graphGibbs_pair _ _ _
      (bubbleInduced_valid (fun e he ↦ (hRS.valid e he).1) (T ∪ T.image θ)) hJ hoS hxS,
    ← mul_assoc, div_mul_cancel₀ _ (currentSum_empty_pos _ _ hJ).ne']

/-- **Griffiths' inequality** for the induced graphs of two nested vertex sets:
`⟨σ_o σ_x⟩_{S'} ≤ ⟨σ_o σ_x⟩_S` for `o, x ∈ S' ⊆ S`. -/
theorem bubbleReduce_griffiths (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (β : ℝ)
    (hβ : 0 ≤ β) {S' S : Finset V} (hS : S' ⊆ S) {o x : V} (ho : o ∈ S') (hx : x ∈ S') :
    graphGibbs S' (bubbleInduced E S') (fun _ ↦ β) (fun T ↦ spin T o * spin T x) ≤
      graphGibbs S (bubbleInduced E S) (fun _ ↦ β) (fun T ↦ spin T o * spin T x) := by
  have hf : (fun T : Finset V ↦ spin T o * spin T x) =
      fun T ↦ ∏ v ∈ symmDiff ({o} : Finset V) {x}, spin T v := by
    funext T
    rw [← prod_spin_mul_prod_spin, Finset.prod_singleton, Finset.prod_singleton]
  have hsub : symmDiff ({o} : Finset V) {x} ⊆ S' := by
    intro v hv
    rcases Finset.mem_symmDiff.1 hv with ⟨h, -⟩ | ⟨h, -⟩
    · rwa [Finset.mem_singleton.1 h]
    · rwa [Finset.mem_singleton.1 h]
  rw [hf, ← graphGibbs_superset_vertices S' S (bubbleInduced E S') (fun _ ↦ β)
    (fun e he ↦ (mem_bubbleInduced.1 he).2) hS _ hsub]
  exact graphGibbs_mono_edges S (bubbleInduced E S') (bubbleInduced E S) (fun _ ↦ β)
    (bubbleInduced_valid hE S) (fun _ _ ↦ hβ) (bubbleInduced_mono E hS) _ (hsub.trans hS)

/-! ### Decomposition over the values of the random set -/

/-- **Griffiths' step** (the paper's (2.20)–(2.21)), pointwise: the local correlation is bounded
by the correlation in the symmetric set `G(n) = T(n) ∪ θ T(n)`, written as a sum over the
possible values `T ∋ o, x` of `T(n) = {z ∈ L : z ↮ H}`. -/
theorem bubbleReduce_localCorr_le (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β)
    (U : Finset V) (hU : U ⊆ L) (o x y : V) (n : E → ℕ) :
    bubbleLocalCorr E θ L H U β o x y n ≤
      ∑ T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T),
        graphGibbs (T ∪ T.image θ) (bubbleInduced E (T ∪ T.image θ)) (fun _ ↦ β)
            (fun S ↦ spin S o * spin S x) *
          Set.indicator {n : E → ℕ | bubbleFree E θ L H L n = T ∧ bubbleConnH E θ L H n y}
            (fun _ ↦ 1) n := by
  classical
  have hnn : ∀ T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T),
      0 ≤ graphGibbs (T ∪ T.image θ) (bubbleInduced E (T ∪ T.image θ)) (fun _ ↦ β)
          (fun S ↦ spin S o * spin S x) *
        Set.indicator {n : E → ℕ | bubbleFree E θ L H L n = T ∧ bubbleConnH E θ L H n y}
          (fun _ ↦ (1 : ℝ)) n := by
    intro T hT
    have hT' := (Finset.mem_filter.1 hT).2
    refine mul_nonneg (bubble_graphGibbs_pair_nonneg _ _ _
      (bubbleInduced_valid (fun e he ↦ (hRS.valid e he).1) _) (fun _ _ ↦ hβ)
      (Finset.mem_union_left _ hT'.1) (Finset.mem_union_left _ hT'.2))
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) n)
  unfold bubbleLocalCorr
  rw [Set.indicator_apply]
  split_ifs with h
  · obtain ⟨ho, hx, hy⟩ := h
    have hsub : bubbleFree E θ L H U n ⊆ bubbleFree E θ L H L n := by
      intro z hz
      rw [mem_bubbleFree] at hz ⊢
      exact ⟨hU hz.1, hz.2⟩
    have hmem : bubbleFree E θ L H L n ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T) :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (bubbleFree_subset E θ L H L n),
        hsub ho, hsub hx⟩
    refine le_trans ?_ (Finset.single_le_sum hnn hmem)
    rw [Set.indicator_of_mem (by exact ⟨rfl, hy⟩), mul_one]
    exact bubbleReduce_griffiths E (fun e he ↦ (hRS.valid e he).1) β hβ
      (hsub.trans Finset.subset_union_left) ho hx
  · exact Finset.sum_nonneg hnn

/-- **Resummation** (the paper's (2.24)), pointwise: the events `{T(n) = T, y ↔ H}`, `T ∋ o, x`,
are disjoint and contained in `{o ↮ H, x ↮ H, y ↔ H}`. -/
theorem bubbleReduce_sum_indicator_le (o x y : V) (n : E → ℕ) :
    ∑ T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T),
        Set.indicator {n : E → ℕ | bubbleFree E θ L H L n = T ∧ bubbleConnH E θ L H n y}
          (fun _ ↦ (1 : ℝ)) n ≤
      Set.indicator {n : E → ℕ | ¬ bubbleConnH E θ L H n o ∧ ¬ bubbleConnH E θ L H n x ∧
        bubbleConnH E θ L H n y} (fun _ ↦ 1) n := by
  classical
  by_cases h : ¬ bubbleConnH E θ L H n o ∧ ¬ bubbleConnH E θ L H n x ∧ bubbleConnH E θ L H n y
  · rw [Set.indicator_of_mem (by exact h)]
    calc ∑ T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T),
          Set.indicator {n : E → ℕ | bubbleFree E θ L H L n = T ∧ bubbleConnH E θ L H n y}
            (fun _ ↦ (1 : ℝ)) n
        ≤ ∑ T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T),
            if bubbleFree E θ L H L n = T then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          rw [Set.indicator_apply]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exact absurd h1.1 h2
          · exact zero_le_one
          · exact le_rfl
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq]
          split_ifs
          · exact le_rfl
          · exact zero_le_one
  · rw [Set.indicator_of_notMem (by exact h)]
    refine (Finset.sum_eq_zero fun T hT ↦ ?_).le
    refine Set.indicator_of_notMem ?_ _
    rintro ⟨rfl, hy⟩
    have hT' := (Finset.mem_filter.1 hT).2
    exact h ⟨(mem_bubbleFree.1 hT'.1).2, (mem_bubbleFree.1 hT'.2).2, hy⟩

/-- **Lemma 2.5, first half** (locked): Griffiths' inequality and the conditioning on the set of
points not connected to the plane reduce the expectation of the local correlation to a current
sum with sources `{o} Δ {x}`. -/
theorem bubble_lemma25_reduce (hRS : BubbleRS Vs E θ L H) (β : ℝ) (hβ : 0 ≤ β) (U : Finset V)
    (hU : U ⊆ L) (o x y : V) (ho : o ∈ L) (hx : x ∈ L) (hy : y ∈ L ∪ H) :
    bubbleMean E (fun _ ↦ β) (bubbleLocalCorr E θ L H U β o x y) ≤
      bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
          (fun n ↦ ¬ bubbleConnH E θ L H n o ∧ ¬ bubbleConnH E θ L H n x ∧
            bubbleConnH E θ L H n y) /
        currentSum E (fun _ ↦ β) ∅ := by
  classical
  -- `o, x ∈ L` and `y ∈ L ∪ H` are not needed: the functional vanishes unless `o, x ∈ U ⊆ L`
  have _ := ho
  have _ := hx
  have _ := hy
  have hJ : ∀ e ∈ E, (0 : ℝ) ≤ (fun _ : Sym2 V ↦ β) e := fun _ _ ↦ hβ
  have hZ := currentSum_empty_pos E (fun _ ↦ β) hJ
  rw [bubbleMean]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  -- the indicator of `{T(n) = T, y ↔ H}` and the correlation in `T ∪ θ T`
  set ind : Finset V → (E → ℕ) → ℝ := fun T ↦
    Set.indicator {n : E → ℕ | bubbleFree E θ L H L n = T ∧ bubbleConnH E θ L H n y}
      (fun _ ↦ 1) with hind
  set c : Finset V → ℝ := fun T ↦
    graphGibbs (T ∪ T.image θ) (bubbleInduced E (T ∪ T.image θ)) (fun _ ↦ β)
      (fun S ↦ spin S o * spin S x) with hc
  have hind1 : ∀ T n, |ind T n| ≤ 1 := by
    intro T n
    show |Set.indicator {n : E → ℕ | bubbleFree E θ L H L n = T ∧ bubbleConnH E θ L H n y}
      (fun _ ↦ (1 : ℝ)) n| ≤ 1
    rw [Set.indicator_apply]
    split_ifs <;> simp
  have hc1 : ∀ T, |c T| ≤ 1 := fun T ↦ bubble_abs_graphGibbs_pair_le_one _ _ _ _ _
  have hcind : ∀ T n, |c T * ind T n| ≤ 1 := by
    intro T n
    rw [abs_mul, ← one_mul (1 : ℝ)]
    exact mul_le_mul (hc1 T) (hind1 T n) (abs_nonneg _) zero_le_one
  have hcard : ∀ (f : Finset V → (E → ℕ) → ℝ), (∀ T n, |f T n| ≤ 1) → ∀ n,
      |∑ T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T), f T n| ≤
        ((L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T)).card : ℝ) := by
    intro f hf n
    calc |∑ T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T), f T n|
        ≤ ∑ T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T), |f T n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T), (1 : ℝ) :=
          Finset.sum_le_sum fun T _ ↦ hf T n
      _ = ((L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  calc bubbleCurrentExp E (fun _ ↦ β) ∅ (bubbleLocalCorr E θ L H U β o x y)
      ≤ bubbleCurrentExp E (fun _ ↦ β) ∅
          (fun n ↦ ∑ T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T), c T * ind T n) :=
        bubbleCurrentExp_mono E _ hJ ∅ _ _ 1 _ (abs_bubbleLocalCorr_le_one E θ L H U β o x y)
          (hcard (fun T n ↦ c T * ind T n) hcind)
          (fun n _ ↦ bubbleReduce_localCorr_le hRS β hβ U hU o x y n)
    _ = ∑ T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T),
          bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
            (fun n ↦ bubbleFree E θ L H L n = T ∧ bubbleConnH E θ L H n y) := by
        rw [bubbleCurrentExp_finset_sum E _ hJ ∅ _ (fun T n ↦ c T * ind T n) 1
          (fun T _ n ↦ hcind T n)]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hT' := Finset.mem_filter.1 hT
        rw [bubbleCurrentExp_const_mul,
          ← bubbleReduce_insert_sources hRS β hβ (Finset.mem_powerset.1 hT'.1) hT'.2.1
            hT'.2.2 y, bubbleCurrentSum_eq_exp]
    _ = bubbleCurrentExp E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
          (fun n ↦ ∑ T ∈ L.powerset.filter (fun T ↦ o ∈ T ∧ x ∈ T), ind T n) := by
        rw [bubbleCurrentExp_finset_sum E _ hJ _ _ (fun T n ↦ ind T n) 1
          (fun T _ n ↦ hind1 T n)]
        exact Finset.sum_congr rfl fun T _ ↦ bubbleCurrentSum_eq_exp E _ _ _
    _ ≤ bubbleCurrentExp E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
          (Set.indicator {n : E → ℕ | ¬ bubbleConnH E θ L H n o ∧
            ¬ bubbleConnH E θ L H n x ∧ bubbleConnH E θ L H n y} fun _ ↦ 1) := by
        refine bubbleCurrentExp_mono E _ hJ _ _ _ _ 1 (hcard (fun T n ↦ ind T n) hind1)
          (fun n ↦ ?_) (fun n _ ↦ bubbleReduce_sum_indicator_le o x y n)
        rw [Set.indicator_apply]
        split_ifs <;> simp
    _ = bubbleCurrentSum E (fun _ ↦ β) (symmDiff ({o} : Set V) {x})
          (fun n ↦ ¬ bubbleConnH E θ L H n o ∧ ¬ bubbleConnH E θ L H n x ∧
            bubbleConnH E θ L H n y) := (bubbleCurrentSum_eq_exp E _ _ _).symm

end Ising3D
