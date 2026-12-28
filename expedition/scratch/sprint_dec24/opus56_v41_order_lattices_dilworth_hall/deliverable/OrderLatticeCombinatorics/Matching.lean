import OrderLatticeCombinatorics.Chains

/-!
# Matchings and covers: Gallai, König, Hall, regular decompositions, odd cycles

König's theorem is derived from Dilworth's theorem, Hall's theorem from König's theorem, and the
decomposition of regular bipartite graphs from Hall's theorem. The last section goes back from
matchings to chain covers.
-/

namespace OrderLatticeCombinatorics

universe u v

/-- A simple graph. -/
structure Graph (V : Type u) where
  /-- Adjacency. -/
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  irrefl : ∀ x, ¬ adj x x

/-- The endpoints of a list of edges, in order. -/
def endpoints {V : Type u} (M : List (V × V)) : List V := M.flatMap fun e => [e.1, e.2]

section Graphs
variable {V : Type u} (G : Graph V)

/-- A list of edges in which no vertex occurs twice. -/
def IsMatching (M : List (V × V)) : Prop :=
  (∀ e, e ∈ M → G.adj e.1 e.2) ∧ (endpoints M).Nodup

/-- A set of vertices that meets every edge. -/
def IsCover (C : V → Prop) : Prop := ∀ x y, G.adj x y → C x ∨ C y

/-- A set of vertices without an edge inside. -/
def IsIndependent (S : V → Prop) : Prop := ∀ x y, S x → S y → ¬ G.adj x y

/-- A two-colouring of the vertices such that every edge has ends of different colour. -/
def IsBipartition (side : V → Bool) : Prop := ∀ x y, G.adj x y → side x ≠ side y

/-- The largest number of edges in a matching. -/
noncomputable def matchingNumber : Nat := greatest fun k => ∃ M, IsMatching G M ∧ M.length = k

/-- The least size of a vertex cover. -/
noncomputable def coverNumber [Fintype V] : Nat := least fun k => ∃ C, IsCover G C ∧ card C = k

/-- The largest size of an independent set. -/
noncomputable def independenceNumber [Fintype V] : Nat :=
  greatest fun k => ∃ S, IsIndependent G S ∧ card S = k

variable {G}

theorem length_endpoints (M : List (V × V)) : (endpoints M).length = 2 * M.length := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [endpoints, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

/-- Choosing one endpoint of every matching edge gives distinct vertices. -/
theorem matching_select {M : List (V × V)} (h : (endpoints M).Nodup) (g : V × V → V)
    (hg : ∀ e, g e = e.1 ∨ g e = e.2) : (M.map g).Nodup := by
  refine List.pairwise_map.2 ((List.pairwise_flatMap.1 h).2.imp fun {a b} hab => ?_)
  refine hab _ ?_ _ ?_
  · rcases hg a with h | h <;> simp [h]
  · rcases hg b with h | h <;> simp [h]

/-- Weak duality: a matching is not larger than a cover. -/
theorem matching_le_cover [Fintype V] {M : List (V × V)} {C : V → Prop} (hM : IsMatching G M)
    (hC : IsCover G C) : M.length ≤ card C := by
  classical
  let g : V × V → V := fun e => if C e.1 then e.1 else e.2
  rw [← List.length_map (f := g)]
  refine length_le_card (matching_select hM.2 g fun e => ?_) fun x hx => ?_
  · by_cases h : C e.1 <;> simp [g, h]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    by_cases h : C e.1
    · simp [g, h]
    · simpa [g, h] using (hC _ _ (hM.1 e he)).resolve_left h

theorem matchingNumber_spec [Fintype V] :
    IsGreatest (fun k => ∃ M, IsMatching G M ∧ M.length = k) (matchingNumber G) :=
  isGreatest_greatest (n₀ := 0) ⟨[], ⟨fun _ h => (List.not_mem_nil h).elim, List.nodup_nil⟩, rfl⟩
    (b := size V) fun _ ⟨M, hM, h⟩ => by
      rw [← h, ← card_univ]
      exact matching_le_cover hM fun _ _ _ => .inl trivial

theorem coverNumber_spec [Fintype V] :
    IsLeast (fun k => ∃ C, IsCover G C ∧ card C = k) (coverNumber G) :=
  isLeast_least (n₀ := card fun _ => True) ⟨_, fun _ _ _ => .inl trivial, rfl⟩

theorem independenceNumber_spec [Fintype V] :
    IsGreatest (fun k => ∃ S, IsIndependent G S ∧ card S = k) (independenceNumber G) :=
  isGreatest_greatest (n₀ := 0) ⟨fun _ => False, fun _ _ h => h.elim, card_empty fun _ h => h⟩
    (b := size V) fun _ ⟨S, _, h⟩ => h ▸ card_le_size S

/-- `ν(G) ≤ τ(G)` for every finite graph. -/
theorem matchingNumber_le_coverNumber [Fintype V] : matchingNumber G ≤ coverNumber G := by
  obtain ⟨M, hM, h1⟩ := (matchingNumber_spec (G := G)).1
  obtain ⟨C, hC, h2⟩ := (coverNumber_spec (G := G)).1
  exact h1 ▸ h2 ▸ matching_le_cover hM hC

/-- A matching and a cover of the same size certify both numbers. -/
theorem matching_certificate [Fintype V] {k : Nat} {M : List (V × V)} {C : V → Prop}
    (hM : IsMatching G M) (hC : IsCover G C) (h1 : M.length = k) (h2 : card C = k) :
    matchingNumber G = k ∧ coverNumber G = k :=
  ⟨greatest_eq ⟨⟨M, hM, h1⟩, by rintro _ ⟨N, hN, rfl⟩; exact h2 ▸ matching_le_cover hN hC⟩,
    least_eq ⟨⟨C, hC, h2⟩, by rintro _ ⟨D, hD, rfl⟩; exact h1 ▸ matching_le_cover hM hD⟩⟩

/-- A set is independent exactly when its complement is a cover. -/
theorem independent_iff_cover {S : V → Prop} : IsIndependent G S ↔ IsCover G fun x => ¬ S x := by
  classical
  refine ⟨fun h x y hxy => ?_, fun h x y hx hy hxy => (h x y hxy).elim (· hx) (· hy)⟩
  by_cases hx : S x
  · exact .inr fun hy => h x y hx hy hxy
  · exact .inl hx

variable (G) in
/-- **Gallai's identity** `α(G) + τ(G) = |V|`, for every finite graph. -/
theorem gallai [Fintype V] : independenceNumber G + coverNumber G = size V := by
  obtain ⟨S, hS, h1⟩ := (independenceNumber_spec (G := G)).1
  obtain ⟨C, hC, h2⟩ := (coverNumber_spec (G := G)).1
  have h3 := (coverNumber_spec (G := G)).2 _ ⟨_, independent_iff_cover.1 hS, rfl⟩
  have hC' : IsIndependent G fun x => ¬ C x := fun x y hx hy hxy => (hC x y hxy).elim hx hy
  have h4 := (independenceNumber_spec (G := G)).2 _ ⟨_, hC', rfl⟩
  have h5 := card_compl S
  have h6 := card_compl C
  omega

/-! ## König's theorem from Dilworth's theorem -/

/-- The order of height two attached to a bipartite graph: `x` is below `y` when they are equal or
when `x` is on the `false` side, `y` on the `true` side, and they are adjacent. -/
@[instance_reducible] def bipartitePoset (G : Graph V) (side : V → Bool) : Poset V where
  le x y := x = y ∨ (side x = false ∧ side y = true ∧ G.adj x y)
  le_refl _ := .inl rfl
  le_antisymm h h' := by
    rcases h with h | h
    · exact h
    rcases h' with h' | h'
    · exact h'.symm
    · exact absurd (h.1.symm.trans h'.2.1) (by decide)
  le_trans h h' := by
    rcases h with rfl | h
    · exact h'
    rcases h' with rfl | h'
    · exact .inr h
    · exact absurd (h'.1.symm.trans h.2.1) (by decide)

/-- **König's theorem.** In every finite bipartite graph the largest matching and the smallest
vertex cover have the same size. The proof applies Dilworth's theorem to `bipartitePoset`. -/
theorem konig [Fintype V] {side : V → Bool} (hside : IsBipartition G side) :
    matchingNumber G = coverNumber G := by
  classical
  letI := bipartitePoset G side
  refine Nat.le_antisymm matchingNumber_le_coverNumber ?_
  -- a chain colouring with `width` colours and a largest antichain
  obtain ⟨f, hk, hf⟩ := covered_iff_colouring.1 (covered_by_width (α := V))
  obtain ⟨a, ha, hac⟩ := (width_spec (α := V)).1
  have hind : IsIndependent G a := by
    intro x y hx hy hxy
    have hne : x ≠ y := fun e => G.irrefl x (by rw [← e] at hxy; exact hxy)
    have hs := hside x y hxy
    cases hsx : side x <;> cases hsy : side y
    · exact hs (hsx.trans hsy.symm)
    · exact hne (ha x y hx hy (.inr ⟨hsx, hsy, hxy⟩))
    · exact hne (ha y x hy hx (.inr ⟨hsy, hsx, G.symm hxy⟩)).symm
    · exact hs (hsx.trans hsy.symm)
  have hcov := (coverNumber_spec (G := G)).2 _ ⟨_, independent_iff_cover.1 hind, rfl⟩
  have hcompl := card_compl a
  -- two elements of one class and one side are equal
  have hsame : ∀ x y, side x = side y → f x = f y → x = y := by
    intro x y hs he
    rcases hf x y trivial trivial he with (h | h) | (h | h)
    · exact h
    · exact absurd (h.1.symm.trans (hs.trans h.2.1)) (by decide)
    · exact h.symm
    · exact absurd (h.1.symm.trans (hs.symm.trans h.2.1)) (by decide)
  -- the classes with two elements form a matching
  let P : V → Prop := fun x => side x = false ∧ ∃ y, side y = true ∧ f x = f y
  let p : V → V := fun x => if h : ∃ y, side y = true ∧ f x = f y then h.choose else x
  have hp : ∀ x, P x → side (p x) = true ∧ f x = f (p x) := by
    intro x hx
    simp only [p, hx.2, ↓reduceDIte]
    exact hx.2.choose_spec
  obtain ⟨l, hl, hlc, hlP⟩ := exists_list P
  have hM : IsMatching G (l.map fun x => (x, p x)) := by
    constructor
    · intro e he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      have hx := (hlP x).1 hx
      have h2 := hp x hx
      have hne : x ≠ p x := fun e => by
        have h3 := h2.1
        rw [← e, hx.1] at h3
        cases h3
      rcases hf x (p x) trivial trivial h2.2 with (h | h) | (h | h)
      · exact absurd h hne
      · exact h.2.2
      · exact absurd h.symm hne
      · exact G.symm h.2.2
    · refine List.pairwise_flatMap.2 ⟨fun e he => ?_, List.pairwise_map.2 ?_⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
        have hx := (hlP x).1 hx
        have hne : x ≠ p x := fun e => by
          have h3 := (hp x hx).1
          rw [← e, hx.1] at h3
          cases h3
        simpa using hne
      · refine (List.Pairwise.and_mem.1 hl).imp fun {x y} ⟨hx, hy, hxy⟩ => ?_
        have hx := (hlP x).1 hx
        have hy := (hlP y).1 hy
        have h1 := hp x hx
        have h2 := hp y hy
        intro u hu v hv e
        subst e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with e | e
        · exact hxy e
        · have h3 := hx.1; rw [e, h2.1] at h3; cases h3
        · have h3 := hy.1; rw [← e, h1.1] at h3; cases h3
        · exact hxy (hsame x y (hx.1.trans hy.1.symm) (h1.2.trans ((congrArg f e).trans h2.2.symm)))
  have hνl := (matchingNumber_spec (G := G)).2 _ ⟨_, hM, rfl⟩
  rw [List.length_map, hlc] at hνl
  -- every vertex outside `P` and on the left, or on the right, has its own colour
  have hcount : card (fun x => ¬ P x) ≤ width V := by
    refine card_le_of_colour f (fun x _ => hk x trivial) fun x y hx hy he => ?_
    by_cases hs : side x = side y
    · exact hsame x y hs he
    · cases hsx : side x <;> cases hsy : side y
      · exact absurd (hsx.trans hsy.symm) hs
      · exact absurd ⟨hsx, y, hsy, he⟩ hx
      · exact absurd ⟨hsy, x, hsx, he.symm⟩ hy
      · exact absurd (hsx.trans hsy.symm) hs
  have hPc := card_compl P
  omega

end Graphs

/-! ## Hall's theorem -/

section Hall
variable {L : Type u} {R : Type v}

/-- The bipartite graph of a relation. -/
def bip (E : L → R → Prop) : Graph (L ⊕ R) where
  adj
    | .inl x, .inr y => E x y
    | .inr y, .inl x => E x y
    | _, _ => False
  symm {x y} h := by cases x <;> cases y <;> exact h
  irrefl x h := by cases x <;> exact h

theorem bip_bipartition (E : L → R → Prop) : IsBipartition (bip E) Sum.isLeft := by
  intro x y h
  cases x <;> cases y <;> first | exact h.elim | simp

/-- A list of related pairs in which no left element and no right element occurs twice. -/
def IsPairing (E : L → R → Prop) (Q : List (L × R)) : Prop :=
  (∀ q, q ∈ Q → E q.1 q.2) ∧ (Q.map Prod.fst).Nodup ∧ (Q.map Prod.snd).Nodup

/-- Matchings of `bip E` are the same as pairings, with the same sizes. -/
theorem matching_iff_pairing (E : L → R → Prop) (k : Nat) :
    (∃ M, IsMatching (bip E) M ∧ M.length = k) ↔ ∃ Q, IsPairing E Q ∧ Q.length = k := by
  constructor
  · rintro ⟨M, ⟨hadj, hM⟩, rfl⟩
    have key : ∃ Q : List (L × R), IsPairing E Q ∧ Q.length = M.length ∧
        ∀ q, q ∈ Q → Sum.inl q.1 ∈ endpoints M ∧ Sum.inr q.2 ∈ endpoints M := by
      induction M with
      | nil => exact ⟨[], ⟨fun _ h => (List.not_mem_nil h).elim, .nil, .nil⟩, rfl,
          fun _ h => (List.not_mem_nil h).elim⟩
      | cons e M ih =>
        have he : endpoints (e :: M) = e.1 :: e.2 :: endpoints M := rfl
        rw [he, List.nodup_cons, List.nodup_cons] at hM
        obtain ⟨h1, h2, h3⟩ := hM
        obtain ⟨Q, ⟨hQ, hQ1, hQ2⟩, hl, hmem⟩ := ih (fun e h => hadj e (.tail _ h)) h3
        have build : ∀ x y, E x y → Sum.inl x ∉ endpoints M → Sum.inr y ∉ endpoints M →
            Sum.inl x ∈ endpoints (e :: M) → Sum.inr y ∈ endpoints (e :: M) →
            ∃ Q : List (L × R), IsPairing E Q ∧ Q.length = (e :: M).length ∧
              ∀ q, q ∈ Q → Sum.inl q.1 ∈ endpoints (e :: M) ∧ Sum.inr q.2 ∈ endpoints (e :: M) := by
          intro x y hxy hx hy hx' hy'
          refine ⟨(x, y) :: Q, ⟨?_, ?_, ?_⟩, by simp [hl], ?_⟩
          · intro q hq
            rcases List.mem_cons.1 hq with rfl | hq
            · exact hxy
            · exact hQ q hq
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun h => ?_, hQ1⟩
            obtain ⟨q, hq, e⟩ := List.mem_map.1 h
            exact hx ((show q.1 = x from e) ▸ (hmem q hq).1)
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun h => ?_, hQ2⟩
            obtain ⟨q, hq, e⟩ := List.mem_map.1 h
            exact hy ((show q.2 = y from e) ▸ (hmem q hq).2)
          · intro q hq
            rcases List.mem_cons.1 hq with rfl | hq
            · exact ⟨hx', hy'⟩
            · rw [he]; exact ⟨.tail _ (.tail _ (hmem q hq).1), .tail _ (.tail _ (hmem q hq).2)⟩
        have ha := hadj e (.head _)
        have h1 : e.1 ∉ endpoints M := fun h => h1 (.tail _ h)
        obtain ⟨a, b⟩ := e
        cases a with
        | inl x => cases b with
          | inl y => exact ha.elim
          | inr y => exact build x y ha h1 h2 (.head _) (.tail _ (.head _))
        | inr y => cases b with
          | inl x => exact build x y ha h2 h1 (.tail _ (.head _)) (.head _)
          | inr x => exact ha.elim
    obtain ⟨Q, h, h', _⟩ := key
    exact ⟨Q, h, h'⟩
  · rintro ⟨Q, ⟨hQ, h1, h2⟩, rfl⟩
    refine ⟨Q.map fun q => (.inl q.1, .inr q.2), ⟨fun e he => ?_, ?_⟩, List.length_map _⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
      exact hQ q hq
    · refine List.pairwise_flatMap.2 ⟨fun e he => ?_, List.pairwise_map.2 ?_⟩
      · obtain ⟨q, _, rfl⟩ := List.mem_map.1 he
        simp
      · refine (List.pairwise_map.1 h1).imp₂ (fun {p q} (hp : p.1 ≠ q.1) (hq : p.2 ≠ q.2) => ?_)
          (List.pairwise_map.1 h2)
        intro a ha b hb e
        subst e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with e | e
        · exact hp (Sum.inl.inj e)
        · cases e
        · cases e
        · exact hq (Sum.inr.inj e)

/-- The neighbours of a set `S` of left elements. -/
def nbhd (E : L → R → Prop) (S : L → Prop) : R → Prop := fun y => ∃ x, S x ∧ E x y

variable [Fintype L] [Fintype R]

/-- The deficiency `max (|S| - |N(S)|)` over all sets `S` of left elements. The empty set gives
zero, so cutting negative differences off at zero does not change the maximum. -/
noncomputable def deficiency (E : L → R → Prop) : Nat :=
  greatest fun d => ∃ S : L → Prop, card S - card (nbhd E S) = d

/-- Every set `S` of left elements limits the size of a matching. -/
theorem matching_add_card_le (E : L → R → Prop) (S : L → Prop) :
    matchingNumber (bip E) + card S ≤ size L + card (nbhd E S) := by
  classical
  let C : L ⊕ R → Prop := fun | .inl x => ¬ S x | .inr y => nbhd E S y
  have hE : ∀ x y, E x y → ¬ S x ∨ nbhd E S y := fun x y h =>
    (Classical.em (S x)).elim (fun hs => .inr ⟨x, hs, h⟩) .inl
  have hC : IsCover (bip E) C := by
    intro u v h
    cases u with
    | inl x => cases v with
      | inl y => exact h.elim
      | inr y => exact hE x y h
    | inr y => cases v with
      | inl x => exact (hE x y h).symm
      | inr z => exact h.elim
  obtain ⟨M, hM, h1⟩ := (matchingNumber_spec (G := bip E)).1
  have h2 := matching_le_cover hM hC
  rw [card_sum] at h2
  have h3 := card_compl S
  change M.length ≤ card (fun x => ¬ S x) + card (nbhd E S) at h2
  omega

/-- **The deficiency form of Hall's theorem**: `ν(G) + max (|S| - |N(S)|) = |L|`. -/
theorem hall_deficiency (E : L → R → Prop) : matchingNumber (bip E) + deficiency E = size L := by
  classical
  have h0 := matching_add_card_le E fun _ => False
  rw [card_empty (s := nbhd E fun _ => False) fun _ h => h.elim fun _ h => h.1,
    card_empty fun _ h => h] at h0
  obtain ⟨C, hC, h1⟩ := (coverNumber_spec (G := bip E)).1
  rw [← konig (bip_bipartition E), card_sum] at h1
  have h2 : card (nbhd E fun x => ¬ C (.inl x)) ≤ card fun y => C (.inr y) :=
    card_mono fun y ⟨x, hx, hxy⟩ => (hC (.inl x) (.inr y) hxy).resolve_left hx
  have h3 := card_compl fun x => C (.inl x)
  have h4 := matching_add_card_le E fun x => ¬ C (.inl x)
  have h5 : deficiency E = size L - matchingNumber (bip E) := by
    refine greatest_eq ⟨⟨fun x => ¬ C (.inl x), by omega⟩, ?_⟩
    rintro _ ⟨S, rfl⟩
    have := matching_add_card_le E S
    omega
  omega

/-- **Hall's marriage theorem.** The left side can be matched into the right side exactly when
every set `S` of left elements has at least `|S|` neighbours. -/
theorem hall (E : L → R → Prop) :
    (∃ f : L → R, (∀ x, E x (f x)) ∧ ∀ x y, f x = f y → x = y) ↔
      ∀ S : L → Prop, card S ≤ card (nbhd E S) := by
  constructor
  · rintro ⟨f, hf, hinj⟩ S
    exact card_le_of_inj f (fun x hx => ⟨x, hx, hf x⟩) fun x y _ _ => hinj x y
  · intro h
    have hd : deficiency E = 0 := greatest_eq
      ⟨⟨fun _ => False, by rw [card_empty fun _ h => h]; omega⟩, by
        rintro _ ⟨S, rfl⟩; have := h S; omega⟩
    have h1 := hall_deficiency E
    rw [hd, Nat.add_zero] at h1
    obtain ⟨Q, ⟨hQ, hQ1, hQ2⟩, hl⟩ :=
      (matching_iff_pairing E _).1 (matchingNumber_spec (G := bip E)).1
    have hall : ∀ x, x ∈ Q.map Prod.fst := by
      intro x
      refine eq_of_card_le (s := fun x => x ∈ Q.map Prod.fst) (t := fun _ => True)
        (fun _ _ => trivial) ?_ x trivial
      rw [card_univ, card_eq_length hQ1 fun _ => Iff.rfl, List.length_map, hl, h1]
      exact Nat.le_refl _
    have hex : ∀ x, ∃ y, (x, y) ∈ Q := fun x => by
      obtain ⟨⟨a, b⟩, hq, rfl⟩ := List.mem_map.1 (hall x)
      exact ⟨b, hq⟩
    refine ⟨fun x => (hex x).choose, fun x => hQ _ (hex x).choose_spec, fun x y e => ?_⟩
    exact congrArg Prod.fst (inj_of_nodup_map hQ2 (hex x).choose_spec (hex y).choose_spec e)

/-- A set with too few neighbours rules out a matching of the left side. -/
theorem hall_violator (E : L → R → Prop) (S : L → Prop) (h : card (nbhd E S) < card S) :
    ¬ ∃ f : L → R, (∀ x, E x (f x)) ∧ ∀ x y, f x = f y → x = y :=
  fun hf => absurd ((hall E).1 hf S) (Nat.not_le.2 h)

end Hall

/-! ## Regular bipartite graphs -/

section Regular
variable {L : Type u} {R : Type v} [Fintype L] [Fintype R]

/-- One-to-one and onto. -/
def IsBijective (f : L → R) : Prop := (∀ x y, f x = f y → x = y) ∧ ∀ y, ∃ x, f x = y

theorem bijective_of_size {f : L → R} (hf : ∀ x y, f x = f y → x = y) (h : size L = size R) :
    IsBijective f := by
  refine ⟨hf, fun y => ?_⟩
  refine eq_of_card_le (s := fun y => ∃ x, f x = y) (t := fun _ => True) (fun _ _ => trivial) ?_
    y trivial
  rw [card_univ, ← h, ← card_univ]
  exact card_le_of_inj f (fun x _ => ⟨x, rfl⟩) fun x y _ _ => hf x y

theorem card_fin_succ {n : Nat} (s : Fin (n + 1) → Prop) [Decidable (s 0)] :
    card s = card (fun i : Fin n => s i.succ) + if s 0 then 1 else 0 := by
  obtain ⟨l, hl, hc, hm⟩ := exists_list fun i : Fin n => s i.succ
  have hn : (l.map Fin.succ).Nodup := nodup_map_of_inj hl fun _ _ _ _ => Fin.succ_inj.1
  rw [← hc]
  by_cases h : s 0
  · simp only [h, ↓reduceIte]
    rw [card_eq_length (l := 0 :: l.map Fin.succ)]
    · simp
    · exact List.nodup_cons.2 ⟨fun h => by
        obtain ⟨_, _, e⟩ := List.mem_map.1 h; exact Fin.succ_ne_zero _ e, hn⟩
    · intro i
      cases i using Fin.cases with
      | zero => simp [h]
      | succ i => simp [hm, (Fin.succ_ne_zero i)]
  · simp only [h, ↓reduceIte]
    rw [card_eq_length (l := l.map Fin.succ) hn]
    · simp
    · intro i
      cases i using Fin.cases with
      | zero => simp [h, Fin.succ_ne_zero]
      | succ i => simp [hm]

/-- Equal positive row and column sums force the two sides to have the same size. -/
theorem size_eq_of_regular {k : Nat} (hk : 0 < k) (A : L → R → Nat)
    (hrow : ∀ x, sum (A x) = k) (hcol : ∀ y, sum (fun x => A x y) = k) : size L = size R := by
  have h1 : sum (fun x => sum (A x)) = size L * k := by rw [sum_congr hrow, sum_const]
  have h2 : sum (fun y => sum fun x => A x y) = size R * k := by rw [sum_congr hcol, sum_const]
  rw [sum_comm, h2] at h1
  exact (Nat.eq_of_mul_eq_mul_right hk h1).symm

/-- **The integer Birkhoff-von Neumann theorem.** A matrix of natural numbers whose rows and columns
all sum to `k` is a sum of `k` permutation matrices. Entries above one are allowed, so this covers
regular bipartite graphs with repeated edges. -/
theorem birkhoff_von_neumann (hsize : size L = size R) : ∀ (k : Nat) (A : L → R → Nat),
    (∀ x, sum (A x) = k) → (∀ y, sum (fun x => A x y) = k) →
    ∃ f : Fin k → L → R, (∀ i, IsBijective (f i)) ∧ ∀ x y, A x y = card fun i => f i x = y := by
  classical
  intro k
  induction k with
  | zero =>
    intro A hrow _
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun x y => ?_⟩
    have := le_sum y (A x)
    rw [hrow] at this
    rw [card_empty fun i : Fin 0 => i.elim0]
    omega
  | succ k ih =>
    intro A hrow hcol
    have hcond : ∀ S : L → Prop, card S ≤ card (nbhd (fun x y => 0 < A x y) S) := by
      intro S
      have h1 : (k + 1) * card S = sum fun x => sum fun y => if S x then A x y else 0 := by
        rw [← sum_ite_const]
        refine sum_congr fun x => ?_
        by_cases h : S x
        · simp only [h, ↓reduceIte]; exact (hrow x).symm
        · simp only [h, ↓reduceIte]; exact ((sum_const 0).trans (Nat.mul_zero _)).symm
      have h2 : (sum fun y => sum fun x => if S x then A x y else 0) ≤
          (k + 1) * card (nbhd (fun x y => 0 < A x y) S) := by
        rw [← sum_ite_const]
        refine sum_mono fun y => ?_
        by_cases h : nbhd (fun x y => 0 < A x y) S y
        · simp only [h, ↓reduceIte]
          rw [← hcol y]
          exact sum_mono fun x => by by_cases hx : S x <;> simp [hx]
        · simp only [h, ↓reduceIte]
          rw [sum_congr (g := fun _ => 0) fun x => ?_, sum_const, Nat.mul_zero]
          · exact Nat.le_refl _
          · by_cases hx : S x
            · simp only [hx, ↓reduceIte]
              exact Nat.eq_zero_of_not_pos fun hp => h ⟨x, hx, hp⟩
            · simp [hx]
      rw [sum_comm, ] at h1
      exact Nat.le_of_mul_le_mul_left (h1 ▸ h2) (Nat.succ_pos k)
    obtain ⟨g, hg, hinj⟩ := (hall _).2 hcond
    have hbij := bijective_of_size hinj hsize
    let B : L → R → Nat := fun x y => A x y - if g x = y then 1 else 0
    have hAB : ∀ x y, A x y = B x y + if g x = y then 1 else 0 := by
      intro x y
      by_cases h : g x = y
      · have := hg x; rw [h] at this; simp only [B, h, ↓reduceIte]; omega
      · simp [B, h]
    obtain ⟨f, hf, hfB⟩ := ih B
      (fun x => by
        have h := hrow x
        have h1 : sum (fun y => if g x = y then 1 else 0) = 1 :=
          (sum_single (g x) (fun y => if g x = y then 1 else 0) fun y hy => by
            simp only [Ne.symm hy, ↓reduceIte]).trans (by simp)
        rw [sum_congr (hAB x), sum_add, h1] at h
        exact Nat.succ.inj h)
      (fun y => by
        obtain ⟨x₀, hx₀⟩ := hbij.2 y
        have h := hcol y
        have h1 : sum (fun x => if g x = y then 1 else 0) = 1 :=
          (sum_single x₀ (fun x => if g x = y then 1 else 0) fun x hx => by
            have hne : g x ≠ y := fun e => hx (hinj x x₀ (e.trans hx₀.symm))
            simp only [hne, ↓reduceIte]).trans (by simp [hx₀])
        rw [sum_congr fun x => hAB x y, sum_add, h1] at h
        exact Nat.succ.inj h)
    refine ⟨fun i => Fin.cases g f i, fun i => ?_, fun x y => ?_⟩
    · cases i using Fin.cases with
      | zero => exact hbij
      | succ i => exact hf i
    · rw [card_fin_succ, hAB, hfB]
      rfl

/-- **One-factorization.** A `k`-regular finite bipartite graph with `k ≥ 1` has sides of equal size
and splits into `k` perfect matchings: every edge lies in exactly one of them. -/
theorem one_factorization {k : Nat} (hk : 0 < k) (E : L → R → Prop)
    (hrow : ∀ x, card (E x) = k) (hcol : ∀ y, card (fun x => E x y) = k) :
    size L = size R ∧ ∃ f : Fin k → L → R, (∀ i, IsBijective (f i)) ∧ (∀ i x, E x (f i x)) ∧
      ∀ x y, E x y → ∃ i, f i x = y ∧ ∀ j, f j x = y → j = i := by
  classical
  let A : L → R → Nat := fun x y => if E x y then 1 else 0
  have h1 : ∀ x, sum (A x) = k := fun x => (card_eq_sum (E x)).symm.trans (hrow x)
  have h2 : ∀ y, sum (fun x => A x y) = k := fun y =>
    (card_eq_sum fun x => E x y).symm.trans (hcol y)
  have hs := size_eq_of_regular hk A h1 h2
  obtain ⟨f, hf, hA⟩ := birkhoff_von_neumann hs k A h1 h2
  refine ⟨hs, f, hf, fun i x => ?_, fun x y hxy => ?_⟩
  · have := hA x (f i x)
    have hp : 0 < card fun j => f j x = f i x := card_pos.2 ⟨i, rfl⟩
    apply Classical.byContradiction
    intro h
    simp only [A, h, ↓reduceIte] at this
    omega
  · have h1 : card (fun i => f i x = y) = 1 := by rw [← hA]; simp [A, hxy]
    obtain ⟨i, hi⟩ := card_pos.1 (by rw [h1]; exact Nat.one_pos)
    refine ⟨i, hi, fun j hj => Classical.byContradiction fun hne => ?_⟩
    have := length_le_card (s := fun i => f i x = y) (l := [j, i]) (by simpa using hne) (by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hj
      · rw [List.mem_singleton.1 hz]; exact hi)
    rw [h1] at this
    exact absurd (show 2 ≤ 1 from this) (by decide)

end Regular

/-! ## Odd cycles -/

/-- The successor on `Fin n`, cyclically. -/
def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨if i.1 + 1 = n then 0 else i.1 + 1, by have := i.2; split <;> omega⟩

/-- The cycle with `n` vertices. -/
def cycle (n : Nat) : Graph (Fin n) where
  adj i j := i ≠ j ∧ (j = next i ∨ i = next j)
  symm h := ⟨h.1.symm, h.2.symm⟩
  irrefl _ h := h.1 rfl

/-- **Odd cycles.** On `C_{2k+1}` with `k ≥ 1` the matching number is `k` and the cover number is
`k + 1`. -/
theorem odd_cycle (k : Nat) (hk : 1 ≤ k) :
    matchingNumber (cycle (2 * k + 1)) = k ∧ coverNumber (cycle (2 * k + 1)) = k + 1 := by
  constructor
  · refine greatest_eq ⟨⟨(List.finRange k).map fun i => (⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩),
      ⟨fun e he => ?_, ?_⟩, by simp⟩, ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
      refine ⟨fun e => by have := congrArg Fin.val e; simp only at this; omega, .inl (Fin.ext ?_)⟩
      simp only [next]; split <;> omega
    · refine List.pairwise_flatMap.2 ⟨fun e he => ?_, List.pairwise_map.2 ?_⟩
      · obtain ⟨i, _, rfl⟩ := List.mem_map.1 he
        refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩⟩
        have := congrArg Fin.val (List.mem_singleton.1 h)
        simp only at this
        omega
      · refine (List.nodup_finRange k).imp fun {i j} hij x hx y hy e => ?_
        subst e
        have hij : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
        simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hx hy
        omega
    · rintro _ ⟨M, hM, rfl⟩
      have := length_le_card (s := fun _ => True) hM.2 fun _ _ => trivial
      rw [length_endpoints, card_univ, size_fin] at this
      omega
  · have lower : ∀ C, IsCover (cycle (2 * k + 1)) C → k + 1 ≤ card C := by
      intro C hC
      have hinj : ∀ i j : Fin (2 * k + 1), next i = next j → i = j := by
        intro i j h
        have h := congrArg Fin.val h
        simp only [next] at h
        apply Fin.ext
        have := i.2; have := j.2
        split at h <;> split at h <;> omega
      have h1 : card (fun i => C (next i)) ≤ card C :=
        card_le_of_inj next (fun _ h => h) fun i j _ _ => hinj i j
      have h2 : card (fun _ : Fin (2 * k + 1) => True) ≤ card C + card fun i => C (next i) := by
        refine Nat.le_trans (card_mono fun i _ => hC i (next i) ⟨fun e => ?_, .inl rfl⟩)
          (card_or_le _ _)
        have e := congrArg Fin.val e
        simp only [next] at e
        split at e <;> omega
      rw [card_univ, size_fin] at h2
      omega
    have hev : IsCover (cycle (2 * k + 1)) fun i => i.1 % 2 = 0 := by
      have key : ∀ i j : Fin (2 * k + 1), j = next i → i.1 % 2 = 0 ∨ j.1 % 2 = 0 := by
        rintro i _ rfl
        simp only [next]
        split <;> omega
      rintro i j ⟨_, h | h⟩
      · exact key i j h
      · exact (key j i h).symm
    refine least_eq ⟨⟨_, hev, Nat.le_antisymm ?_ (lower _ hev)⟩, ?_⟩
    · refine card_le_of_colour (fun i => i.1 / 2) (fun i _ => by have := i.2; omega) ?_
      intro i j hi hj e
      apply Fin.ext
      omega
    · rintro _ ⟨C, hC, rfl⟩; exact lower C hC

/-- König's equality fails on every odd cycle, so an odd cycle has no bipartition. -/
theorem odd_cycle_obstruction (k : Nat) (hk : 1 ≤ k) :
    matchingNumber (cycle (2 * k + 1)) < coverNumber (cycle (2 * k + 1)) ∧
      ¬ ∃ side, IsBipartition (cycle (2 * k + 1)) side := by
  obtain ⟨h1, h2⟩ := odd_cycle k hk
  refine ⟨by omega, fun ⟨_, hs⟩ => ?_⟩
  have := konig hs
  omega

/-- The two smallest cases: the triangle and the five-cycle. -/
theorem triangle_and_five_cycle :
    (matchingNumber (cycle 3) = 1 ∧ coverNumber (cycle 3) = 2) ∧
      matchingNumber (cycle 5) = 2 ∧ coverNumber (cycle 5) = 3 :=
  ⟨odd_cycle 1 (Nat.le_refl 1), odd_cycle 2 (by decide)⟩

/-- A graph with at most two vertices is bipartite, so the triangle is a smallest obstruction. -/
theorem bipartite_of_size_le_two {V : Type u} [Fintype V] (G : Graph V) (h : size V ≤ 2) :
    ∃ side, IsBipartition G side := by
  classical
  by_cases hv : ∃ a : V, True
  · obtain ⟨a, -⟩ := hv
    refine ⟨fun x => decide (x = a), fun x y hxy e => ?_⟩
    have hne : x ≠ y := fun e => G.irrefl x (e.symm ▸ hxy : G.adj x x)
    by_cases hx : x = a
    · exact hne (hx.trans (of_decide_eq_true (e.symm.trans (decide_eq_true hx))).symm)
    · have hy : y ≠ a := fun hy => hx (of_decide_eq_true (e.trans (decide_eq_true hy)))
      have := length_le_card (s := fun _ : V => True) (l := [a, x, y])
        (by simp [hne, Ne.symm hx, Ne.symm hy]) fun _ _ => trivial
      rw [card_univ] at this
      exact absurd (show 3 ≤ 2 from Nat.le_trans this h) (by decide)
  · exact ⟨fun _ => true, fun x => absurd ⟨x, trivial⟩ hv⟩

/-- The triangle `0, 1, 2` with one more vertex `3` attached to `0`. -/
def paw : Graph (Fin 4) where
  adj i j := (i.1, j.1) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0), (0, 3), (3, 0)]
  symm {i j} := by revert i j; decide
  irrefl := by decide

/-- Bipartiteness is sufficient for König's equality and not necessary: the paw contains a triangle
and still has `ν = τ = 2`. -/
theorem konig_converse_fails :
    (matchingNumber paw = 2 ∧ coverNumber paw = 2) ∧ ¬ ∃ side, IsBipartition paw side := by
  refine ⟨matching_certificate (M := [(0, 3), (1, 2)]) (C := fun i => i.1 < 2)
    ⟨by unfold paw; decide, by decide⟩ ?_ rfl ?_, ?_⟩
  · have : ∀ x y : Fin 4, (x.1, y.1) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0), (0, 3), (3, 0)] →
        x.1 < 2 ∨ y.1 < 2 := by decide
    exact this
  · exact card_eq_length (l := [0, 1]) (by decide) (by decide)
  · rintro ⟨side, h⟩
    have h1 := h 0 1 (by simp [paw])
    have h2 := h 1 2 (by simp [paw])
    have h3 := h 0 2 (by simp [paw])
    revert h1 h2 h3
    cases side 0 <;> cases side 1 <;> cases side 2 <;> decide

/-! ## Chain covers as matchings -/

section Split
variable {P : Type u} [Poset P] [Fintype P]

/-- Merging along the pairs of a pairing of the strict order: every pair removes one class. -/
theorem merge_classes : ∀ Q : List (P × P), IsPairing (· ⊏ ·) Q →
    ∃ (f : P → P) (D : P → Prop), card D + Q.length = size P ∧ (∀ x, D (f x)) ∧
      (∀ x y, f x = f y → x ⊑ y ∨ y ⊑ x) ∧
      (∀ x, x ∉ Q.map Prod.fst → ∀ z, f z = f x → z ⊑ x) ∧
      ∀ x, x ∉ Q.map Prod.snd → ∀ z, f z = f x → x ⊑ z := by
  classical
  intro Q
  induction Q with
  | nil =>
    intro _
    refine ⟨id, fun _ => True, by rw [card_univ]; rfl, fun _ => trivial, ?_, ?_, ?_⟩
    · rintro x _ rfl; exact .inl (le_refl _)
    · rintro x _ _ rfl; exact le_refl _
    · rintro x _ _ rfl; exact le_refl _
  | cons q Q ih =>
    rintro ⟨hQ, h1, h2⟩
    obtain ⟨a, b⟩ := q
    rw [List.map_cons, List.nodup_cons] at h1 h2
    have hab : a ⊏ b := hQ (a, b) (.head _)
    obtain ⟨f, D, hc, hD, hch, hmax, hmin⟩ := ih ⟨fun q hq => hQ q (.tail _ hq), h1.2, h2.2⟩
    have ha := hmax a h1.1
    have hb := hmin b h2.1
    have hne : f a ≠ f b := fun e => not_le_of_lt hab (hb a e)
    refine ⟨fun z => if f z = f b then f a else f z, fun x => D x ∧ x ≠ f b, ?_, ?_, ?_, ?_, ?_⟩
    · have := card_erase (hD b)
      simp only [List.length_cons]
      omega
    · intro x
      by_cases h : f x = f b
      · simp only [h, ↓reduceIte]; exact ⟨hD a, hne⟩
      · simp only [h, ↓reduceIte]; exact ⟨hD x, h⟩
    · intro x y e
      by_cases hx : f x = f b <;> by_cases hy : f y = f b <;> simp only [hx, hy, ↓reduceIte] at e
      · exact hch x y (hx.trans hy.symm)
      · exact .inr (le_trans (ha y e.symm) (le_trans hab.1 (hb x hx)))
      · exact .inl (le_trans (ha x e) (le_trans hab.1 (hb y hy)))
      · exact hch x y e
    · intro x hx z e
      rw [List.map_cons, List.mem_cons, not_or] at hx
      have hxm := hmax x hx.2
      by_cases hx' : f x = f b <;> by_cases hz : f z = f b <;> simp only [hx', hz, ↓reduceIte] at e
      · exact hxm z (hz.trans hx'.symm)
      · exact le_trans (ha z e) (le_trans hab.1 (hb x hx'))
      · exact absurd (le_antisymm (ha x e.symm) (hxm a e)) hx.1
      · exact hxm z e
    · intro x hx z e
      rw [List.map_cons, List.mem_cons, not_or] at hx
      have hxm := hmin x hx.2
      by_cases hx' : f x = f b <;> by_cases hz : f z = f b <;> simp only [hx', hz, ↓reduceIte] at e
      · exact hxm z (hz.trans hx'.symm)
      · exact absurd (le_antisymm (hxm b hx'.symm) (hb x hx')) hx.1
      · exact le_trans (ha x e.symm) (le_trans hab.1 (hb z hz))
      · exact hxm z e

/-- A cover by `k` chains gives a pairing of the strict order with at least `|P| - k` pairs. -/
theorem pairing_of_cover {k : Nat} (h : CoveredBy (α := P) IsChain k) :
    ∃ Q : List (P × P), IsPairing (· ⊏ ·) Q ∧ size P ≤ k + Q.length := by
  classical
  obtain ⟨f, hk, hf⟩ := covered_iff_colouring.1 h
  have hf : ∀ x y, f x = f y → x ⊑ y ∨ y ⊑ x := fun x y => hf x y trivial trivial
  -- `N x`: something in the class of `x` is strictly below `x`
  let N : P → Prop := fun x => ∃ z, f z = f x ∧ z ⊏ x
  have hpred : ∀ x, ∃ p, N x → (f p = f x ∧ p ⊏ x) ∧ ∀ z, f z = f x → z ⊏ x → z ⊑ p := by
    intro x
    by_cases hx : N x
    · obtain ⟨z₀, hz₀⟩ := hx
      obtain ⟨p, hp, hm⟩ := exists_maximal (s := fun z => f z = f x ∧ z ⊏ x) hz₀
      refine ⟨p, fun _ => ⟨hp, fun z hz hzx => ?_⟩⟩
      rcases hf z p (hz.trans hp.1.symm) with h | h
      · exact h
      · exact le_of_eq (hm z ⟨hz, hzx⟩ h)
    · exact ⟨x, fun h => absurd h hx⟩
  let p : P → P := fun x => (hpred x).choose
  have hp : ∀ x, N x → (f (p x) = f x ∧ p x ⊏ x) ∧ ∀ z, f z = f x → z ⊏ x → z ⊑ p x :=
    fun x => (hpred x).choose_spec
  obtain ⟨l, hl, hlc, hlN⟩ := exists_list N
  refine ⟨l.map fun x => (p x, x), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    exact (hp x ((hlN x).1 hx)).1.2
  · rw [List.map_map]
    refine nodup_map_of_inj hl fun x y hx hy (e : p x = p y) => ?_
    have hx := hp x ((hlN x).1 hx)
    have hy := hp y ((hlN y).1 hy)
    have hxy : f x = f y := hx.1.1.symm.trans ((congrArg f e).trans hy.1.1)
    apply Classical.byContradiction
    intro hne
    rcases hf x y hxy with h | h
    · exact not_le_of_lt hx.1.2 (e ▸ hy.2 x hxy ⟨h, hne⟩)
    · exact not_le_of_lt hy.1.2 (e ▸ hx.2 y hxy.symm ⟨h, fun e => hne e.symm⟩)
  · rw [List.map_map]
    exact nodup_map_of_inj hl fun x y _ _ e => e
  · have h1 : card (fun x => ¬ N x) ≤ k := by
      refine card_le_of_colour f (fun x _ => hk x trivial) fun x y hx hy e => ?_
      apply Classical.byContradiction
      intro hne
      rcases hf x y e with h | h
      · exact hy ⟨x, e, h, hne⟩
      · exact hx ⟨y, e.symm, h, fun e => hne e.symm⟩
    have h2 := card_compl N
    rw [List.length_map, hlc]
    omega

variable (P) in
/-- **The split-graph reduction.** Put two copies of a finite poset `P` side by side and join `x` on
the left to `y` on the right when `x ⊏ y`. The least number of chains that cover `P` plus the
matching number of this graph is `|P|`. -/
theorem chainCover_add_matching :
    chainCoverNumber P + matchingNumber (bip fun x y : P => x ⊏ y) = size P := by
  have hcov : IsLeast (CoveredBy (α := P) IsChain) (chainCoverNumber P) :=
    isLeast_least covered_by_width
  have hν := matchingNumber_spec (G := bip fun x y : P => x ⊏ y)
  obtain ⟨Q, hQ, hl⟩ := pairing_of_cover hcov.1
  have h1 := hν.2 _ ((matching_iff_pairing _ _).2 ⟨Q, hQ, rfl⟩)
  obtain ⟨Q', hQ', hl'⟩ := (matching_iff_pairing _ _).1 hν.1
  obtain ⟨f, D, hc, hD, hch, _, _⟩ := merge_classes Q' hQ'
  obtain ⟨g, hg, hg'⟩ := exists_numbering D
  have h2 := hcov.2 (card D) (covered_iff_colouring.2
    ⟨fun x => g (f x), fun x _ => hg _ (hD x), fun x y _ _ e => hch x y (hg' _ _ (hD x) (hD y) e)⟩)
  omega

variable (P) in
/-- With Dilworth's theorem: the width plus the matching number of the split graph is `|P|`. -/
theorem width_add_matching : width P + matchingNumber (bip fun x y : P => x ⊏ y) = size P :=
  dilworth P ▸ chainCover_add_matching P

end Split

end OrderLatticeCombinatorics
