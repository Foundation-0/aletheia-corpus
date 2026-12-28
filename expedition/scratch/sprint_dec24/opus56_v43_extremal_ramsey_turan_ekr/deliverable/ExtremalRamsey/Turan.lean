import ExtremalRamsey.Graph

/-!
# Mantel's and Turán's theorems

The upper bound is an induction on the clique size. It keeps one free parameter `q`: a set of `m`
vertices without `K_{r+1}` spans at most `m² + r q (q + 1) - (2 q + 1) m` ordered adjacent pairs, for
every `q`. The Turán graph turns this into an equality at `q = n / r`.
-/

namespace ExtremalRamsey

universe u

namespace Graph

/-! ## The upper bound -/

section Upper
variable {V : Type u} [Fintype V]

/-- The number of ordered adjacent pairs inside `S`. -/
noncomputable def arcsIn (G : Graph V) (S : V → Prop) : Nat :=
  sum fun x => card fun y => (S x ∧ S y) ∧ G.adj x y = true

/-- Removing the non-neighbours of a vertex of largest degree. -/
theorem arcsIn_le (G : Graph V) {S : V → Prop} {v : V}
    (hmax : ∀ x, S x → card (fun y => S y ∧ G.adj x y = true) ≤ card fun y => S y ∧ G.adj v y = true) :
    G.arcsIn S ≤ G.arcsIn (fun y => S y ∧ G.adj v y = true) +
      2 * (card (fun y => S y ∧ ¬ G.adj v y = true) * card fun y => S y ∧ G.adj v y = true) := by
  classical
  let C : V → Prop := fun y => S y ∧ ¬ G.adj v y = true
  have h1 : G.arcsIn S ≤ G.arcsIn (fun y => S y ∧ G.adj v y = true) +
      ((sum fun x => card fun y => C x ∧ S y ∧ G.adj x y = true) +
        sum fun x => card fun y => C y ∧ S x ∧ G.adj x y = true) := by
    unfold arcsIn
    rw [← sum_add, ← sum_add]
    refine sum_mono fun x => Nat.le_trans (card_mono fun y h => ?_)
      (Nat.le_trans (card_or_le _ _) (Nat.add_le_add_left (card_or_le _ _) _))
    obtain ⟨⟨hx, hy⟩, h⟩ := h
    by_cases h1 : G.adj v x = true
    · by_cases h2 : G.adj v y = true
      · exact .inl ⟨⟨⟨hx, h1⟩, hy, h2⟩, h⟩
      · exact .inr (.inr ⟨⟨hy, h2⟩, hx, h⟩)
    · exact .inr (.inl ⟨⟨hx, h1⟩, hy, h⟩)
  have h2 : (sum fun x => card fun y => C y ∧ S x ∧ G.adj x y = true) =
      sum fun x => card fun y => C x ∧ S y ∧ G.adj x y = true := by
    rw [double_count fun x y => C y ∧ S x ∧ G.adj x y = true]
    exact sum_congr fun y => card_congr fun x => by rw [G.symm x y]
  have h3 : (sum fun x => card fun y => C x ∧ S y ∧ G.adj x y = true) ≤
      card (fun y => S y ∧ G.adj v y = true) * card C := by
    rw [← sum_ite_const]
    refine sum_mono fun x => ?_
    by_cases hx : C x
    · simp only [hx, true_and, ↓reduceIte]
      exact hmax x hx.1
    · simp only [hx, false_and, ↓reduceIte]
      exact Nat.le_of_eq (card_empty fun _ h => h)
  rw [h2] at h1
  rw [Nat.mul_comm] at h3
  refine Nat.le_trans h1 (Nat.add_le_add_left ?_ _)
  show _ ≤ 2 * (card C * _)
  omega

theorem quad_bound (q c : Nat) : (2 * q + 1) * c ≤ c * c + q * (q + 1) := by
  rcases Nat.lt_or_ge q c with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  · have : (q + 1 + d) * (q + 1 + d) + q * (q + 1) = (2 * q + 1) * (q + 1 + d) + d * d + d := by grind
    simp only [Nat.succ_eq_add_one] at *
    omega
  · have : c * c + (c + d) * (c + d + 1) = (2 * (c + d) + 1) * c + d * d + d := by grind
    omega

/-- **Turán's bound with a free parameter.** -/
theorem turan_weight (G : Graph V) (q : Nat) : ∀ (r : Nat) (S : V → Prop), ¬ G.CliqueIn S (r + 1) →
    G.arcsIn S + (2 * q + 1) * card S ≤ card S * card S + r * (q * (q + 1)) := by
  intro r
  induction r with
  | zero =>
    intro S h
    have h0 : ∀ x, ¬ S x := fun x hx => h ⟨[x], rfl, by simpa using hx, by simp⟩
    have h1 : G.arcsIn S = 0 := by
      unfold arcsIn
      rw [sum_congr (g := fun _ => 0) fun x => card_empty fun y hy => h0 x hy.1.1, sum_const]
      rfl
    rw [h1, card_empty h0]
    simp
  | succ r ih =>
    intro S h
    by_cases hS : ∃ x, S x
    · obtain ⟨v, hv, hmax⟩ := exists_max (fun x => card fun y => S y ∧ G.adj x y = true) hS
      have h1 := ih (fun y => S y ∧ G.adj v y = true) fun hc => h (hc.cons hv)
      have h2 := G.arcsIn_le hmax
      have h3 := card_split S fun y => G.adj v y = true
      have h4 := quad_bound q (card fun y => S y ∧ ¬ G.adj v y = true)
      generalize (card fun y => S y ∧ ¬ G.adj v y = true) = c at *
      generalize (card fun y => S y ∧ G.adj v y = true) = d at *
      generalize q * (q + 1) = Q at *
      rw [h3]
      have h5 : (d + c) * (d + c) = d * d + 2 * (c * d) + c * c := by grind
      have h6 : (2 * q + 1) * (d + c) = (2 * q + 1) * d + (2 * q + 1) * c := Nat.mul_add _ _ _
      have h7 : (r + 1) * Q = r * Q + Q := Nat.succ_mul _ _
      omega
    · have h0 : ∀ x, ¬ S x := fun x hx => hS ⟨x, hx⟩
      have h1 : G.arcsIn S = 0 := by
        unfold arcsIn
        rw [sum_congr (g := fun _ => 0) fun x => card_empty fun y hy => h0 x hy.1.1, sum_const]
        rfl
      rw [h1, card_empty h0]
      simp

theorem arcsIn_univ (G : Graph V) : G.arcsIn (fun _ => True) = sum G.deg :=
  sum_congr fun x => card_congr fun y => by simp

end Upper

/-! ## The Turán graph -/

/-- The Turán graph `T(n, r)`: vertices are adjacent when they differ modulo `r`. The `r` classes
have sizes `⌊n / r⌋` and `⌈n / r⌉`. -/
def turan (n r : Nat) : Graph (Fin n) where
  adj x y := x.1 % r != y.1 % r
  symm x y := by simp only [bne, BEq.comm]
  irrefl x := by simp

theorem turan_adj {n r : Nat} {x y : Fin n} : (turan n r).adj x y = true ↔ x.1 % r ≠ y.1 % r := by
  simp [turan]

/-- Each class of `T(n, r)` has `⌊n / r⌋` or `⌊n / r⌋ + 1` vertices. -/
theorem turan_class {n r c : Nat} (hc : c < r) :
    n / r ≤ card (fun x : Fin n => x.1 % r = c) ∧ card (fun x : Fin n => x.1 % r = c) ≤ n / r + 1 := by
  have hr : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) hc
  constructor
  · have h : card (fun _ : Fin (n / r) => True) ≤ card fun x : Fin n => x.1 % r = c := by
      refine card_le_of_inj (fun t => ⟨r * t.1 + c, ?_⟩) (fun t _ => ?_) fun s t _ _ e => ?_
      · have h1 : r * (t.1 + 1) ≤ r * (n / r) := Nat.mul_le_mul_left _ t.2
        have h2 := Nat.mul_div_le n r
        rw [Nat.mul_add] at h1
        omega
      · simp [Nat.mod_eq_of_lt hc]
      · have h1 : r * s.1 + c = r * t.1 + c := Fin.mk.inj e
        exact Fin.ext (Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel h1))
    rwa [card_univ, size_fin] at h
  · refine card_le_of_colour (fun x => x.1 / r) (fun x _ => ?_) fun x y hx hy e => ?_
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt x.2))
    · refine Fin.ext ?_
      rw [← Nat.div_add_mod x.1 r, ← Nat.div_add_mod y.1 r, e, hx, hy]

/-- **The number of edges of `T(n, r)`** in closed form, with `q = ⌊n / r⌋`:
`2 e + (2 q + 1) n = n² + r q (q + 1)`. -/
theorem edges_turan {n r : Nat} (hr : 0 < r) :
    2 * (turan n r).edges + (2 * (n / r) + 1) * n = n * n + r * (n / r * (n / r + 1)) := by
  let a : Fin r → Nat := fun c => card fun x : Fin n => x.1 % r = c.1
  let g : Fin n → Fin r := fun x => ⟨x.1 % r, Nat.mod_lt _ hr⟩
  have hg : ∀ c, card (fun x => g x = c) = a c := fun c => card_congr fun x => Fin.ext_iff
  have h1 : sum (turan n r).deg + (sum fun x => a (g x)) = n * n := by
    rw [← sum_add, sum_congr (g := fun _ => n) fun x => ?_, sum_const, size_fin]
    have h := card_compl fun y : Fin n => (turan n r).adj x y = true
    rw [size_fin] at h
    refine Eq.trans (congrArg (HAdd.hAdd _) (card_congr fun y => ?_)) h
    rw [turan_adj, Classical.not_not]
    exact eq_comm
  have h2 : (sum fun x => a (g x)) = sum fun c => a c * a c := by
    rw [sum_fibres g a]
    exact sum_congr fun c => by rw [hg]
  have h3 : sum a = n := by
    have := card_fibres (fun _ : Fin n => True) g
    rw [card_univ, size_fin] at this
    rw [this]
    exact sum_congr fun c => (hg c).symm.trans (card_congr fun x => by simp)
  have h4 : (sum fun c => a c * a c) + r * (n / r * (n / r + 1)) = (2 * (n / r) + 1) * n := by
    have e : ∀ c, a c * a c + n / r * (n / r + 1) = (2 * (n / r) + 1) * a c := by
      intro c
      have := turan_class (n := n) c.2
      have h : a c = n / r ∨ a c = n / r + 1 := by simp only [a]; omega
      rcases h with h | h <;> rw [h] <;> grind
    have := sum_congr e
    rw [sum_add, sum_const, size_fin, sum_mul, h3] at this
    exact this
  rw [handshake, h2] at h1
  omega

/-- `T(n, r)` contains no `K_{r+1}`. -/
theorem turan_free {n r : Nat} (hr : 0 < r) : ¬ (turan n r).HasClique (r + 1) := by
  intro h
  obtain ⟨s, h1, h2⟩ := hasClique_iff_set.1 h
  have := card_le_of_colour (s := s) (k := r) (fun x => x.1 % r) (fun x _ => Nat.mod_lt _ hr)
    fun x y hx hy e => Classical.byContradiction fun hne => turan_adj.1 (h2 x y hx hy hne) e
  omega

/-- `T(n, r)` contains `K_r` when `r ≤ n`, so the excluded clique size cannot be lowered. -/
theorem turan_hasClique {n r : Nat} (hn : r ≤ n) : (turan n r).HasClique r := by
  refine hasClique_iff_set.2 ⟨fun x => x.1 < r, card_below hn, fun x y hx hy hne => turan_adj.2 fun e => ?_⟩
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e
  exact hne (Fin.ext e)

/-! ## Turán's theorem -/

/-- **Turán's theorem.** A graph on `n` vertices without `K_{r+1}` has at most as many edges as
`T(n, r)`. -/
theorem turan_bound {n r : Nat} (hr : 0 < r) (G : Graph (Fin n)) (h : ¬ G.HasClique (r + 1)) :
    G.edges ≤ (turan n r).edges := by
  have h1 := G.turan_weight (n / r) r (fun _ => True) fun hc => h (cliqueIn_univ.1 hc)
  rw [arcsIn_univ, handshake, card_univ, size_fin] at h1
  have h2 := edges_turan (n := n) hr
  omega

/-- `2 r e(T(n, r)) ≤ (r - 1) n²`, with the exact defect `s (r - s)` for `s = n mod r`. -/
theorem edges_turan_mod {n r : Nat} (hr : 0 < r) :
    2 * r * (turan n r).edges + n % r * (r - n % r) = (r - 1) * (n * n) := by
  have h1 := edges_turan (n := n) hr
  have h2 := Nat.div_add_mod n r
  have h3 := Nat.mod_lt n hr
  generalize (turan n r).edges = e at *
  generalize n / r = q at *
  generalize n % r = s at *
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h3
  subst h2
  rw [show s + t + 1 - s = t + 1 by omega, show s + t + 1 - 1 = s + t by omega]
  generalize hN : (s + t + 1) * q + s = N at *
  have h4 : (s + t + 1) * (2 * e + (2 * q + 1) * N) = (s + t + 1) * (N * N + (s + t + 1) * (q * (q + 1))) :=
    congrArg _ h1
  have h5 : N * N + (s + t + 1) * ((s + t + 1) * (q * (q + 1))) + s * (t + 1) =
      (s + t + 1) * ((2 * q + 1) * N) := by subst hN; grind
  have h6 : (s + t + 1) * (N * N) = (s + t) * (N * N) + N * N := Nat.succ_mul _ _
  have h7 : 2 * (s + t + 1) * e = (s + t + 1) * (2 * e) := by grind
  rw [Nat.mul_add, Nat.mul_add] at h4
  omega

/-- **Turán's theorem, integer form**: `2 r e(G) ≤ (r - 1) n²`. -/
theorem turan_bound_int {n r : Nat} (hr : 0 < r) (G : Graph (Fin n)) (h : ¬ G.HasClique (r + 1)) :
    2 * r * G.edges ≤ (r - 1) * (n * n) := by
  have h1 := Nat.mul_le_mul_left (2 * r) (turan_bound hr G h)
  have h2 := edges_turan_mod (n := n) hr
  omega

/-- The integer form is an equality for `T(n, r)` exactly when `r` divides `n`. -/
theorem turan_int_eq_iff {n r : Nat} (hr : 0 < r) :
    2 * r * (turan n r).edges = (r - 1) * (n * n) ↔ r ∣ n := by
  have h1 := edges_turan_mod (n := n) hr
  have h2 := Nat.mod_lt n hr
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    have h3 : n % r * (r - n % r) = 0 := by omega
    rcases Nat.mul_eq_zero.1 h3 with h | h <;> omega
  · intro h
    rw [h] at h1
    omega

/-- **The extremal number of `K_{r+1}`** is `e(T(n, r))`, for all `n` and all `r ≥ 1`. -/
theorem turan_extremal {n r : Nat} (hr : 0 < r) :
    IsGreatest (fun e => ∃ G : Graph (Fin n), ¬ G.HasClique (r + 1) ∧ G.edges = e) (turan n r).edges :=
  ⟨⟨_, turan_free hr, rfl⟩, fun _ ⟨G, h, e⟩ => e ▸ turan_bound hr G h⟩

/-- Every graph with more edges than `T(n, r)` contains `K_{r+1}`. -/
theorem clique_of_many_edges {n r : Nat} (hr : 0 < r) (G : Graph (Fin n))
    (h : (turan n r).edges < G.edges) : G.HasClique (r + 1) :=
  Classical.byContradiction fun hc => absurd (turan_bound hr G hc) (Nat.not_le.2 h)

/-! ## Saturation -/

/-- Two distinct vertices that are not adjacent in `T(n, r)` exist only when `r < n`. -/
theorem lt_of_turan_nonadj {n r : Nat} {u v : Fin n} (hne : u ≠ v)
    (h : (turan n r).adj u v = false) : r < n := by
  apply Classical.byContradiction
  intro hn
  have e : u.1 % r = v.1 % r := Classical.byContradiction fun e => by
    rw [turan_adj.2 e] at h; cases h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  exact hne (Fin.ext e)

/-- When `r < n` there is a pair to add: the vertices `0` and `r`. -/
theorem exists_turan_nonadj {n r : Nat} (hr : 0 < r) (hn : r < n) :
    ∃ u v : Fin n, u ≠ v ∧ (turan n r).adj u v = false := by
  refine ⟨⟨0, by omega⟩, ⟨r, hn⟩, fun e => ?_, ?_⟩
  · have := Fin.mk.inj e; omega
  · simp [turan]

/-- **Saturation.** Adding any missing edge to `T(n, r)` creates a `K_{r+1}`. -/
theorem turan_saturated {n r : Nat} (hr : 0 < r) {u v : Fin n} (hne : u ≠ v)
    (h : (turan n r).adj u v = false) : ((turan n r).addEdge u v hne).HasClique (r + 1) := by
  have hn := lt_of_turan_nonadj hne h
  have e : u.1 % r = v.1 % r := Classical.byContradiction fun e => by
    rw [turan_adj.2 e] at h; cases h
  have hu := Nat.mod_lt u.1 hr
  -- one vertex from every other class
  let T : Fin n → Prop := fun x => x.1 < r ∧ x ≠ ⟨u.1 % r, by omega⟩
  have hT : card T + 1 = r := (card_erase (s := fun x : Fin n => x.1 < r) hu).trans (card_below (Nat.le_of_lt hn))
  obtain ⟨l, h1, h2, h3⟩ := exists_list T
  have hmod : ∀ x, x ∈ l → x.1 % r = x.1 ∧ x.1 ≠ u.1 % r := fun x hx =>
    have hx := (h3 x).1 hx
    ⟨Nat.mod_eq_of_lt hx.1, fun e => hx.2 (Fin.ext e)⟩
  have hadd : ∀ x y, (turan n r).adj x y = true → ((turan n r).addEdge u v hne).adj x y = true := by
    intro x y h
    simp [addEdge, h]
  refine ⟨u :: v :: l, by simp only [List.length_cons]; omega, ?_⟩
  refine List.pairwise_cons.2 ⟨fun y hy => ?_, List.pairwise_cons.2 ⟨fun y hy => ?_, ?_⟩⟩
  · cases hy with
    | head => simp [addEdge]
    | tail _ hy =>
      have := hmod y hy
      exact hadd _ _ (turan_adj.2 (by omega))
  · have := hmod y hy
    exact hadd _ _ (turan_adj.2 (by omega))
  · refine pairwise_of_nodup h1 fun x y hx hy hxy => hadd _ _ (turan_adj.2 fun e => hxy (Fin.ext ?_))
    have := hmod x hx
    have := hmod y hy
    omega

/-! ## Mantel's theorem -/

/-- The complete bipartite graph on `Fin n` with parts `{0, …, a-1}` and `{a, …, n-1}`. -/
def bipartite (n a : Nat) : Graph (Fin n) where
  adj x y := decide (x.1 < a) != decide (y.1 < a)
  symm x y := by simp only [bne, BEq.comm]
  irrefl x := by simp

/-- `K_{a, n-a}` has `a (n - a)` edges. -/
theorem edges_bipartite {n a : Nat} (h : a ≤ n) : (bipartite n a).edges = a * (n - a) := by
  have h1 : (bipartite n a).edges = card fun p : Fin n × Fin n => p.1.1 < a ∧ ¬ p.2.1 < a :=
    card_congr fun ⟨x, y⟩ => by
      simp only [bipartite, bne_iff_ne, ne_eq, decide_eq_decide, Fin.lt_def]
      omega
  have h2 := card_compl fun x : Fin n => x.1 < a
  rw [card_below h, size_fin] at h2
  rw [h1]
  refine (card_prod (fun x : Fin n => x.1 < a) fun y : Fin n => ¬ y.1 < a).trans ?_
  rw [card_below h]
  congr 1
  omega

theorem hasClique_three {V : Type u} {G : Graph V} :
    G.HasClique 3 ↔ ∃ x y z, G.adj x y = true ∧ G.adj x z = true ∧ G.adj y z = true := by
  constructor
  · rintro ⟨l, h1, h2⟩
    match l, h1 with
    | [x, y, z], _ =>
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at h2
      exact ⟨x, y, z, h2.1 y (.inl rfl), h2.1 z (.inr rfl), h2.2.1 z rfl⟩
  · rintro ⟨x, y, z, h1, h2, h3⟩
    refine ⟨[x, y, z], rfl, ?_⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rintro _ (rfl | rfl) <;> assumption, by rintro _ rfl; assumption, by simp⟩

theorem bipartite_free (n a : Nat) : ¬ (bipartite n a).HasClique 3 := by
  rw [hasClique_three]
  rintro ⟨x, y, z, h1, h2, h3⟩
  simp only [bipartite, bne_iff_ne, ne_eq, decide_eq_decide] at h1 h2 h3
  omega

/-- **Mantel's theorem**: a triangle-free graph on `n` vertices has at most `n² / 4` edges. -/
theorem mantel {n : Nat} (G : Graph (Fin n)) (h : ¬ G.HasClique 3) : G.edges ≤ n * n / 4 := by
  have := turan_bound_int (r := 2) (by omega) G h
  omega

theorem edges_balanced (n : Nat) : (bipartite n (n / 2)).edges = n * n / 4 := by
  rw [edges_bipartite (Nat.div_le_self n 2)]
  obtain ⟨k, h | h⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst h
    rw [show 2 * k / 2 = k by omega, show 2 * k - k = k by omega,
      show 2 * k * (2 * k) = 4 * (k * k) by grind]
    omega
  · subst h
    rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      show (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 by grind]
    omega

/-- **Mantel's bound is attained** for every `n`, by `K_{⌊n/2⌋, ⌈n/2⌉}`. -/
theorem mantel_extremal (n : Nat) :
    IsGreatest (fun e => ∃ G : Graph (Fin n), ¬ G.HasClique 3 ∧ G.edges = e) (n * n / 4) :=
  ⟨⟨_, bipartite_free n (n / 2), edges_balanced n⟩, fun _ ⟨G, h, e⟩ => e ▸ mantel G h⟩

end Graph

end ExtremalRamsey
