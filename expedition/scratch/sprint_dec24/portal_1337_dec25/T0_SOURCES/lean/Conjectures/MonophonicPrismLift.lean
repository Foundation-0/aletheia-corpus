import Conjectures.MonophonicPrismTheorems

/-! Every three subdivision-graph vertices of an arbitrary prism either share
a port neighbor or lie on a common induced path. The prism of length three is
an induced subgraph of every longer one after lengthening three edges on each
ring, so its checked paths lift to every length. -/

namespace MonophonicProduct

section Lift

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftWalk (f : V → W) (Q : ∀ u v, G.Adj u v → H.Walk (f u) (f v)) :
    ∀ {a b : V}, G.Walk a b → H.Walk (f a) (f b)
  | _, _, .nil => .nil
  | _, _, .cons h w => (Q _ _ h).append (liftWalk f Q w)

theorem walk_step_mem {a b : V} (w : G.Walk a b) (i : ℕ) (hi : i < w.length) :
    s(w.getVert i, w.getVert (i + 1)) ∈ w.edges := by
  induction w generalizing i with
  | nil => simp at hi
  | cons h w ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [SimpleGraph.Walk.length_cons] at hi
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.edges_cons, List.mem_cons]
      exact Or.inr (ih i (by omega))

theorem induced_of_walk {a b : W} (w : H.Walk a b) (path : w.IsPath)
    (chordless : ∀ x ∈ w.support, ∀ y ∈ w.support, H.Adj x y → s(x, y) ∈ w.edges) :
    InducedPath H (fun i : Fin (w.length + 1) => w.getVert i.val) := by
  have inj : ∀ i j : Fin (w.length + 1), w.getVert i.val = w.getVert j.val → i = j := by
    intro i j e
    exact Fin.ext (path.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) e)
  refine ⟨inj, fun i j => ⟨fun adj => ?_, fun c => ?_⟩⟩
  · have mem := chordless _ (w.getVert_mem_support i.val) _ (w.getVert_mem_support j.val) adj
    have key : ∀ {u v : W} (q : H.Walk u v), s(w.getVert i.val, w.getVert j.val) ∈ q.edges →
        ∃ t < q.length, s(w.getVert i.val, w.getVert j.val) = s(q.getVert t, q.getVert (t + 1)) := by
      intro u v q
      induction q with
      | nil => simp
      | cons h q ih =>
        intro m
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at m
        rcases m with m | m
        · exact ⟨0, by simp, by simpa using m⟩
        · obtain ⟨t, ht, e⟩ := ih m
          exact ⟨t + 1, by simpa using ht, by simpa using e⟩
    obtain ⟨t, ht, e⟩ := key w mem
    let t0 : Fin (w.length + 1) := ⟨t, by omega⟩
    let t1 : Fin (w.length + 1) := ⟨t + 1, by omega⟩
    rcases Sym2.eq_iff.1 e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have x := congrArg Fin.val (inj i t0 e1)
      have y := congrArg Fin.val (inj j t1 e2)
      exact Or.inl (by dsimp [t0, t1] at x y; omega)
    · have x := congrArg Fin.val (inj i t1 e1)
      have y := congrArg Fin.val (inj j t0 e2)
      exact Or.inr (by dsimp [t0, t1] at x y; omega)
  · change H.Adj (w.getVert i.val) (w.getVert j.val)
    rcases c with c | c
    · rw [← c]
      exact w.adj_getVert_succ (by omega)
    · rw [← c]
      exact (w.adj_getVert_succ (by omega)).symm

theorem walk_of_induced {n : ℕ} (p : Fin (n + 1) → V) (hp : InducedPath G p) :
    ∃ w : G.Walk (p 0) (p (Fin.last n)), w.IsPath ∧ (∀ i, p i ∈ w.support) ∧
      (∀ x ∈ w.support, ∀ y ∈ w.support, G.Adj x y → s(x, y) ∈ w.edges) := by
  have build : ∀ (m : ℕ) (q : Fin (m + 1) → V), (∀ i j : Fin (m + 1), i.val + 1 = j.val → G.Adj (q i) (q j)) →
      ∃ w : G.Walk (q 0) (q (Fin.last m)), w.support = List.ofFn q ∧
        ∀ i j : Fin (m + 1), i.val + 1 = j.val → s(q i, q j) ∈ w.edges := by
    intro m
    induction m with
    | zero =>
      intro q _
      refine ⟨.nil, by simp, fun i j h => ?_⟩
      omega
    | succ m ih =>
      intro q step
      obtain ⟨w, sup, edges⟩ := ih (fun i => q i.succ)
        (fun i j h => step i.succ j.succ (by simp only [Fin.val_succ]; omega))
      have first : G.Adj (q 0) (q (Fin.succ 0)) := step 0 (Fin.succ 0) (by simp)
      refine ⟨.cons first w, ?_, fun i j h => ?_⟩
      · rw [SimpleGraph.Walk.support_cons, sup, List.ofFn_succ (f := q)]
      · change s(q i, q j) ∈ (SimpleGraph.Walk.cons first w).edges
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
        obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero (i := j) (by
          intro e
          rw [e] at h
          simp at h)
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · have : j' = 0 := Fin.ext (by simp at h ⊢; omega)
          subst this
          exact Or.inl rfl
        · exact Or.inr (edges i' j' (by simp only [Fin.val_succ] at h; omega))
  obtain ⟨w, sup, edges⟩ := build n p (fun i j h => (hp.2 i j).2 (Or.inl h))
  refine ⟨w, ?_, fun i => by rw [sup]; exact List.mem_ofFn.2 ⟨i, rfl⟩, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, sup]
    exact List.nodup_ofFn.2 (fun i j h => hp.1 i j h)
  · intro x hx y hy adj
    rw [sup] at hx hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    rcases (hp.2 i j).1 adj with c | c
    · exact edges i j c
    · rw [Sym2.eq_swap]
      exact edges j i c

variable (f : V → W) (Q : ∀ u v, G.Adj u v → H.Walk (f u) (f v)) (I : Sym2 V → W → Prop)

/-- The hypotheses saying that `H` contains a subdivision of `G` as an induced subgraph. -/
structure InducedSubdivision : Prop where
  inj : Function.Injective f
  path : ∀ u v h, (Q u v h).IsPath
  reverse : ∀ u v h x, x ∈ (Q v u h.symm).edges ↔ x ∈ (Q u v h).edges
  support : ∀ u v h x, x ∈ (Q u v h).support ↔ x = f u ∨ x = f v ∨ I s(u, v) x
  fresh : ∀ e x, I e x → ∀ v, x ≠ f v
  unique : ∀ e e' x, I e x → I e' x → e = e'
  induced : ∀ x y, H.Adj x y → ((∃ v, x = f v) ∨ ∃ u v, G.Adj u v ∧ I s(u, v) x) →
    ((∃ v, y = f v) ∨ ∃ u v, G.Adj u v ∧ I s(u, v) y) →
    ∃ u v, ∃ h : G.Adj u v, s(x, y) ∈ (Q u v h).edges

variable {f Q I}

theorem lift_support (S : InducedSubdivision f Q I) {a b : V} (w : G.Walk a b) (x : W) :
    x ∈ (liftWalk f Q w).support ↔ (∃ u ∈ w.support, x = f u) ∨ ∃ e ∈ w.edges, I e x := by
  induction w with
  | nil => simp [liftWalk]
  | @cons a b c h w ih =>
    simp only [liftWalk, SimpleGraph.Walk.mem_support_append_iff, ih, S.support,
      SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, List.mem_cons,
      exists_eq_or_imp]
    constructor
    · rintro ((r | r | r) | r | r)
      · exact Or.inl (Or.inl r)
      · exact Or.inl (Or.inr ⟨b, w.start_mem_support, r⟩)
      · exact Or.inr (Or.inl r)
      · exact Or.inl (Or.inr r)
      · exact Or.inr (Or.inr r)
    · rintro ((r | r) | r | r)
      · exact Or.inl (Or.inl r)
      · exact Or.inr (Or.inl r)
      · exact Or.inl (Or.inr (Or.inr r))
      · exact Or.inr (Or.inr r)

theorem lift_edges (S : InducedSubdivision f Q I) {a b : V} (w : G.Walk a b) {u v : V}
    (h : G.Adj u v) (mem : s(u, v) ∈ w.edges) (x : Sym2 W) (hx : x ∈ (Q u v h).edges) :
    x ∈ (liftWalk f Q w).edges := by
  induction w with
  | nil => simp at mem
  | @cons a b c h' w ih =>
    simp only [liftWalk, SimpleGraph.Walk.edges_append, List.mem_append]
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at mem
    rcases mem with e | m
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hx
      · exact Or.inl ((S.reverse _ _ h' x).1 hx)
    · exact Or.inr (ih m)

theorem lift_isPath (S : InducedSubdivision f Q I) {a b : V} (w : G.Walk a b) (path : w.IsPath) :
    (liftWalk f Q w).IsPath := by
  induction w with
  | nil => simp [liftWalk]
  | @cons a b c h w ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at path
    obtain ⟨pw, fresh⟩ := path
    have rest := ih pw
    rw [SimpleGraph.Walk.isPath_def] at rest
    rw [SimpleGraph.Walk.isPath_def]
    change ((Q a b h).append (liftWalk f Q w)).support.Nodup
    rw [SimpleGraph.Walk.support_append]
    have split := ((liftWalk f Q w).cons_tail_support).symm
    refine List.nodup_append.2 ⟨(S.path _ _ h).support_nodup, rest.tail, ?_⟩
    rintro x hx y hy rfl
    have inLift : x ∈ (liftWalk f Q w).support := List.mem_of_mem_tail hy
    rw [lift_support S] at inLift
    rcases (S.support _ _ h x).1 hx with rfl | rfl | interior
    · rcases inLift with ⟨u, hu, e⟩ | ⟨e, _, he⟩
      · exact fresh (S.inj e ▸ hu)
      · exact S.fresh _ _ he a rfl
    · rw [split, List.nodup_cons] at rest
      exact rest.1 hy
    · rcases inLift with ⟨u, _, e⟩ | ⟨e, mem, he⟩
      · exact S.fresh _ _ interior u e
      · rw [S.unique _ _ _ he interior] at mem
        exact fresh (w.fst_mem_support_of_mem_edges mem)

theorem lift_chordless (S : InducedSubdivision f Q I) {a b : V} (w : G.Walk a b)
    (small : ∀ x ∈ w.support, ∀ y ∈ w.support, G.Adj x y → s(x, y) ∈ w.edges) :
    ∀ x ∈ (liftWalk f Q w).support, ∀ y ∈ (liftWalk f Q w).support, H.Adj x y →
      s(x, y) ∈ (liftWalk f Q w).edges := by
  intro x hx y hy adj
  rw [lift_support S] at hx hy
  have inU : ∀ z, ((∃ u ∈ w.support, z = f u) ∨ ∃ e ∈ w.edges, I e z) →
      (∃ v, z = f v) ∨ ∃ u v, G.Adj u v ∧ I s(u, v) z := by
    rintro z (⟨u, _, e⟩ | ⟨e, mem, he⟩)
    · exact Or.inl ⟨u, e⟩
    · induction e using Sym2.ind with
      | _ u v => exact Or.inr ⟨u, v, w.adj_of_mem_edges mem, he⟩
  obtain ⟨u, v, h, mem⟩ := S.induced x y adj (inU x hx) (inU y hy)
  have ends : ∀ z, z = x ∨ z = y → z ∈ (Q u v h).support := by
    rintro z (rfl | rfl)
    · exact (Q u v h).fst_mem_support_of_mem_edges mem
    · exact (Q u v h).snd_mem_support_of_mem_edges mem
  have finish : s(u, v) ∈ w.edges → s(x, y) ∈ (liftWalk f Q w).edges :=
    fun m => lift_edges S w h m _ mem
  have interiorCase : ∀ z, z = x ∨ z = y →
      ((∃ u ∈ w.support, z = f u) ∨ ∃ e ∈ w.edges, I e z) →
      (∃ t ∈ w.support, z = f t) ∨ s(u, v) ∈ w.edges := by
    rintro z hz (m | ⟨e, m, he⟩)
    · exact Or.inl m
    · rcases (S.support _ _ h z).1 (ends z hz) with r | r | r
      · exact absurd r (S.fresh _ _ he u)
      · exact absurd r (S.fresh _ _ he v)
      · exact Or.inr (S.unique _ _ _ he r ▸ m)
  rcases interiorCase x (Or.inl rfl) hx with ⟨s', hs, rfl⟩ | m
  swap
  · exact finish m
  rcases interiorCase y (Or.inr rfl) hy with ⟨t, ht, rfl⟩ | m
  swap
  · exact finish m
  have image : ∀ z, f z ∈ (Q u v h).support → z = u ∨ z = v := by
    intro z hz
    rcases (S.support _ _ h _).1 hz with r | r | r
    · exact Or.inl (S.inj r)
    · exact Or.inr (S.inj r)
    · exact absurd rfl (S.fresh _ _ r z)
  have ne : s' ≠ t := fun e => adj.ne (by rw [e])
  have same : s(u, v) = s(s', t) := by
    rcases image s' (ends _ (Or.inl rfl)) with p | p <;>
      rcases image t (ends _ (Or.inr rfl)) with q | q
    · exact absurd (p.trans q.symm) ne
    · rw [p, q]
    · rw [p, q, Sym2.eq_swap]
    · exact absurd (p.trans q.symm) ne
  have adjSmall : G.Adj s' t := by
    rcases Sym2.eq_iff.1 same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  exact finish (same ▸ small _ hs _ ht adjSmall)

theorem lift_induced (S : InducedSubdivision f Q I) {n : ℕ} (p : Fin (n + 1) → V)
    (hp : InducedPath G p) :
    ∃ (m : ℕ) (q : Fin m → W), InducedPath H q ∧ ∀ i, ∃ j, q j = f (p i) := by
  obtain ⟨w, path, mem, small⟩ := walk_of_induced p hp
  refine ⟨_, _, induced_of_walk _ (lift_isPath S w path) (lift_chordless S w small), fun i => ?_⟩
  have m : f (p i) ∈ (liftWalk f Q w).support :=
    (lift_support S w _).2 (Or.inl ⟨p i, mem i, rfl⟩)
  obtain ⟨j, hj, le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 m
  exact ⟨⟨j, by omega⟩, hj⟩

end Lift

/-- Three marked columns of the long prism, given by a base column and offsets. -/
structure Marking (s : ℕ) where
  a : ℕ
  o : ℕ → ℕ
  zero : o 0 = 0
  step : ∀ k < 3, o k < o (k + 1)
  last : o 3 = s

namespace Marking

variable {s : ℕ} (M : Marking s)

theorem pos (M : Marking s) : 0 < s := by
  have h0 := M.step 0 (by omega)
  have h1 := M.step 1 (by omega)
  have h2 := M.step 2 (by omega)
  have h3 := M.last
  simp only [Nat.reduceAdd] at h0 h1 h2
  omega

theorem lt_of_lt {j k : ℕ} (h : j < k) (hk : k ≤ 3) : M.o j < M.o k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have s1 := M.step k (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · exact (ih h' (by omega)).trans s1
    · rwa [h']

theorem le_of_le {j k : ℕ} (h : j ≤ k) (hk : k ≤ 3) : M.o j ≤ M.o k := by
  rcases h.lt_or_eq with h | h
  · exact (M.lt_of_lt h hk).le
  · rw [h]

theorem index_lt {j k : ℕ} (hj : j ≤ 3) (h : M.o j < M.o k) (_hk : k ≤ 3) : j < k := by
  by_contra c
  have := M.le_of_le (Nat.le_of_not_lt c) hj
  omega

theorem o_inj {j k : ℕ} (hj : j ≤ 3) (hk : k ≤ 3) (e : M.o j = M.o k) : j = k := by
  rcases Nat.lt_trichotomy j k with h | h | h
  · exact absurd e (Nat.ne_of_lt (M.lt_of_lt h hk))
  · exact h
  · exact absurd e.symm (Nat.ne_of_lt (M.lt_of_lt h hj))

theorem o_lt (k : Fin 3) : M.o k.val < s := by
  have := M.lt_of_lt k.isLt (le_refl 3)
  rwa [M.last] at this

theorem next_le (k : Fin 3) : M.o (k.val + 1) ≤ s := by
  have := M.le_of_le (j := k.val + 1) (k := 3) k.isLt (le_refl 3)
  rwa [M.last] at this

def col (m : ℕ) : Fin s := ⟨(M.a + m) % s, Nat.mod_lt _ M.pos⟩

theorem col_inj {m n : ℕ} (hm : m < s) (hn : n < s) (e : M.col m = M.col n) : m = n := by
  have h : M.a + m ≡ M.a + n [MOD s] := congrArg Fin.val e
  exact (Nat.ModEq.add_left_cancel' M.a h).eq_of_lt_of_lt hm hn

theorem col_period : M.col s = M.col 0 := by
  apply Fin.ext
  change (M.a + s) % s = (M.a + 0) % s
  rw [Nat.add_mod_right, Nat.add_zero]

theorem col_wrap {m n : ℕ} (hm : m ≤ s) (hn : n < s) (e : M.col m = M.col n) :
    m = n ∨ (m = s ∧ n = 0) := by
  rcases hm.lt_or_eq with h | h
  · exact Or.inl (M.col_inj h hn e)
  · rw [h, M.col_period] at e
    exact Or.inr ⟨h, (M.col_inj M.pos hn e).symm⟩

theorem rotate_col (m : ℕ) : finRotate s (M.col m) = M.col (m + 1) := by
  have : NeZero s := ⟨by have := M.pos; omega⟩
  rw [finRotate_apply]
  apply Fin.ext
  change (M.col m + 1).val = (M.a + (m + 1)) % s
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  change ((M.a + m) % s + 1) % s = _
  rw [Nat.mod_add_mod, Nat.add_assoc]

/-- The vertices met going forward around ring `r`, four to a column. -/
def ringSeq (r : Fin 2) (N : ℕ) : PrismVertex s :=
  if N % 4 = 0 then .inl ((r, M.col (N / 4)), 0)
  else if N % 4 = 1 then .inr (.inr (.inl (r, M.col (N / 4))))
  else if N % 4 = 2 then .inl ((r, M.col (N / 4 + 1)), 1)
  else .inr (.inl ((r, M.col (N / 4 + 1)), 0))

theorem seq0 (r : Fin 2) (m : ℕ) : M.ringSeq r (4 * m) = .inl ((r, M.col m), 0) := by
  unfold ringSeq
  rw [ite_eq_left (by omega), show 4 * m / 4 = m by omega]

theorem seq1 (r : Fin 2) (m : ℕ) : M.ringSeq r (4 * m + 1) = .inr (.inr (.inl (r, M.col m))) := by
  unfold ringSeq
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (4 * m + 1) / 4 = m by omega]

theorem seq2 (r : Fin 2) (m : ℕ) : M.ringSeq r (4 * m + 2) = .inl ((r, M.col (m + 1)), 1) := by
  unfold ringSeq
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show (4 * m + 2) / 4 = m by omega]

theorem seq3 (r : Fin 2) (m : ℕ) :
    M.ringSeq r (4 * m + 3) = .inr (.inl ((r, M.col (m + 1)), 0)) := by
  unfold ringSeq
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show (4 * m + 3) / 4 = m by omega]

theorem residue (N : ℕ) : ∃ m, N = 4 * m ∨ N = 4 * m + 1 ∨ N = 4 * m + 2 ∨ N = 4 * m + 3 :=
  ⟨N / 4, by omega⟩

theorem seq_adj (r : Fin 2) (N : ℕ) : (subdivision s).Adj (M.ringSeq r N) (M.ringSeq r (N + 1)) := by
  obtain ⟨m, h | h | h | h⟩ := residue N <;> subst N
  · rw [seq0, seq1]
    exact Or.inl rfl
  · rw [seq1, show 4 * m + 1 + 1 = 4 * m + 2 from rfl, seq2]
    change incident s _ _
    refine Or.inr ?_
    change _ = ((r, finRotate s (M.col m)), (1 : Fin 3))
    rw [rotate_col]
  · rw [seq2, show 4 * m + 2 + 1 = 4 * m + 3 from rfl, seq3]
    exact Or.inr rfl
  · rw [seq3, show 4 * m + 3 + 1 = 4 * (m + 1) by omega, seq0]
    exact Or.inl rfl

def chain (r : Fin 2) (A : ℕ) :
    (n : ℕ) → (subdivision s).Walk (M.ringSeq r A) (M.ringSeq r (A + n))
  | 0 => .nil
  | n + 1 => (chain r A n).concat (M.seq_adj r (A + n))

theorem chain_support (r : Fin 2) (A n : ℕ) (x : PrismVertex s) :
    x ∈ (M.chain r A n).support ↔ ∃ i ≤ n, x = M.ringSeq r (A + i) := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    change x ∈ ((M.chain r A n).concat (M.seq_adj r (A + n))).support ↔ _
    rw [SimpleGraph.Walk.support_concat, List.mem_append, ih, List.mem_singleton]
    constructor
    · rintro (⟨i, hi, e⟩ | e)
      · exact ⟨i, by omega, e⟩
      · exact ⟨n + 1, le_refl _, e⟩
    · rintro ⟨i, hi, e⟩
      rcases hi.lt_or_eq with h | h
      · exact Or.inl ⟨i, by omega, e⟩
      · subst i
        exact Or.inr e

theorem chain_edge (r : Fin 2) (A n i : ℕ) (hi : i < n) :
    s(M.ringSeq r (A + i), M.ringSeq r (A + i + 1)) ∈ (M.chain r A n).edges := by
  induction n with
  | zero => omega
  | succ n ih =>
    change _ ∈ ((M.chain r A n).concat (M.seq_adj r (A + n))).edges
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | h
    · exact Or.inl (ih h)
    · subst i
      exact Or.inr rfl

theorem seq_inj (r r' : Fin 2) {N N' : ℕ} (hN : N < 4 * s) (hN' : N' < 4 * s)
    (e : M.ringSeq r N = M.ringSeq r' N') : r = r' ∧ N = N' := by
  have shift : ∀ m n, m < s → n < s → M.col (m + 1) = M.col (n + 1) → m = n := by
    intro m n hm hn h
    have h' : M.a + 1 + m ≡ M.a + 1 + n [MOD s] := by
      have := congrArg Fin.val h
      change (M.a + (m + 1)) % s = (M.a + (n + 1)) % s at this
      unfold Nat.ModEq
      rwa [show M.a + 1 + m = M.a + (m + 1) by omega, show M.a + 1 + n = M.a + (n + 1) by omega]
    exact (Nat.ModEq.add_left_cancel' _ h').eq_of_lt_of_lt hm hn
  have three : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨m, h | h | h | h⟩ := residue N <;> obtain ⟨n, k | k | k | k⟩ := residue N' <;>
    subst N N' <;> simp only [seq0, seq1, seq2, seq3, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, Prod.mk.injEq, three, three.symm, and_false, and_true] at e
  · have := M.col_inj (by omega) (by omega) e.2
    exact ⟨e.1, by omega⟩
  · have := M.col_inj (by omega) (by omega) e.2
    exact ⟨e.1, by omega⟩
  · have := shift m n (by omega) (by omega) e.2
    exact ⟨e.1, by omega⟩
  · have := shift m n (by omega) (by omega) e.2
    exact ⟨e.1, by omega⟩

def emb : PrismVertex 3 → PrismVertex s
  | .inl ((r, k), d) => .inl ((r, M.col (M.o k.val)), d)
  | .inr (.inl ((r, k), j)) => .inr (.inl ((r, M.col (M.o k.val)), j))
  | .inr (.inr (.inl (r, k))) => .inr (.inr (.inl (r, M.col (M.o (k.val + 1) - 1))))
  | .inr (.inr (.inr k)) => .inr (.inr (.inr (M.col (M.o k.val))))

theorem col_o_inj {j k : Fin 3} (e : M.col (M.o j.val) = M.col (M.o k.val)) : j = k :=
  Fin.ext (M.o_inj (by omega) (by omega) (M.col_inj (M.o_lt j) (M.o_lt k) e))

theorem prev_lt (k : Fin 3) : M.o (k.val + 1) - 1 < s ∧ M.o k.val ≤ M.o (k.val + 1) - 1 := by
  have := M.next_le k
  have := M.step k.val k.isLt
  omega

theorem col_prev_inj {j k : Fin 3}
    (e : M.col (M.o (j.val + 1) - 1) = M.col (M.o (k.val + 1) - 1)) : j = k := by
  have h := M.col_inj (M.prev_lt j).1 (M.prev_lt k).1 e
  have := M.step j.val j.isLt
  have := M.step k.val k.isLt
  have := M.o_inj (j := j.val + 1) (k := k.val + 1) j.isLt k.isLt (by omega)
  exact Fin.ext (by omega)

theorem emb_inj : Function.Injective M.emb := by
  intro x y e
  rcases x with ⟨⟨r, k⟩, d⟩ | ⟨⟨r, k⟩, d⟩ | ⟨r, k⟩ | k <;>
    rcases y with ⟨⟨r', k'⟩, d'⟩ | ⟨⟨r', k'⟩, d'⟩ | ⟨r', k'⟩ | k' <;>
    simp only [emb, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at e
  · obtain ⟨⟨rfl, c⟩, rfl⟩ := e
    rw [M.col_o_inj c]
  · obtain ⟨⟨rfl, c⟩, rfl⟩ := e
    rw [M.col_o_inj c]
  · obtain ⟨rfl, c⟩ := e
    rw [M.col_prev_inj c]
  · rw [M.col_o_inj e]

/-- Ring edges leaving the forward port of a marked column: the lengthened ones. -/
def Long (p : Port 3) (e : PrismEdge 3) : Prop := p.2 = 0 ∧ e = .inr (.inl (p.1.1, p.1.2))

instance (p : Port 3) (e : PrismEdge 3) : Decidable (Long p e) := by
  unfold Long
  infer_instance

def Interior (e : Sym2 (PrismVertex 3)) (x : PrismVertex s) : Prop :=
  ∃ (r : Fin 2) (k : Fin 3) (N : ℕ),
    e = s(.inl ((r, k), 0), .inr (.inr (.inl (r, k)))) ∧
    4 * M.o k.val < N ∧ N < 4 * M.o (k.val + 1) - 3 ∧ x = M.ringSeq r N

theorem adj_short (p : Port 3) (e : PrismEdge 3) (h : incident 3 p e) (short : ¬Long p e) :
    (subdivision s).Adj (M.emb (.inl p)) (M.emb (.inr e)) := by
  obtain ⟨⟨r, k⟩, d⟩ := p
  rcases e with ⟨⟨r', k'⟩, j⟩ | ⟨r', k'⟩ | k'
  · change incident s ((r, M.col (M.o k.val)), d) (.inl ((r', M.col (M.o k'.val)), j))
    simp only [incident, prismEnds, Prod.mk.injEq] at h ⊢
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨⟨rfl, rfl⟩, rfl⟩
  · change incident s ((r, M.col (M.o k.val)), d) (.inr (.inl (r', M.col (M.o (k'.val + 1) - 1))))
    simp only [incident, prismEnds, Prod.mk.injEq] at h ⊢
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · exact absurd ⟨rfl, rfl⟩ short
    · refine Or.inr ⟨⟨rfl, ?_⟩, rfl⟩
      have := M.step k'.val k'.isLt
      rw [rotate_col, show M.o (k'.val + 1) - 1 + 1 = M.o (k'.val + 1) by omega]
      have wrap : ∀ k : Fin 3, M.col (M.o (finRotate 3 k).val) = M.col (M.o (k.val + 1)) := by
        intro k
        fin_cases k
        · rfl
        · rfl
        · change M.col (M.o 0) = M.col (M.o 3)
          rw [M.zero, M.last, col_period]
      exact wrap k'
  · change incident s ((r, M.col (M.o k.val)), d) (.inr (.inr (M.col (M.o k'.val))))
    simp only [incident, prismEnds, Prod.mk.injEq] at h ⊢
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨⟨rfl, rfl⟩, rfl⟩
    · exact Or.inr ⟨⟨rfl, rfl⟩, rfl⟩

theorem long_start (r : Fin 2) (k : Fin 3) :
    M.ringSeq r (4 * M.o k.val) = M.emb (.inl ((r, k), 0)) := M.seq0 _ _

theorem long_end (r : Fin 2) (k : Fin 3) :
    M.ringSeq r (4 * M.o k.val + (4 * (M.o (k.val + 1) - M.o k.val) - 3)) =
      M.emb (.inr (.inr (.inl (r, k)))) := by
  have := M.step k.val k.isLt
  rw [show 4 * M.o k.val + (4 * (M.o (k.val + 1) - M.o k.val) - 3) =
    4 * (M.o (k.val + 1) - 1) + 1 by omega, seq1]
  rfl

def edgeWalk (p : Port 3) (e : PrismEdge 3) (h : incident 3 p e) :
    (subdivision s).Walk (M.emb (.inl p)) (M.emb (.inr e)) :=
  if long : Long p e then
    (M.chain p.1.1 (4 * M.o p.1.2.val) (4 * (M.o (p.1.2.val + 1) - M.o p.1.2.val) - 3)).copy
      (by
        rw [long_start]
        obtain ⟨⟨r, k⟩, d⟩ := p
        obtain ⟨rfl : d = 0, _⟩ := long
        rfl)
      (by rw [long_end, long.2])
  else (M.adj_short p e h long).toWalk

theorem incident_of_adj {p : Port 3} {e : PrismEdge 3}
    (h : (subdivision 3).Adj (.inr e) (.inl p)) : incident 3 p e := h

def paths : ∀ u v, (subdivision 3).Adj u v → (subdivision s).Walk (M.emb u) (M.emb v)
  | .inl p, .inr e, h => M.edgeWalk p e h
  | .inr e, .inl p, h => (M.edgeWalk p e (incident_of_adj h)).reverse
  | .inl _, .inl _, h => False.elim h
  | .inr _, .inr _, h => False.elim h

theorem seq_ne_emb (r : Fin 2) (k : Fin 3) (N : ℕ) (lo : 4 * M.o k.val < N)
    (hi : N < 4 * M.o (k.val + 1) - 3) (v : PrismVertex 3) : M.ringSeq r N ≠ M.emb v := by
  intro e
  have top := M.next_le k
  have three : (0 : Fin 3) ≠ 1 := by decide
  have between : ∀ j : ℕ, j ≤ 3 → M.o k.val < M.o j → M.o (k.val + 1) ≤ M.o j := by
    intro j hj h
    exact M.le_of_le (M.index_lt (by omega) h hj) hj
  obtain ⟨m, h | h | h | h⟩ := residue N <;> subst N <;>
    rcases v with ⟨⟨r', j⟩, d⟩ | ⟨⟨r', j⟩, d⟩ | ⟨r', j⟩ | j <;>
    simp only [seq0, seq1, seq2, seq3, emb, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      Prod.mk.injEq] at e
  · have := M.col_inj (by omega) (M.o_lt j) e.1.2
    have := between j.val (by omega) (by omega)
    omega
  · have := M.col_inj (by omega) (M.prev_lt j).1 e.2
    have := M.step j.val j.isLt
    have := between (j.val + 1) j.isLt (by omega)
    omega
  · rcases M.col_wrap (by omega) (M.o_lt j) e.1.2 with c | c
    · have := between j.val (by omega) (by omega)
      omega
    · omega
  · rcases M.col_wrap (by omega) (M.o_lt j) e.1.2 with c | c
    · have := between j.val (by omega) (by omega)
      omega
    · omega

theorem adj_reflect (p : Port 3) (e : PrismEdge 3)
    (h : (subdivision s).Adj (M.emb (.inl p)) (M.emb (.inr e))) :
    incident 3 p e ∧ (Long p e → M.o (p.1.2.val + 1) = M.o p.1.2.val + 1) := by
  obtain ⟨⟨r, k⟩, d⟩ := p
  have step := M.step k.val k.isLt
  rcases e with ⟨⟨r', k'⟩, j⟩ | ⟨r', k'⟩ | k'
  · change incident s ((r, M.col (M.o k.val)), d) (.inl ((r', M.col (M.o k'.val)), j)) at h
    simp only [incident, prismEnds, Prod.mk.injEq] at h
    refine ⟨?_, fun l => by simp [Long] at l⟩
    simp only [incident, prismEnds, Prod.mk.injEq]
    rcases h with ⟨⟨rfl, c⟩, rfl⟩ | ⟨⟨rfl, c⟩, rfl⟩
    · exact Or.inl ⟨⟨rfl, M.col_o_inj c⟩, rfl⟩
    · exact Or.inr ⟨⟨rfl, M.col_o_inj c⟩, rfl⟩
  · change incident s ((r, M.col (M.o k.val)), d)
      (.inr (.inl (r', M.col (M.o (k'.val + 1) - 1)))) at h
    simp only [incident, prismEnds, Prod.mk.injEq] at h
    have step' := M.step k'.val k'.isLt
    rcases h with ⟨⟨rfl, c⟩, rfl⟩ | ⟨⟨rfl, c⟩, rfl⟩
    · have v := M.col_inj (M.o_lt k) (M.prev_lt k').1 c
      have kk : k = k' := by
        have a : k.val < k'.val + 1 := M.index_lt (by omega) (by omega) k'.isLt
        have b : k'.val < k.val + 1 := by
          by_contra n
          have := M.le_of_le (j := k.val + 1) (k := k'.val) (by omega) (by omega)
          have : M.o (k'.val + 1) - 1 < M.o (k.val + 1) := by omega
          omega
        exact Fin.ext (by omega)
      subst k'
      exact ⟨Or.inl rfl, fun _ => by change M.o (k.val + 1) = M.o k.val + 1; omega⟩
    · rw [rotate_col, show M.o (k'.val + 1) - 1 + 1 = M.o (k'.val + 1) by omega] at c
      have kk : k = finRotate 3 k' := by
        rcases M.col_wrap (M.next_le k') (M.o_lt k) c.symm with w | w
        · have v := M.o_inj (j := k'.val + 1) (k := k.val) k'.isLt (by omega) w
          have : k'.val < 2 := by omega
          apply Fin.ext
          rw [coe_finRotate, ite_eq_right (by
            intro q
            have := congrArg Fin.val q
            simp at this
            omega)]
          omega
        · have v := M.o_inj (j := k'.val + 1) (k := 3) k'.isLt (le_refl _) (by rw [w.1, M.last])
          have z := M.o_inj (j := k.val) (k := 0) (by omega) (by omega) (by rw [w.2, M.zero])
          have : k' = 2 := Fin.ext (by change k'.val = 2; omega)
          subst k'
          exact Fin.ext z
      refine ⟨?_, fun l => ?_⟩
      · rw [kk]
        exact Or.inr rfl
      · exact absurd l.1 (show (1 : Fin 3) ≠ 0 by decide)
  · change incident s ((r, M.col (M.o k.val)), d) (.inr (.inr (M.col (M.o k'.val)))) at h
    simp only [incident, prismEnds, Prod.mk.injEq] at h
    refine ⟨?_, fun l => by simp [Long] at l⟩
    simp only [incident, prismEnds, Prod.mk.injEq]
    rcases h with ⟨⟨rfl, c⟩, rfl⟩ | ⟨⟨rfl, c⟩, rfl⟩
    · exact Or.inl ⟨⟨rfl, M.col_o_inj c⟩, rfl⟩
    · exact Or.inr ⟨⟨rfl, M.col_o_inj c⟩, rfl⟩

theorem edgeWalk_isPath (p : Port 3) (e : PrismEdge 3) (h : incident 3 p e) :
    (M.edgeWalk p e h).IsPath := by
  unfold edgeWalk
  split
  · rw [SimpleGraph.Walk.isPath_copy]
    have key : ∀ (r : Fin 2) (A n : ℕ), A + n < 4 * s → (M.chain r A n).IsPath := by
      intro r A n
      induction n with
      | zero => intro _; simp [chain]
      | succ n ih =>
        intro lt
        refine (ih (by omega)).concat ?_ (M.seq_adj r (A + n))
        rw [chain_support]
        rintro ⟨i, hi, c⟩
        have := (M.seq_inj r r (by omega) (by omega) c).2
        omega
    apply key
    have := M.step p.1.2.val p.1.2.isLt
    have := M.next_le p.1.2
    omega
  · rename_i short
    exact SimpleGraph.Walk.IsPath.of_adj (M.adj_short p e h short)

theorem edgeWalk_support (p : Port 3) (e : PrismEdge 3) (h : incident 3 p e) (x : PrismVertex s) :
    x ∈ (M.edgeWalk p e h).support ↔
      x = M.emb (.inl p) ∨ x = M.emb (.inr e) ∨ M.Interior s(.inl p, .inr e) x := by
  unfold edgeWalk
  split
  · rename_i long
    obtain ⟨⟨r, k⟩, d⟩ := p
    obtain ⟨d0, rfl⟩ := long
    change d = 0 at d0
    subst d
    have step := M.step k.val k.isLt
    rw [SimpleGraph.Walk.support_copy, chain_support, ← long_start, ← long_end]
    dsimp only
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases i0 : i = 0
      · subst i
        exact Or.inl rfl
      by_cases il : i = 4 * (M.o (k.val + 1) - M.o k.val) - 3
      · subst i
        exact Or.inr (Or.inl rfl)
      exact Or.inr (Or.inr ⟨r, k, _, rfl, by omega, by omega, rfl⟩)
    · rintro (rfl | rfl | ⟨r', k', N, same, lo, hi, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨_, le_refl _, rfl⟩
      · rcases Sym2.eq_iff.1 same with ⟨a, _⟩ | ⟨a, _⟩
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at a
          obtain ⟨⟨rfl, rfl⟩, _⟩ := a
          change 4 * M.o k.val < N at lo
          exact ⟨N - 4 * M.o k.val, by omega,
            by rw [show 4 * M.o k.val + (N - 4 * M.o k.val) = N by omega]⟩
        · simp at a
  · rename_i short
    have none : ¬M.Interior s(.inl p, .inr e) x := by
      rintro ⟨r, k, _, same, _⟩
      rcases Sym2.eq_iff.1 same with ⟨a, b⟩ | ⟨a, _⟩
      · cases a
        cases b
        exact short ⟨rfl, rfl⟩
      · simp at a
    change x ∈ [M.emb (.inl p), M.emb (.inr e)] ↔ _
    simp [none]

theorem long_mem (r : Fin 2) (k : Fin 3) (N : ℕ) (lo : 4 * M.o k.val ≤ N)
    (hi : N + 1 ≤ 4 * M.o (k.val + 1) - 3) :
    ∃ h : (subdivision 3).Adj (.inl ((r, k), 0)) (.inr (.inr (.inl (r, k)))),
      s(M.ringSeq r N, M.ringSeq r (N + 1)) ∈ (M.paths _ _ h).edges := by
  refine ⟨Or.inl rfl, ?_⟩
  change _ ∈ (M.edgeWalk ((r, k), 0) (.inr (.inl (r, k))) (Or.inl rfl)).edges
  unfold edgeWalk
  rw [dite_eq_left ⟨rfl, rfl⟩, SimpleGraph.Walk.edges_copy]
  have step := M.step k.val k.isLt
  have := M.chain_edge r (4 * M.o k.val) (4 * (M.o (k.val + 1) - M.o k.val) - 3)
    (N - 4 * M.o k.val) (by omega)
  rwa [show 4 * M.o k.val + (N - 4 * M.o k.val) = N by omega] at this

theorem interior_neighbor (r : Fin 2) (k : Fin 3) (N : ℕ) (lo : 4 * M.o k.val < N)
    (hi : N < 4 * M.o (k.val + 1) - 3) (y : PrismVertex s)
    (adj : (subdivision s).Adj (M.ringSeq r N) y)
    (inU : (∃ v, y = M.emb v) ∨ ∃ u v, (subdivision 3).Adj u v ∧ M.Interior s(u, v) y) :
    y = M.ringSeq r (N - 1) ∨ y = M.ringSeq r (N + 1) := by
  have top := M.next_le k
  have unused : ∀ (i : ℕ) (j : Fin 3), M.o k.val < i → i < M.o (k.val + 1) → j ≠ 0 →
      y ≠ .inr (.inl ((r, M.col i), j)) := by
    intro i j h1 h2 j0 e
    rcases inU with ⟨v, hv⟩ | ⟨_, _, _, r', k', N', _, lo', hi', hv⟩
    · rw [e] at hv
      rcases v with ⟨⟨r', k'⟩, d⟩ | ⟨⟨r', k'⟩, d⟩ | ⟨r', k'⟩ | k' <;>
        simp only [emb, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, Prod.mk.injEq] at hv
      have c := M.col_inj (by omega) (M.o_lt k') hv.1.2
      have a : k.val < k'.val := M.index_lt (by omega) (by omega) (by omega)
      have := M.le_of_le (j := k.val + 1) (k := k'.val) a (by omega)
      omega
    · rw [e] at hv
      obtain ⟨m, h | h | h | h⟩ := residue N' <;> subst N' <;>
        simp only [seq0, seq1, seq2, seq3, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq,
          Prod.mk.injEq] at hv
      exact j0 hv.2
  have tri : ∀ (u : Station s) (j : Fin 3) (p : Port s), incident s p (.inl (u, j)) →
      p = (u, j) ∨ p = (u, finRotate 3 j) := fun _ _ _ h => h
  obtain ⟨m, h | h | h | h⟩ := residue N <;> subst N
  · rw [seq0] at adj
    rcases y with p | ⟨u, j⟩ | ⟨r', i⟩ | i
    · exact False.elim adj
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      have m1 : 0 < m := by omega
      have pred : M.ringSeq r (4 * m - 1) = .inr (.inl ((r, M.col m), 0)) := by
        rw [show 4 * m - 1 = 4 * (m - 1) + 3 by omega, seq3, show m - 1 + 1 = m by omega]
      rcases adj with ⟨e, f⟩ | ⟨e, f⟩
      · rcases f
        rcases e
        exact Or.inl pred.symm
      · rcases e
        have j2 : j = 2 := by
          have key : ∀ i : Fin 3, (0 : Fin 3) = finRotate 3 i → i = 2 := by decide
          exact key j f
        exact absurd rfl (unused m j (by omega) (by omega) (by rw [j2]; decide))
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      rcases adj with ⟨⟨rfl, rfl⟩, _⟩ | ⟨_, f⟩
      · exact Or.inr (M.seq1 r m).symm
      · exact absurd f (show (0 : Fin 3) ≠ 1 by decide)
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      rcases adj with ⟨_, f⟩ | ⟨_, f⟩ <;> exact absurd f (show (0 : Fin 3) ≠ 2 by decide)
  · rw [seq1] at adj
    rcases y with p | e
    · change incident s _ _ at adj
      rcases adj with e | e <;> subst p
      · exact Or.inl (M.seq0 r m).symm
      · refine Or.inr ?_
        rw [show 4 * m + 1 + 1 = 4 * m + 2 from rfl, seq2]
        exact congrArg (fun c => (Sum.inl ((r, c), (1 : Fin 3)) : PrismVertex s)) (M.rotate_col m)
    · exact False.elim adj
  · rw [seq2] at adj
    rcases y with p | ⟨u, j⟩ | ⟨r', i⟩ | i
    · exact False.elim adj
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      have succ : M.ringSeq r (4 * m + 2 + 1) = .inr (.inl ((r, M.col (m + 1)), 0)) := M.seq3 r m
      rcases adj with ⟨e, f⟩ | ⟨e, f⟩
      · rcases e
        subst j
        exact absurd rfl (unused (m + 1) 1 (by omega) (by omega) (by decide))
      · rcases e
        have j0 : j = 0 := by
          have key : ∀ i : Fin 3, (1 : Fin 3) = finRotate 3 i → i = 0 := by decide
          exact key j f
        subst j
        exact Or.inr succ.symm
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      rcases adj with ⟨_, f⟩ | ⟨⟨rfl, c⟩, _⟩
      · exact absurd f (show (1 : Fin 3) ≠ 0 by decide)
      · rw [← M.rotate_col] at c
        have := (finRotate s).injective c
        subst i
        exact Or.inl (M.seq1 r m).symm
    · change incident s _ _ at adj
      simp only [incident, prismEnds, Prod.mk.injEq] at adj
      rcases adj with ⟨_, f⟩ | ⟨_, f⟩ <;> exact absurd f (show (1 : Fin 3) ≠ 2 by decide)
  · rw [seq3] at adj
    rcases y with p | e
    · change incident s _ _ at adj
      rcases tri _ _ _ adj with e | e <;> subst p
      · refine Or.inr ?_
        rw [show 4 * m + 3 + 1 = 4 * (m + 1) by omega, seq0]
      · exact Or.inl (M.seq2 r m).symm
    · exact False.elim adj

theorem subdivides : InducedSubdivision (H := subdivision s) M.emb M.paths M.Interior where
  inj := M.emb_inj
  path u v h := by
    rcases u with p | e <;> rcases v with q | e'
    · exact False.elim h
    · exact M.edgeWalk_isPath p e' h
    · exact (M.edgeWalk_isPath q e (incident_of_adj h)).reverse
    · exact False.elim h
  reverse u v h x := by
    rcases u with p | e <;> rcases v with q | e'
    · exact False.elim h
    · change x ∈ (M.edgeWalk p e' h).reverse.edges ↔ x ∈ (M.edgeWalk p e' h).edges
      simp
    · change x ∈ (M.edgeWalk q e (incident_of_adj h)).edges ↔
        x ∈ (M.edgeWalk q e (incident_of_adj h)).reverse.edges
      simp
    · exact False.elim h
  support u v h x := by
    rcases u with p | e <;> rcases v with q | e'
    · exact False.elim h
    · exact M.edgeWalk_support p e' h x
    · have key := M.edgeWalk_support q e (incident_of_adj h) x
      change x ∈ (M.edgeWalk q e (incident_of_adj h)).reverse.support ↔ _
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, Sym2.eq_swap]
      exact key.trans or_left_comm
    · exact False.elim h
  fresh e x := by
    rintro ⟨r, k, N, _, lo, hi, rfl⟩ v
    exact M.seq_ne_emb r k N lo hi v
  unique e e' x := by
    rintro ⟨r, k, N, rfl, lo, hi, rfl⟩ ⟨r', k', N', rfl, lo', hi', same⟩
    have := M.next_le k
    have := M.next_le k'
    obtain ⟨rfl, rfl⟩ := M.seq_inj r r' (by omega) (by omega) same
    have a : M.o k.val < M.o (k'.val + 1) := by omega
    have b : M.o k'.val < M.o (k.val + 1) := by omega
    have c := M.index_lt (by omega) a k'.isLt
    have d := M.index_lt (by omega) b k.isLt
    have : k = k' := Fin.ext (by omega)
    subst k'
    rfl
  induced x y adj hx hy := by
    have interior : ∀ x y, (subdivision s).Adj x y →
        (∃ u v, (subdivision 3).Adj u v ∧ M.Interior s(u, v) x) →
        ((∃ v, y = M.emb v) ∨ ∃ u v, (subdivision 3).Adj u v ∧ M.Interior s(u, v) y) →
        ∃ u v, ∃ h : (subdivision 3).Adj u v, s(x, y) ∈ (M.paths u v h).edges := by
      rintro x y adj ⟨_, _, _, r, k, N, _, lo, hi, rfl⟩ hy
      rcases M.interior_neighbor r k N lo hi y adj hy with rfl | rfl
      · obtain ⟨h, mem⟩ := M.long_mem r k (N - 1) (by omega) (by omega)
        rw [show N - 1 + 1 = N by omega, Sym2.eq_swap] at mem
        exact ⟨_, _, h, mem⟩
      · obtain ⟨h, mem⟩ := M.long_mem r k N (by omega) (by omega)
        exact ⟨_, _, h, mem⟩
    rcases hx with ⟨u, rfl⟩ | hx
    swap
    · exact interior x y adj hx hy
    rcases hy with ⟨v, rfl⟩ | hy
    swap
    · obtain ⟨a, b, h, mem⟩ := interior y _ adj.symm hy (Or.inl ⟨u, rfl⟩)
      exact ⟨a, b, h, by rwa [Sym2.eq_swap]⟩
    have edge : ∀ (p : Port 3) (e : PrismEdge 3),
        (subdivision s).Adj (M.emb (.inl p)) (M.emb (.inr e)) →
        ∃ h : incident 3 p e, s(M.emb (.inl p), M.emb (.inr e)) ∈ (M.edgeWalk p e h).edges := by
      intro p e adj
      obtain ⟨h, short⟩ := M.adj_reflect p e adj
      refine ⟨h, ?_⟩
      unfold edgeWalk
      split
      · rename_i long
        obtain ⟨⟨r, k⟩, d⟩ := p
        obtain ⟨d0, rfl⟩ := long
        change d = 0 at d0
        subst d
        have len : M.o (k.val + 1) = M.o k.val + 1 := short ⟨rfl, rfl⟩
        rw [SimpleGraph.Walk.edges_copy]
        have := M.chain_edge r (4 * M.o k.val) (4 * (M.o (k.val + 1) - M.o k.val) - 3) 0 (by omega)
        rw [← long_start, ← long_end,
          show 4 * (M.o (k.val + 1) - M.o k.val) - 3 = 1 by omega]
        rwa [show 4 * (M.o (k.val + 1) - M.o k.val) - 3 = 1 by omega] at this
      · exact List.mem_singleton.2 rfl
    have port : ∀ p : Port 3, ∃ p', M.emb (.inl p) = .inl p' := fun _ => ⟨_, rfl⟩
    have side : ∀ e : PrismEdge 3, ∃ e', M.emb (.inr e) = .inr e' := by
      intro e
      rcases e with ⟨⟨r, k⟩, j⟩ | ⟨r, k⟩ | k <;> exact ⟨_, rfl⟩
    rcases u with p | e <;> rcases v with q | e'
    · obtain ⟨a, ha⟩ := port p
      obtain ⟨b, hb⟩ := port q
      rw [ha, hb] at adj
      exact False.elim adj
    · obtain ⟨h, mem⟩ := edge p e' adj
      exact ⟨.inl p, .inr e', h, mem⟩
    · obtain ⟨h, mem⟩ := edge q e adj.symm
      have h' : (subdivision 3).Adj (.inl q) (.inr e) := h
      refine ⟨.inl q, .inr e, h', ?_⟩
      change _ ∈ (M.edgeWalk q e h).edges
      rwa [Sym2.eq_swap]
    · obtain ⟨a, ha⟩ := side e
      obtain ⟨b, hb⟩ := side e'
      rw [ha, hb] at adj
      exact False.elim adj

end Marking

/-- The checked length-three case, in port coordinates. -/
theorem base_triple (a b c : PrismVertex 3) :
    (∃ (n : ℕ) (p : Fin (n + 1) → PrismVertex 3), InducedPath (subdivision 3) p ∧
      (∃ i, p i = a) ∧ (∃ i, p i = b) ∧ ∃ i, p i = c) ∨
    ∃ q : Port 3, (subdivision 3).Adj (.inl q) a ∧ (subdivision 3).Adj (.inl q) b ∧
      (subdivision 3).Adj (.inl q) c := by
  have back : ∀ x, prismIso.symm (prismEncoding x) = x := fun x => prismIso.symm_apply_apply x
  rcases triple_support (prismEncoding a) (prismEncoding b) (prismEncoding c) with
    ⟨u, ha, hb, hc⟩ | ⟨t, ha, hb, hc⟩
  · left
    have ne : (route u).length ≠ 0 := by
      intro h
      rw [List.length_eq_zero_iff] at h
      rw [h] at ha
      simp at ha
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero ne
    let p (i : Fin (n + 1)) := prismIso.symm ((route u).get (Fin.cast hn.symm i))
    have hp : InducedPath (subdivision 3) p := by
      have base := (routes_sound u).1
      refine ⟨fun i j e => ?_, fun i j => ?_⟩
      · exact Fin.cast_injective _ (base.1 _ _ (prismIso.symm.injective e))
      · exact prismIso.symm.map_adj_iff.trans (base.2 _ _)
    have found : ∀ x, prismEncoding x ∈ route u → ∃ i, p i = x := by
      intro x hx
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
      refine ⟨Fin.cast hn i, ?_⟩
      change prismIso.symm ((route u).get i) = x
      rw [hi, back]
    exact ⟨n, p, hp, found a ha, found b hb, found c hc⟩
  · right
    have port : ∀ c : Fin 18, ∃ q : Port 3, prismEncoding (.inl q) = original c := by decide +kernel
    obtain ⟨q, hq⟩ := port t
    have adj : ∀ x, prismEncoding x ∈ star t → (subdivision 3).Adj (.inl q) x := by
      intro x hx
      rw [← encoding_adjacency, hq]
      exact (mem_star t _).1 hx
    exact ⟨q, adj a ha, adj b hb, adj c hc⟩

def markColumn (s : ℕ) : PrismVertex s → Fin s
  | .inl p => p.1.2
  | .inr (.inl p) => p.1.2
  | .inr (.inr (.inl u)) => finRotate s u.2
  | .inr (.inr (.inr i)) => i

theorem exists_marking {s : ℕ} (C : Finset (Fin s)) (card : C.card = 3) :
    ∃ M : Marking s, ∀ i ∈ C, ∃ k : Fin 3, M.col (M.o k.val) = i := by
  let c := C.orderEmbOfFin card
  have lt01 : (c 0).val < (c 1).val := c.strictMono (show (0 : Fin 3) < 1 by decide)
  have lt12 : (c 1).val < (c 2).val := c.strictMono (show (1 : Fin 3) < 2 by decide)
  have lt2 := (c 2).isLt
  let o (k : ℕ) : ℕ :=
    if k = 0 then 0 else if k = 1 then (c 1).val - (c 0).val
    else if k = 2 then (c 2).val - (c 0).val else s
  have step : ∀ k < 3, o k < o (k + 1) := by
    intro k hk
    interval_cases k <;> simp [o] <;> omega
  let M : Marking s := ⟨(c 0).val, o, by simp [o], step, by simp [o]⟩
  have value : ∀ k : Fin 3, M.col (M.o k.val) = c k := by
    intro k
    apply Fin.ext
    change ((c 0).val + o k.val) % s = (c k).val
    have e : (c 0).val + o k.val = (c k).val := by
      fin_cases k <;> simp [o]
    rw [e, Nat.mod_eq_of_lt (c k).isLt]
  refine ⟨M, fun i hi => ?_⟩
  have : i ∈ Set.range c := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨k, hk⟩ := this
  exact ⟨k, (value k).trans hk⟩

theorem preimage_of_marked {s : ℕ} (M : Marking s) (x : PrismVertex s)
    (marked : ∃ k : Fin 3, M.col (M.o k.val) = markColumn s x) : ∃ x', M.emb x' = x := by
  obtain ⟨k, hk⟩ := marked
  rcases x with ⟨⟨r, i⟩, d⟩ | ⟨⟨r, i⟩, d⟩ | ⟨r, i⟩ | i
  · refine ⟨.inl ((r, k), d), ?_⟩
    change M.col (M.o k.val) = i at hk
    simp only [Marking.emb, hk]
  · refine ⟨.inr (.inl ((r, k), d)), ?_⟩
    change M.col (M.o k.val) = i at hk
    simp only [Marking.emb, hk]
  · change M.col (M.o k.val) = finRotate s i at hk
    have prev : ∀ k : Fin 3, ∃ j : Fin 3, M.col (M.o (j.val + 1)) = M.col (M.o k.val) := by
      intro k
      fin_cases k
      · refine ⟨2, ?_⟩
        change M.col (M.o 3) = M.col (M.o 0)
        rw [M.zero, M.last, M.col_period]
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    obtain ⟨j, hj⟩ := prev k
    refine ⟨.inr (.inr (.inl (r, j))), ?_⟩
    have step := M.step j.val j.isLt
    have : M.col (M.o (j.val + 1) - 1) = i := by
      apply (finRotate s).injective
      rw [M.rotate_col, show M.o (j.val + 1) - 1 + 1 = M.o (j.val + 1) by omega, hj, hk]
    simp only [Marking.emb, this]
  · refine ⟨.inr (.inr (.inr k)), ?_⟩
    change M.col (M.o k.val) = i at hk
    simp only [Marking.emb, hk]

/-- The extra column needed to keep a port star intact. -/
def Extra {s : ℕ} (x y z : PrismVertex s) (i : Fin s) : Prop :=
  ∃ (r : Fin 2) (t u : Port s), x = .inr (.inr (.inl (r, i))) ∧ y = .inr (.inl t) ∧
    z = .inr (.inl u) ∧ t.1.2 = u.1.2

theorem columns_exist {s : ℕ} (hs : 3 ≤ s) (x y z : PrismVertex s) :
    ∃ C : Finset (Fin s), C.card = 3 ∧ markColumn s x ∈ C ∧ markColumn s y ∈ C ∧
      markColumn s z ∈ C ∧ (∀ i, Extra x y z i → i ∈ C) ∧ (∀ i, Extra y x z i → i ∈ C) ∧
      (∀ i, Extra z x y i → i ∈ C) := by
  classical
  have main : ∃ D : Finset (Fin s), D.card ≤ 3 ∧ markColumn s x ∈ D ∧ markColumn s y ∈ D ∧
      markColumn s z ∈ D ∧ (∀ i, Extra x y z i → i ∈ D) ∧ (∀ i, Extra y x z i → i ∈ D) ∧
      (∀ i, Extra z x y i → i ∈ D) := by
    have special : ∀ (x y z : PrismVertex s) (i : Fin s), Extra x y z i →
        ∃ D : Finset (Fin s), D.card ≤ 3 ∧ markColumn s x ∈ D ∧ markColumn s y ∈ D ∧
          markColumn s z ∈ D ∧ (∀ j, Extra x y z j → j ∈ D) ∧ (∀ j, ¬Extra y x z j) ∧
          (∀ j, ¬Extra z x y j) := by
      rintro x y z i ⟨r, t, u, rfl, rfl, rfl, same⟩
      refine ⟨{i, finRotate s i, t.1.2}, Finset.card_le_three, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [markColumn]
      · simp [markColumn]
      · simp [markColumn, same]
      · rintro j ⟨r', _, _, e, _⟩
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
        simp [e.2]
      · rintro j ⟨_, _, _, e, _⟩
        simp at e
      · rintro j ⟨_, _, _, e, _⟩
        simp at e
    by_cases h1 : ∃ i, Extra x y z i
    · obtain ⟨i, h⟩ := h1
      obtain ⟨D, c, a, b, d, e, f, g⟩ := special x y z i h
      exact ⟨D, c, a, b, d, e, fun j q => absurd q (f j), fun j q => absurd q (g j)⟩
    by_cases h2 : ∃ i, Extra y x z i
    · obtain ⟨i, h⟩ := h2
      obtain ⟨D, c, a, b, d, e, _, g⟩ := special y x z i h
      refine ⟨D, c, b, a, d, fun j q => absurd ⟨j, q⟩ h1, e, fun j q => ?_⟩
      obtain ⟨r, t, u, q1, q2, q3, same⟩ := q
      exact absurd ⟨r, u, t, q1, q3, q2, same.symm⟩ (g j)
    by_cases h3 : ∃ i, Extra z x y i
    · obtain ⟨i, h⟩ := h3
      obtain ⟨D, c, a, b, d, e, _, _⟩ := special z x y i h
      exact ⟨D, c, b, d, a, fun j q => absurd ⟨j, q⟩ h1, fun j q => absurd ⟨j, q⟩ h2, e⟩
    refine ⟨{markColumn s x, markColumn s y, markColumn s z}, Finset.card_le_three,
      by simp, by simp, by simp, fun j q => absurd ⟨j, q⟩ h1, fun j q => absurd ⟨j, q⟩ h2,
      fun j q => absurd ⟨j, q⟩ h3⟩
  obtain ⟨D, card, a, b, c, d, e, f⟩ := main
  obtain ⟨C, sub, card'⟩ := Finset.exists_superset_card_eq card (by simpa using hs)
  exact ⟨C, card', sub a, sub b, sub c, fun i h => sub (d i h), fun i h => sub (e i h),
    fun i h => sub (f i h)⟩

theorem star_adj {s : ℕ} (M : Marking s) (q : Port 3) (x y z : PrismVertex 3)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : (subdivision 3).Adj (.inl q) x) (hy : (subdivision 3).Adj (.inl q) y)
    (hz : (subdivision 3).Adj (.inl q) z)
    (extra : ∀ i, Extra (M.emb x) (M.emb y) (M.emb z) i →
      ∃ k : Fin 3, M.col (M.o k.val) = i) :
    (subdivision s).Adj (M.emb (.inl q)) (M.emb x) := by
  rcases x with p | e
  · exact False.elim hx
  by_cases long : Marking.Long q e
  swap
  · exact M.adj_short q e hx long
  obtain ⟨⟨r, k⟩, d⟩ := q
  obtain ⟨d0, rfl⟩ := long
  change d = 0 at d0
  subst d
  have other : ∀ w : PrismVertex 3, (subdivision 3).Adj (.inl ((r, k), 0)) w →
      .inr (.inr (.inl (r, k))) ≠ w → ∃ j, w = .inr (.inl ((r, k), j)) := by
    intro w hw ne
    rcases w with p | ⟨u, j⟩ | ⟨r', k'⟩ | k'
    · exact False.elim hw
    · change incident 3 _ _ at hw
      simp only [incident, prismEnds] at hw
      rcases hw with h | h
      · cases h
        exact ⟨_, rfl⟩
      · simp only [Prod.mk.injEq] at h
        exact ⟨j, by rw [h.1]⟩
    · change incident 3 _ _ at hw
      simp only [incident, prismEnds, Prod.mk.injEq] at hw
      rcases hw with ⟨⟨rfl, rfl⟩, _⟩ | ⟨_, f⟩
      · exact absurd rfl ne
      · exact absurd f (show (0 : Fin 3) ≠ 1 by decide)
    · change incident 3 _ _ at hw
      simp only [incident, prismEnds, Prod.mk.injEq] at hw
      rcases hw with ⟨_, f⟩ | ⟨_, f⟩ <;> exact absurd f (show (0 : Fin 3) ≠ 2 by decide)
  obtain ⟨jy, rfl⟩ := other y hy xy
  obtain ⟨jz, rfl⟩ := other z hz xz
  obtain ⟨k', hk⟩ := extra (M.col (M.o (k.val + 1) - 1))
    ⟨r, _, _, rfl, rfl, rfl, rfl⟩
  have v := M.col_inj (M.o_lt k') (M.prev_lt k).1 hk
  have step := M.step k.val k.isLt
  have le : M.o k.val ≤ M.o k'.val := by omega
  have a : k.val ≤ k'.val := by
    by_contra n
    have := M.lt_of_lt (j := k'.val) (k := k.val) (by omega) (by omega)
    omega
  have b : k'.val < k.val + 1 := M.index_lt (by omega) (by omega) k.isLt
  have same : k'.val = k.val := by omega
  rw [same] at v
  change incident s ((r, M.col (M.o k.val)), 0) (.inr (.inl (r, M.col (M.o (k.val + 1) - 1))))
  rw [← v]
  exact Or.inl rfl

/-- Any three vertices of the subdivided expanded prism either share a port
neighbor or lie on a common induced path. -/
theorem family_triple {s : ℕ} (hs : 3 ≤ s) (x y z : PrismVertex s)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (∃ (m : ℕ) (p : Fin m → PrismVertex s), InducedPath (subdivision s) p ∧
      (∃ i, p i = x) ∧ (∃ i, p i = y) ∧ ∃ i, p i = z) ∨
    ∃ q : Port s, (subdivision s).Adj (.inl q) x ∧ (subdivision s).Adj (.inl q) y ∧
      (subdivision s).Adj (.inl q) z := by
  obtain ⟨C, card, cx, cy, cz, ex, ey, ez⟩ := columns_exist hs x y z
  obtain ⟨M, marked⟩ := exists_marking C card
  obtain ⟨a, rfl⟩ := preimage_of_marked M x (marked _ cx)
  obtain ⟨b, rfl⟩ := preimage_of_marked M y (marked _ cy)
  obtain ⟨c, rfl⟩ := preimage_of_marked M z (marked _ cz)
  have ab : a ≠ b := fun e => xy (by rw [e])
  have ac : a ≠ c := fun e => xz (by rw [e])
  have bc : b ≠ c := fun e => yz (by rw [e])
  rcases base_triple a b c with ⟨n, p, hp, ⟨i, hi⟩, ⟨j, hj⟩, ⟨l, hl⟩⟩ | ⟨q, ha, hb, hc⟩
  · left
    obtain ⟨m, w, hw, image⟩ := lift_induced M.subdivides p hp
    refine ⟨m, w, hw, ?_, ?_, ?_⟩
    · rw [← hi]; exact image i
    · rw [← hj]; exact image j
    · rw [← hl]; exact image l
  · right
    refine ⟨((q.1.1, M.col (M.o q.1.2.val)), q.2), ?_, ?_, ?_⟩
    · exact star_adj M q a b c ab ac bc ha hb hc (fun i h => marked i (ex i h))
    · exact star_adj M q b a c ab.symm bc ac hb ha hc (fun i h => marked i (ey i h))
    · exact star_adj M q c a b ac.symm bc.symm ab hc ha hb (fun i h => marked i (ez i h))

end MonophonicProduct
