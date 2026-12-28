import DiscreteGeometryConvexity.Lattice

/-!
# Pick's theorem for triangulated lattice polygons

A polygon is given by its corners and boundary lattice points in counterclockwise order. `Region`
builds such polygons with a triangulation: start with an elementary triangle and glue two regions along
a common path. The points inside the path become interior points.
-/

namespace DiscreteGeometryConvexity

/-- A triangle given by its corners. -/
abbrev Tri := Pt × Pt × Pt

/-- The triangle is counterclockwise with double area one. -/
def Tri.Unit (t : Tri) : Prop := orient t.1 t.2.1 t.2.2 = 1

/-- `p` lies in the closed triangle `t`. -/
def Tri.Has (t : Tri) (p : Pt) : Prop := InTriangle t.1 t.2.1 t.2.2 p

/-- All corners of `t` lie on the right of the line from `a` to `b` or on it. -/
def rightOf (a b : Pt) (t : Tri) : Bool :=
  decide (orient a b t.1 ≤ 0) && decide (orient a b t.2.1 ≤ 0) && decide (orient a b t.2.2 ≤ 0)

/-- An edge of `s` has `t` on its other side. -/
def beyond (s t : Tri) : Bool := rightOf s.1 s.2.1 t || rightOf s.2.1 s.2.2 t || rightOf s.2.2 s.1 t

/-- An edge of one triangle separates the two triangles. -/
def Apart (s t : Tri) : Prop := (beyond s t || beyond t s) = true

/-- **Valid triangulated lattice polygons.** `Region bd int ts` says: `bd` is the boundary cycle, `int` the
list of interior vertices, and `ts` the list of triangles.

* `tri`: a counterclockwise triangle of double area one.
* `rotate`: the boundary cycle may start at any of its points.
* `glue`: two regions share the path from `x` through `K` to `y`, have no other vertex in common, and
  every triangle of one is separated by an edge from every triangle of the other. The path is
  removed from the boundary and the points of `K` become interior points. -/
inductive Region : List Pt → List Pt → List Tri → Prop
  | tri {a b c : Pt} (h : orient a b c = 1) : Region [a, b, c] [] [(a, b, c)]
  | rotate {a : Pt} {l int : List Pt} {ts : List Tri} (h : Region (a :: l) int ts) : Region (l ++ [a]) int ts
  | glue {x y : Pt} {K L₁ L₂ I₁ I₂ : List Pt} {T₁ T₂ : List Tri}
      (h₁ : Region (x :: K ++ y :: L₁) I₁ T₁) (h₂ : Region (y :: K.reverse ++ x :: L₂) I₂ T₂)
      (hv : ∀ p, p ∈ L₁ ++ I₁ → p ∉ L₂ ++ I₂) (ht : ∀ s, s ∈ T₁ → ∀ t, t ∈ T₂ → Apart s t) :
      Region (y :: L₁ ++ x :: L₂) (K ++ I₁ ++ I₂) (T₁ ++ T₂)

/-! ## Shoelace formula -/

/-- The sum of the cross products along a path. -/
def walk : List Pt → Int
  | [] => 0
  | [_] => 0
  | a :: b :: l => cross a b + walk (b :: l)

/-- The shoelace formula: twice the signed area enclosed by a cycle. -/
def shoelace : List Pt → Int
  | [] => 0
  | a :: l => walk (a :: l ++ [a])

theorem walk_split : ∀ (l : List Pt) (x : Pt) (r : List Pt), walk (l ++ x :: r) = walk (l ++ [x]) + walk (x :: r)
  | [], x, r => by simp [walk]
  | [a], x, r => by simp [walk]
  | a :: b :: l, x, r => by
    have := walk_split (b :: l) x r
    simp only [List.cons_append, walk] at this ⊢
    rw [this, Int.add_assoc]

theorem cross_comm (a b : Pt) : cross a b = -cross b a := by simp only [cross]; grind

theorem walk_reverse : ∀ l : List Pt, walk l.reverse = -walk l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have h := walk_reverse (b :: l)
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
    rw [List.reverse_cons] at h
    show walk (l.reverse ++ b :: [a]) = _
    rw [walk_split, h]
    simp only [walk]
    rw [cross_comm b a]; omega

theorem shoelace_rotate (a : Pt) (l : List Pt) : shoelace (l ++ [a]) = shoelace (a :: l) := by
  cases l with
  | nil => rfl
  | cons b l =>
    show walk (b :: (l ++ [a]) ++ [b]) = walk (a :: b :: l ++ [a])
    have h := walk_split (b :: l) a [b]
    simp only [List.cons_append, List.append_assoc, walk, List.nil_append] at h ⊢
    rw [h]; omega

theorem shoelace_tri (a b c : Pt) : shoelace [a, b, c] = orient a b c := by
  rw [orient_eq_cross]
  show cross a b + (cross b c + (cross c a + 0)) = _
  omega

/-- The common path cancels when two cycles are glued. -/
theorem shoelace_glue (x y : Pt) (K L₁ L₂ : List Pt) :
    shoelace (y :: L₁ ++ x :: L₂)
      = shoelace (x :: K ++ y :: L₁) + shoelace (y :: K.reverse ++ x :: L₂) := by
  have h1 : walk (x :: K ++ y :: (L₁ ++ [x])) = walk (x :: K ++ [y]) + walk (y :: (L₁ ++ [x])) :=
    walk_split (x :: K) y (L₁ ++ [x])
  have h2 : walk (y :: K.reverse ++ x :: (L₂ ++ [y])) = walk (y :: K.reverse ++ [x]) + walk (x :: (L₂ ++ [y])) :=
    walk_split (y :: K.reverse) x (L₂ ++ [y])
  have h3 : walk (y :: L₁ ++ x :: (L₂ ++ [y])) = walk (y :: L₁ ++ [x]) + walk (x :: (L₂ ++ [y])) :=
    walk_split (y :: L₁) x (L₂ ++ [y])
  have h4 : walk (y :: K.reverse ++ [x]) = -walk (x :: K ++ [y]) := by
    rw [← walk_reverse]; simp
  simp only [shoelace, List.cons_append, List.append_assoc] at *
  rw [h1, h2, h3, h4]; omega

/-- The directed edges of a path. -/
def pairs : List Pt → List (Pt × Pt)
  | [] => []
  | [_] => []
  | a :: b :: l => (a, b) :: pairs (b :: l)

/-- The directed edges of a cycle. -/
def cycleEdges : List Pt → List (Pt × Pt)
  | [] => []
  | a :: l => pairs (a :: l ++ [a])

/-- The directed edges of a list of triangles. -/
def triEdges (ts : List Tri) : List (Pt × Pt) := ts.flatMap fun t => [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]

theorem pairs_split : ∀ (l : List Pt) (x : Pt) (r : List Pt), pairs (l ++ x :: r) = pairs (l ++ [x]) ++ pairs (x :: r)
  | [], x, r => by simp [pairs]
  | [a], x, r => by simp [pairs]
  | a :: b :: l, x, r => by
    have := pairs_split (b :: l) x r
    simp only [List.cons_append, pairs] at this ⊢
    rw [this]

theorem mem_pairs_reverse (u v : Pt) : ∀ l : List Pt, (u, v) ∈ pairs l.reverse ↔ (v, u) ∈ pairs l
  | [] => by simp [pairs]
  | [_] => by simp [pairs]
  | a :: b :: l => by
    have h := mem_pairs_reverse u v (b :: l)
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
    rw [List.reverse_cons] at h
    show (u, v) ∈ pairs (l.reverse ++ b :: [a]) ↔ _
    rw [pairs_split, List.mem_append, h]
    simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    grind

theorem cycleEdges_split (x y : Pt) (K L : List Pt) :
    cycleEdges (x :: K ++ y :: L) = pairs (x :: K ++ [y]) ++ pairs (y :: L ++ [x]) := by
  have := pairs_split (x :: K) y (L ++ [x])
  simp only [cycleEdges, List.cons_append, List.append_assoc] at *
  exact this

theorem mem_cycleEdges_rotate (e : Pt × Pt) (a : Pt) (l : List Pt) :
    e ∈ cycleEdges (l ++ [a]) ↔ e ∈ cycleEdges (a :: l) := by
  cases l with
  | nil => rfl
  | cons b l =>
    have h1 := cycleEdges_split b a l []
    have h2 := cycleEdges_split a b [] l
    simp only [List.cons_append, List.nil_append] at h1 h2 ⊢
    rw [h1, h2, List.mem_append, List.mem_append]; exact Or.comm

theorem mem_of_pairs (u v : Pt) : ∀ l : List Pt, (u, v) ∈ pairs l → u ∈ l ∧ v ∈ l
  | [], h => by simp [pairs] at h
  | [_], h => by simp [pairs] at h
  | a :: b :: l, h => by
    simp only [pairs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have := mem_of_pairs u v (b :: l) h
      exact ⟨.tail _ this.1, .tail _ this.2⟩

/-- The end points of the edges of a cycle are members of the cycle. -/
theorem mem_of_cycleEdges {u v : Pt} {l : List Pt} (h : (u, v) ∈ cycleEdges l) : u ∈ l ∧ v ∈ l := by
  cases l with
  | nil => simp [cycleEdges] at h
  | cons a l =>
    have := mem_of_pairs u v _ h
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this ⊢
    grind

theorem triEdges_append (s t : List Tri) : triEdges (s ++ t) = triEdges s ++ triEdges t := by
  simp [triEdges]

/-- The sum of the double areas of the triangles. -/
def triSum (ts : List Tri) : Int := (ts.map fun t => orient t.1 t.2.1 t.2.2).sum

theorem triSum_append (s t : List Tri) : triSum (s ++ t) = triSum s + triSum t := by
  simp [triSum, List.sum_append]

namespace Region

variable {bd int : List Pt} {ts : List Tri}

/-- The enclosed area is the sum of the areas of the triangles. -/
theorem area_eq (h : Region bd int ts) : shoelace bd = triSum ts := by
  induction h with
  | tri h => rw [shoelace_tri]; simp [triSum]
  | rotate _ ih => rw [shoelace_rotate, ih]
  | glue _ _ _ _ ih₁ ih₂ => rw [shoelace_glue, ih₁, ih₂, triSum_append]

/-- **Pick's theorem.** For a valid triangulated lattice polygon with `I` interior and `B` boundary
vertices, the double area is `2 I + B - 2`. -/
theorem pick (h : Region bd int ts) : shoelace bd = 2 * int.length + bd.length - 2 := by
  induction h with
  | tri h => rw [shoelace_tri, h]; rfl
  | rotate _ ih => rw [shoelace_rotate, ih]; simp
  | @glue x y K L₁ L₂ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    rw [shoelace_glue, ih₁, ih₂]
    simp only [List.length_append, List.length_cons, List.length_reverse]
    omega

theorem unit (h : Region bd int ts) : ∀ t, t ∈ ts → t.Unit := by
  induction h with
  | tri h => intro t ht; rw [List.mem_singleton.1 ht]; exact h
  | rotate _ ih => exact ih
  | glue _ _ _ _ ih₁ ih₂ => intro t ht; exact (List.mem_append.1 ht).elim (ih₁ t) (ih₂ t)

/-- The number of triangles is the double area. -/
theorem triangles (h : Region bd int ts) : (ts.length : Int) = 2 * int.length + bd.length - 2 := by
  rw [← h.pick, h.area_eq]
  have : ∀ ts : List Tri, (∀ t, t ∈ ts → t.Unit) → (ts.length : Int) = triSum ts := fun ts => by
    induction ts with
    | nil => intro _; rfl
    | cons t ts ih =>
      intro h
      have h1 := ih fun s hs => h s (.tail _ hs)
      have h2 : orient t.1 t.2.1 t.2.2 = 1 := h t (.head _)
      simp only [triSum, List.map_cons, List.sum_cons, List.length_cons] at *
      omega
  exact this ts h.unit

/-- No vertex is listed twice, neither on the boundary nor inside. -/
theorem nodup (h : Region bd int ts) : (bd ++ int).Nodup := by
  induction h with
  | @tri a b c h =>
    have h1 : a ≠ b := by rintro rfl; simp only [orient] at h; grind
    have h2 : a ≠ c := by rintro rfl; simp only [orient] at h; grind
    have h3 : b ≠ c := by rintro rfl; simp only [orient] at h; grind
    simp [h1, h2, h3]
  | rotate _ ih =>
    refine List.Perm.nodup ?_ ih
    exact (List.perm_append_comm (l₁ := [_])).append_right _
  | @glue x y K L₁ L₂ I₁ I₂ _ _ _ _ hv _ ih₁ ih₂ =>
    simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons, List.cons_append,
      List.mem_reverse] at *
    grind

/-- Any two triangles are separated by an edge of one of them. -/
theorem apart (h : Region bd int ts) : ts.Pairwise Apart := by
  induction h with
  | tri h => exact List.pairwise_singleton _ _
  | rotate _ ih => exact ih
  | glue _ _ _ ht ih₁ ih₂ => exact List.pairwise_append.2 ⟨ih₁, ih₂, ht⟩

/-- Every edge of the boundary cycle is an edge of a triangle. -/
theorem boundary_edge (h : Region bd int ts) (e : Pt × Pt) (he : e ∈ cycleEdges bd) : e ∈ triEdges ts := by
  induction h with
  | tri h => simpa [cycleEdges, pairs, triEdges] using he
  | rotate _ ih => exact ih ((mem_cycleEdges_rotate e _ _).1 he)
  | glue _ _ _ _ ih₁ ih₂ =>
    rw [cycleEdges_split, List.mem_append] at he
    rw [triEdges_append, List.mem_append]
    exact he.imp (fun g => ih₁ (by rw [cycleEdges_split]; exact List.mem_append_right _ g))
      (fun g => ih₂ (by rw [cycleEdges_split]; exact List.mem_append_right _ g))

/-- **Edges match.** Every edge of a triangle is on the boundary cycle, or a triangle on the other side has the
same edge in the opposite direction. -/
theorem edge_shared (h : Region bd int ts) (u v : Pt) (he : (u, v) ∈ triEdges ts) :
    (u, v) ∈ cycleEdges bd ∨ (v, u) ∈ triEdges ts := by
  induction h with
  | tri h => exact .inl (by simpa [cycleEdges, pairs, triEdges] using he)
  | rotate _ ih => exact (ih he).imp_left (mem_cycleEdges_rotate _ _ _).2
  | @glue x y K L₁ L₂ _ _ _ _ h₁ h₂ _ _ ih₁ ih₂ =>
    have path : ∀ a b : Pt, (a, b) ∈ pairs (x :: K ++ [y]) ↔ (b, a) ∈ pairs (y :: K.reverse ++ [x]) := fun a b => by
      rw [← mem_pairs_reverse]; simp
    rw [triEdges_append, List.mem_append] at he
    rw [cycleEdges_split, triEdges_append, List.mem_append, List.mem_append]
    rcases he with he | he
    · rcases ih₁ he with g | g
      · rw [cycleEdges_split, List.mem_append] at g
        rcases g with g | g
        · refine .inr (.inr (h₂.boundary_edge _ ?_))
          rw [cycleEdges_split]; exact List.mem_append_left _ ((path u v).1 g)
        · exact .inl (.inl g)
      · exact .inr (.inl g)
    · rcases ih₂ he with g | g
      · rw [cycleEdges_split, List.mem_append] at g
        rcases g with g | g
        · refine .inr (.inl (h₁.boundary_edge _ ?_))
          rw [cycleEdges_split]; exact List.mem_append_left _ ((path v u).2 g)
        · exact .inl (.inr g)
      · exact .inr (.inr g)

/-- **Interior points are surrounded by triangles.** Every triangle edge at an interior point is shared with a
triangle on its other side. -/
theorem interior_closed (h : Region bd int ts) {p u v : Pt} (hp : p ∈ int) (hu : u = p ∨ v = p)
    (he : (u, v) ∈ triEdges ts) : (v, u) ∈ triEdges ts := by
  refine (h.edge_shared u v he).resolve_left fun g => ?_
  have hm := mem_of_cycleEdges g
  have hd := (List.nodup_append.1 h.nodup).2.2
  rcases hu with rfl | rfl
  · exact hd _ hm.1 _ hp rfl
  · exact hd _ hm.2 _ hp rfl

/-- The vertices are the corners of the triangles. -/
theorem mem_iff (h : Region bd int ts) (p : Pt) :
    p ∈ bd ++ int ↔ ∃ t, t ∈ ts ∧ (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2) := by
  induction h with
  | @tri a b c h => simp
  | rotate _ ih => rw [← ih]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil]; grind
  | @glue x y K L₁ L₂ I₁ I₂ T₁ T₂ _ _ _ _ ih₁ ih₂ =>
    have e : p ∈ (y :: L₁ ++ x :: L₂) ++ (K ++ I₁ ++ I₂) ↔
        p ∈ (x :: K ++ y :: L₁) ++ I₁ ∨ p ∈ (y :: K.reverse ++ x :: L₂) ++ I₂ := by
      simp only [List.mem_append, List.mem_cons, List.mem_reverse]; grind
    rw [e, ih₁, ih₂]
    simp only [List.mem_append]
    constructor
    · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
      · exact ⟨t, .inl ht, h⟩
      · exact ⟨t, .inr ht, h⟩
    · rintro ⟨t, ht | ht, h⟩
      · exact .inl ⟨t, ht, h⟩
      · exact .inr ⟨t, ht, h⟩

/-- **The count is complete.** The lattice points covered by the closed triangles are the listed vertices. -/
theorem lattice_points (h : Region bd int ts) (p : Pt) : (∃ t, t ∈ ts ∧ t.Has p) ↔ p ∈ bd ++ int := by
  rw [h.mem_iff]
  constructor
  · rintro ⟨t, ht, hp⟩
    exact ⟨t, ht, elementary_of_one (h.unit t ht) p hp⟩
  · rintro ⟨t, ht, hp⟩
    have hu : orient t.1 t.2.1 t.2.2 = 1 := h.unit t ht
    refine ⟨t, ht, (inTriangle_iff (by omega) p).2 ?_⟩
    rcases hp with rfl | rfl | rfl <;> simp only [orient] at * <;> grind

end Region

/-- A point strictly inside `s` is not in a triangle beyond an edge of `s`, and conversely: triangles that
are apart have no common point that is strictly inside one of them. -/
theorem apart_disjoint {s t : Tri} (h : Apart s t) (hs : s.Unit) (ht : t.Unit) (q : Vec 2)
    (q1 : 0 < orientQ s.1.toVec s.2.1.toVec q) (q2 : 0 < orientQ s.2.1.toVec s.2.2.toVec q)
    (q3 : 0 < orientQ s.2.2.toVec s.1.toVec q)
    (r1 : 0 < orientQ t.1.toVec t.2.1.toVec q) (r2 : 0 < orientQ t.2.1.toVec t.2.2.toVec q)
    (r3 : 0 < orientQ t.2.2.toVec t.1.toVec q) : False := by
  -- the point `q` has positive weights in both triangles
  have key : ∀ (a b : Pt) (t : Tri), t.Unit → rightOf a b t = true →
      0 < orientQ t.1.toVec t.2.1.toVec q → 0 < orientQ t.2.1.toVec t.2.2.toVec q →
      0 < orientQ t.2.2.toVec t.1.toVec q → orientQ a.toVec b.toVec q ≤ 0 := by
    rintro a b ⟨u, v, w⟩ hu hr r1 r2 r3
    simp only [rightOf, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hr r1 r2 r3
    obtain ⟨g1, g2, g3⟩ := hr
    have hu : orient u v w = 1 := hu
    have c1 : orientQ a.toVec b.toVec u.toVec ≤ 0 := by rw [orientQ_toVec]; exact Rat.intCast_nonpos.2 g1
    have c2 : orientQ a.toVec b.toVec v.toVec ≤ 0 := by rw [orientQ_toVec]; exact Rat.intCast_nonpos.2 g2
    have c3 : orientQ a.toVec b.toVec w.toVec ≤ 0 := by rw [orientQ_toVec]; exact Rat.intCast_nonpos.2 g3
    have cu : orientQ u.toVec v.toVec w.toVec = 1 := by rw [orientQ_toVec, hu, Rat.intCast_one]
    have p1 := Rat.mul_nonneg (Rat.le_of_lt r2) (show 0 ≤ -orientQ a.toVec b.toVec u.toVec by grind)
    have p2 := Rat.mul_nonneg (Rat.le_of_lt r3) (show 0 ≤ -orientQ a.toVec b.toVec v.toVec by grind)
    have p3 := Rat.mul_nonneg (Rat.le_of_lt r1) (show 0 ≤ -orientQ a.toVec b.toVec w.toVec by grind)
    have e : orientQ u.toVec v.toVec w.toVec * orientQ a.toVec b.toVec q
        = orientQ v.toVec w.toVec q * orientQ a.toVec b.toVec u.toVec
        + orientQ w.toVec u.toVec q * orientQ a.toVec b.toVec v.toVec
        + orientQ u.toVec v.toVec q * orientQ a.toVec b.toVec w.toVec := by
      simp only [orientQ]; grind
    rw [cu, Rat.one_mul] at e
    grind
  simp only [Apart, beyond, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | ((h | h) | h)
  · have := key _ _ t ht h r1 r2 r3; grind
  · have := key _ _ t ht h r1 r2 r3; grind
  · have := key _ _ t ht h r1 r2 r3; grind
  · have := key _ _ s hs h q1 q2 q3; grind
  · have := key _ _ s hs h q1 q2 q3; grind
  · have := key _ _ s hs h q1 q2 q3; grind

/-! ## Building regions triangle by triangle -/

/-- Glue a triangle to the edge from `x` to `y` with a new corner `z`. -/
theorem Region.ear {x y z : Pt} {L int : List Pt} {ts : List Tri} (h : Region (x :: y :: L) int ts)
    (hz : orient y x z = 1) (hn : z ∉ L ++ int) (ha : ∀ s, s ∈ ts → Apart s (y, x, z)) :
    Region (y :: L ++ [x, z]) int (ts ++ [(y, x, z)]) := by
  have := Region.glue (x := x) (y := y) (K := []) (L₁ := L) (L₂ := [z]) h (.tri hz)
    (fun p hp hq => by
      simp only [List.append_nil, List.mem_singleton] at hq
      exact hn (hq ▸ hp))
    (fun s hs t ht => by rw [List.mem_singleton.1 ht]; exact ha s hs)
  simpa using this

/-- Glue a triangle to the two edges `x y` and `y z`; the point `y` becomes interior. -/
theorem Region.fill {x y z : Pt} {L int : List Pt} {ts : List Tri} (h : Region (x :: y :: z :: L) int ts)
    (hz : orient z y x = 1) (ha : ∀ s, s ∈ ts → Apart s (z, y, x)) :
    Region (z :: L ++ [x]) (y :: int) (ts ++ [(z, y, x)]) := by
  have := Region.glue (x := x) (y := z) (K := [y]) (L₁ := L) (L₂ := []) h (.tri hz)
    (fun p _ hq => by simp at hq)
    (fun s hs t ht => by rw [List.mem_singleton.1 ht]; exact ha s hs)
  simpa using this

theorem Region.rotate_by : ∀ (n : Nat) {bd int : List Pt} {ts : List Tri}, Region bd int ts →
    Region (bd.drop (n % (bd.length + 1)) ++ bd.take (n % (bd.length + 1))) int ts := by
  have key : ∀ (l r : List Pt) {int : List Pt} {ts : List Tri}, Region (l ++ r) int ts → Region (r ++ l) int ts := by
    intro l
    induction l with
    | nil => intro r _ _ h; simpa using h
    | cons a l ih =>
      intro r _ _ h
      have := ih (r ++ [a]) (by simpa using h.rotate)
      simpa using this
  intro n bd _ _ h
  exact key _ _ (by rw [List.take_append_drop]; exact h)

end DiscreteGeometryConvexity
