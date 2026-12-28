import Init

namespace Pairs

/- A point names a block and a coordinate. Signed shifts are reduced at expansion. -/
abbrev Point := Nat × Int
abbrev Row := List Point
abbrev Matrix := List Row

def parity {α : Type} (f : α → Bool) (l : List α) : Bool :=
  l.foldr (fun q b => f q ^^ b) false

theorem parity_append {α : Type} (f : α → Bool) (u v : List α) :
    parity f (u ++ v) = (parity f u ^^ parity f v) := by
  induction u with
  | nil => simp [parity]
  | cons q qs ih =>
    change (f q ^^ parity f (qs ++ v)) = ((f q ^^ parity f qs) ^^ parity f v)
    rw [ih, Bool.xor_assoc]

theorem parity_perm {α : Type} (f : α → Bool) {u v : List α} (h : u.Perm v) :
    parity f u = parity f v := by
  induction h with
  | nil => rfl
  | cons q _ ih => exact congrArg (f q ^^ ·) ih
  | swap q t l =>
    change (f t ^^ (f q ^^ parity f l)) = (f q ^^ (f t ^^ parity f l))
    rw [← Bool.xor_assoc, Bool.xor_comm (f t), Bool.xor_assoc]
  | trans _ _ ih ik => exact ih.trans ik

theorem parity_map {α β : Type} (f : β → Bool) (g : α → β) (l : List α) :
    parity f (l.map g) = parity (fun q => f (g q)) l := by
  induction l with
  | nil => rfl
  | cons q _ ih => exact congrArg (f (g q) ^^ ·) ih

theorem parity_flatMap {α β : Type} (f : β → Bool) (g : α → List β) (l : List α) :
    parity f (l.flatMap g) = parity (fun q => parity f (g q)) l := by
  induction l with
  | nil => rfl
  | cons q qs ih => rw [List.flatMap_cons, parity_append, ih]; rfl

/- Toggle an unmatched occurrence. Success pairs every occurrence with an equal one. -/
def unmatched {α : Type} [BEq α] : List α → List α
  | [] => []
  | q :: qs =>
    let tail := unmatched qs
    if tail.contains q then tail.erase q else q :: tail

def paired {α : Type} [BEq α] (l : List α) : Bool := (unmatched l).isEmpty

theorem parity_unmatched {α : Type} [BEq α] [LawfulBEq α] (f : α → Bool) (l : List α) :
    parity f (unmatched l) = parity f l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    change parity f (unmatched (q :: qs)) = (f q ^^ parity f qs)
    rw [← ih, unmatched]
    dsimp only
    split
    · rename_i h
      have he := parity_perm f (List.perm_cons_erase (List.contains_iff_mem.mp h))
      change parity f (unmatched qs) = (f q ^^ parity f ((unmatched qs).erase q)) at he
      exact (congrArg (f q ^^ ·) he |>.trans (by
        rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor])).symm
    · rfl

theorem paired_zero {α : Type} [BEq α] [LawfulBEq α] (f : α → Bool) {l : List α}
    (h : paired l = true) : parity f l = false := by
  have e : unmatched l = [] := List.isEmpty_iff.mp h
  rw [← parity_unmatched f, e]
  rfl

def dot (u v : Row) : Bool := parity (fun i => parity (fun j => i == j) v) u

theorem dot_cons (q : Point) (u v : Row) :
    dot u (q :: v) = (parity (fun i => i == q) u ^^ dot u v) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    change (((i == q) ^^ parity (fun j => i == j) v) ^^ dot u (q :: v)) =
      (((i == q) ^^ parity (fun j => j == q) u) ^^ (parity (fun j => i == j) v ^^ dot u v))
    rw [ih, Bool.xor_assoc, Bool.xor_assoc, ← Bool.xor_assoc (parity _ v),
        Bool.xor_comm (parity _ v), Bool.xor_assoc (parity _ u)]

theorem dot_comm (u v : Row) : dot u v = dot v u := by
  induction u with
  | nil =>
    induction v with
    | nil => rfl
    | cons q qs ih =>
      change false = (false ^^ dot qs [])
      rw [Bool.false_xor]; exact ih
  | cons q qs ih =>
    change (parity (fun j => q == j) v ^^ dot qs v) = dot v (q :: qs)
    rw [dot_cons, ih]
    have h : (fun j => q == j) = (fun j => j == q) := by
      funext j; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
    rw [h]

def lift (p r : Int) (a : Row) : Row := a.map fun q => (q.1, (r + q.2) % p)

def offsets (p : Int) (a b : Row) : List Int :=
  a.flatMap fun i => b.flatMap fun j =>
    if i.1 == j.1 then [(j.2 - i.2) % p] else []

theorem offset_eq (p r u : Int) (i j : Point) :
    (((i.1, (r + i.2) % p) : Point) == (j.1, (u + j.2) % p)) =
    parity (fun t => t == ((r - u) % p)) (if i.1 == j.1 then [(j.2 - i.2) % p] else []) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, Prod.mk.injEq]
  by_cases h : i.1 = j.1
  · simp only [h, true_and, beq_self_eq_true, ite_true, parity, List.foldr_cons, List.foldr_nil,
      Bool.xor_false, beq_iff_eq]
    rw [@eq_comm Int ((j.2 - i.2) % p) _, Int.emod_eq_emod_iff_emod_sub_eq_zero,
        Int.emod_eq_emod_iff_emod_sub_eq_zero]
    rw [show r + i.2 - (u + j.2) = r - u - (j.2 - i.2) by omega]
  · simp [h, parity]

theorem dot_lift (p r u : Int) (a b : Row) :
    dot (lift p r a) (lift p u b) =
    parity (fun t => t == ((r - u) % p)) (offsets p a b) := by
  unfold dot lift offsets
  simp only [parity_map, parity_flatMap, offset_eq]

def partition (p : Int) (a b : Matrix) : Bool :=
  a.all fun x => b.all fun y => paired (offsets p x y)

def CSS (p : Int) (a b : Matrix) : Prop :=
  ∀ x ∈ a, ∀ y ∈ b, ∀ r u : Int, dot (lift p r x) (lift p u y) = false

theorem partition_css {p : Int} {a b : Matrix} (h : partition p a b = true) : CSS p a b := by
  intro x hx y hy r u
  rw [dot_lift]
  exact paired_zero _ (List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy)

/- Each table entry records (π j, h j). The row index on the reflected side is -u. -/
def reflect (table : Row) (q : Point) : Point :=
  let t := table[q.1]?.getD (0, 0)
  (t.1, t.2 - q.2)

def D (p : Int) (table : Row) (q : Point) : Point :=
  let t := reflect table q
  (t.1, t.2 % p)

def reflected (table : Row) (a : Matrix) : Matrix := a.map fun y => y.map (reflect table)

theorem reflection_lift (p u : Int) (table y : Row) :
    (lift p u y).map (D p table) = lift p (-u) (y.map (reflect table)) := by
  simp only [lift, List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply, D, reflect, Int.sub_emod_emod, Prod.mk.injEq, true_and]
  congr 1
  omega

theorem rectangular_pair_partition {p : Int} {table : Row} {a : Matrix}
    (h : partition p a (reflected table a) = true) :
    ∀ x ∈ a, ∀ y ∈ a, ∀ r u : Int, dot (lift p r x) ((lift p u y).map (D p table)) = false := by
  intro x hx y hy r u
  rw [reflection_lift]
  exact partition_css h x hx _ (List.mem_map.mpr ⟨y, hy, rfl⟩) r (-u)

/- D alone can fail even for a fixed-point-free column permutation. -/
theorem reflection_alone_fails :
    let table : Row := [(1, 0), (0, 0)]
    let x : Row := [(0, 0)]
    let y : Row := [(1, 0)]
    dot (lift 5 0 x) ((lift 5 0 y).map (D 5 table)) = true := by decide

def cycle (p : Int) (a : Matrix) (z : Row) : Prop :=
  ∀ x ∈ a, ∀ r : Int, dot (lift p r x) z = false

/- Concatenation is binary addition. The last rule identifies lists with
   matching coordinate parities, including reorderings and cancellations. -/
inductive Span (p : Int) (a : Matrix) : Row → Prop
  | empty : Span p a []
  | generator (x : Row) (hx : x ∈ a) (r : Int) : Span p a (lift p r x)
  | sum {u v : Row} (hu : Span p a u) (hv : Span p a v) : Span p a (u ++ v)
  | equivalent {u v : Row} (hu : Span p a u)
      (e : ∀ q, parity (fun i => i == q) u = parity (fun i => i == q) v) : Span p a v

theorem annihilate_span {p : Int} {a : Matrix} {z v : Row} (hc : cycle p a z)
    (hv : Span p a v) : dot v z = false := by
  induction hv with
  | empty => rfl
  | generator x hx r => exact hc x hx r
  | sum _ _ ih ik =>
    unfold dot at *
    rw [parity_append, ih, ik]; rfl
  | @equivalent u v _ e ih =>
    have h : ∀ w, dot u w = dot v w := by
      intro w
      induction w with
      | nil => rw [dot_comm, dot_comm v]; rfl
      | cons q qs hq => rw [dot_cons, dot_cons q v, e, hq]
    rw [← h, ih]

theorem odd_excludes_span {p : Int} {a : Matrix} {z v : Row} (hc : cycle p a z)
    (h : dot v z = true) : ¬ Span p a v := by
  intro hv
  rw [annihilate_span hc hv] at h
  contradiction

def valid (p : Int) (columns : Nat) (z : Row) : Bool :=
  z.all fun q => decide (q.1 < columns ∧ 0 ≤ q.2 ∧ q.2 < p)

theorem lift_zero {p : Int} {columns : Nat} {z : Row} (h : valid p columns z = true) :
    lift p 0 z = z := by
  unfold lift
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id z)
  intro q hq
  have hp := of_decide_eq_true (List.all_eq_true.mp h q hq)
  simp [Int.emod_eq_of_lt hp.2.1 hp.2.2]

def checkCycle (p : Int) (columns : Nat) (a : Matrix) (z : Row) : Bool :=
  valid p columns z && a.all fun x => paired (offsets p x z)

theorem checked_cycle {p : Int} {columns : Nat} {a : Matrix} {z : Row}
    (h : checkCycle p columns a z = true) : cycle p a z := by
  obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.mp h
  intro x hx r
  rw [← lift_zero hv, dot_lift]
  exact paired_zero _ (List.all_eq_true.mp hs x hx)

def logical (p : Int) (columns d : Nat) (a b : Matrix) (v : Row) : Prop :=
  valid p columns v = true ∧ v.Nodup ∧ v.length = d ∧ cycle p b v ∧ ¬ Span p a v

def checkLogical (p : Int) (columns d : Nat) (a b : Matrix) (v dual : Row) : Bool :=
  decide v.Nodup && (v.length == d) && checkCycle p columns b v &&
    checkCycle p columns a dual && dot v dual

theorem checked_logical {p : Int} {columns d : Nat} {a b : Matrix} {v dual : Row}
    (h : checkLogical p columns d a b v dual = true) : logical p columns d a b v := by
  simp only [checkLogical, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hn, hl⟩, hc⟩, hd⟩, ho⟩ := h
  exact ⟨(Bool.and_eq_true_iff.mp hc).1, of_decide_eq_true hn, beq_iff_eq.mp hl,
    checked_cycle hc, odd_excludes_span (checked_cycle hd) ho⟩

def action (table : Row) (j : Nat) := table[j]?.getD (0, 0)

def exchanges (table : Row) : Bool :=
  (List.range table.length).all fun j =>
    let t := action table j
    decide (t.1 < table.length) && (action table t.1 == (j, t.2))

theorem d_involutive {table : Row} (h : exchanges table = true) {p : Int} (q : Point)
    (hj : q.1 < table.length) (hr : 0 ≤ q.2) (hp : q.2 < p) :
    D p table (D p table q) = q := by
  have ht := List.all_eq_true.mp h q.1 (List.mem_range.mpr hj)
  have he := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ht).2
  change ((action table (action table q.1).1).1, ((action table (action table q.1).1).2 -
    ((action table q.1).2 - q.2) % p) % p) = q
  rw [he, Int.sub_emod_emod]
  have hs : ∀ a : Int, a - (a - q.2) = q.2 := by intro a; omega
  simp only [hs, Int.emod_eq_of_lt hr hp]

structure Code where
  period : Int
  table : Row
  xRows : Matrix

def Code.zRows (c : Code) : Matrix := reflected c.table c.xRows

def Code.certified (c : Code) (d : Nat) (x z : Row) : Prop :=
  0 < c.period ∧ exchanges c.table = true ∧ CSS c.period c.xRows c.zRows ∧
  logical c.period c.table.length d c.xRows c.zRows x ∧
  logical c.period c.table.length d c.zRows c.xRows z

def Code.verify (c : Code) (d : Nat) (x z dx dz : Row) : Bool :=
  decide (0 < c.period) && exchanges c.table && partition c.period c.xRows c.zRows &&
  checkLogical c.period c.table.length d c.xRows c.zRows x dx &&
  checkLogical c.period c.table.length d c.zRows c.xRows z dz

theorem Code.sound {c : Code} {d : Nat} {x z dx dz : Row}
    (h : c.verify d x z dx dz = true) : c.certified d x z := by
  simp only [verify, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hp, he⟩, hc⟩, hx⟩, hz⟩ := h
  exact ⟨of_decide_eq_true hp, he, partition_css hc, checked_logical hx, checked_logical hz⟩

/- Every shift in the two templates is a linear form in at most six integers.
   Matching coefficient vectors pairs terms before any numerical substitution. -/
abbrev Form := Int × Int × Int × Int × Int × Int
abbrev Symbolic := List (Nat × Form)

def eval (t f : Form) : Int :=
  t.1 * f.1 + t.2.1 * f.2.1 + t.2.2.1 * f.2.2.1 +
  t.2.2.2.1 * f.2.2.2.1 + t.2.2.2.2.1 * f.2.2.2.2.1 + t.2.2.2.2.2 * f.2.2.2.2.2

def minus (f g : Form) : Form :=
  (f.1 - g.1, f.2.1 - g.2.1, f.2.2.1 - g.2.2.1, f.2.2.2.1 - g.2.2.2.1,
    f.2.2.2.2.1 - g.2.2.2.2.1, f.2.2.2.2.2 - g.2.2.2.2.2)

theorem eval_minus (t f g : Form) : eval t (minus f g) = eval t f - eval t g := by
  simp only [eval, minus, Int.mul_sub]
  omega

def specialize (t : Form) (a : Symbolic) : Row := a.map fun q => (q.1, eval t q.2)

def symbolicReflect (table : Symbolic) (a : Symbolic) : Symbolic :=
  a.map fun q =>
    let e := table[q.1]?.getD (0, 0, 0, 0, 0, 0, 0)
    (e.1, minus e.2 q.2)

theorem specialize_reflect (t : Form) (table a : Symbolic) :
    (specialize t a).map (reflect (specialize t table)) =
      specialize t (symbolicReflect table a) := by
  unfold specialize symbolicReflect
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply, reflect, List.getElem?_map, eval_minus]
  cases table[q.1]? <;> simp [eval]

def symbolicOffsets (a b : Symbolic) : List Form :=
  a.flatMap fun i => b.flatMap fun j =>
    if i.1 == j.1 then [minus j.2 i.2] else []

theorem specialize_offsets (p : Int) (t : Form) (a b : Symbolic) :
    offsets p (specialize t a) (specialize t b) =
      (symbolicOffsets a b).map (fun f => eval t f % p) := by
  simp only [offsets, specialize, symbolicOffsets, List.flatMap_map, List.map_flatMap,
    apply_ite (List.map _), List.map_cons, List.map_nil, eval_minus]

def symbolicPartition (a b : List Symbolic) : Bool :=
  a.all fun x => b.all fun y => paired (symbolicOffsets x y)

theorem symbolic_css (p : Int) (t : Form) {a b : List Symbolic}
    (h : symbolicPartition a b = true) :
    CSS p (a.map (specialize t)) (b.map (specialize t)) := by
  intro x hx y hy r u
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  rw [dot_lift, specialize_offsets, parity_map]
  exact paired_zero _ (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj)

structure Template where
  table : Symbolic
  rows : List Symbolic

def Template.instantiate (s : Template) (p : Int) (t : Form) : Code :=
  ⟨p, specialize t s.table, s.rows.map (specialize t)⟩

theorem Template.css (s : Template)
    (h : symbolicPartition s.rows (s.rows.map (symbolicReflect s.table)) = true)
    (p : Int) (t : Form) :
    CSS p (s.instantiate p t).xRows (s.instantiate p t).zRows := by
  have hc := symbolic_css p t h
  simp only [Code.zRows, reflected, instantiate, List.map_map, Function.comp_def,
    specialize_reflect] at hc ⊢
  exact hc

/- Normalizing a sparse vector removes all pairs without changing any parity. -/
theorem unmatched_properties (v : Row) :
    (unmatched v).Nodup ∧ (unmatched v).length ≤ v.length ∧ unmatched v ⊆ v := by
  induction v with
  | nil => simp [unmatched]
  | cons q qs ih =>
    obtain ⟨hn, hl, hs⟩ := ih
    rw [unmatched]
    dsimp only
    split
    · exact ⟨List.Nodup.erase _ hn,
        Nat.le_succ_of_le (Nat.le_trans List.length_erase_le hl),
        fun _ h => List.mem_cons_of_mem _ (hs (List.erase_subset h))⟩
    · rename_i h
      exact ⟨List.nodup_cons.mpr ⟨fun hm => h (List.contains_iff_mem.mpr hm), hn⟩,
        Nat.succ_le_succ hl, List.cons_subset_cons _ hs⟩

theorem point_parity (q : Point) (v : Row) (h : v.Nodup) :
    parity (fun i => i == q) v = true ↔ q ∈ v := by
  induction v with
  | nil => simp [parity]
  | cons a v ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp h
    change ((a == q) ^^ parity (fun i => i == q) v) = true ↔ _
    by_cases e : a = q
    · subst a
      have hz : parity (fun i => i == q) v = false := by
        exact Bool.eq_false_iff.mpr (fun hh => ha ((ih hn).mp hh))
      simp [hz]
    · have he : (a == q) = false := Bool.eq_false_iff.mpr (fun h => e (beq_iff_eq.mp h))
      rw [he, Bool.false_xor, ih hn, List.mem_cons, or_iff_right (Ne.symm e)]

theorem parity_ext {u v : Row} (f : Point → Bool)
    (e : ∀ q, parity (fun i => i == q) u = parity (fun i => i == q) v) :
    parity f u = parity f v := by
  have h : unmatched (u ++ v) = [] := by
    have empty : ∀ q, q ∉ unmatched (u ++ v) := by
      intro q hq
      have he := (point_parity q _ (unmatched_properties (u ++ v)).1).mpr hq
      rw [parity_unmatched, parity_append, e q, Bool.xor_self] at he
      contradiction
    exact List.eq_nil_iff_forall_not_mem.mpr empty
  have hh := parity_unmatched f (u ++ v)
  rw [h, parity_append] at hh
  change false = (parity f u ^^ parity f v) at hh
  cases h₁ : parity f u <;> cases h₂ : parity f v <;> simp_all

def projects (blocks : List Nat) (q : Point) : Bool := blocks.contains q.1

theorem projection_annihilates {blocks : List Nat} {p : Int} {a : Matrix} {v : Row}
    (hp : ∀ x ∈ a, parity (projects blocks) x = false)
    (h : Span p a v) : parity (projects blocks) v = false := by
  induction h with
  | empty => rfl
  | generator x hx r =>
    rw [lift, parity_map]
    exact hp x hx
  | sum _ _ ih ik => rw [parity_append, ih, ik]; rfl
  | equivalent _ e ih => rw [← parity_ext _ e, ih]

def sProject (blocks : List Nat) (q : Nat × Form) : Bool := blocks.contains q.1

theorem specialization_projection (blocks : List Nat) (t : Form) (v : Symbolic) :
    parity (projects blocks) (specialize t v) = parity (sProject blocks) v := by
  rw [specialize, parity_map]; rfl

def support (p : Int) (t : Form) (v : Symbolic) : Row :=
  unmatched (lift p 0 (specialize t v))

theorem logical_cap (a b : List Symbolic) (v : Symbolic) (blocks : List Nat) (columns : Nat)
    (hv : v.all (fun q => q.1 < columns) = true)
    (hpair : symbolicPartition a [v] = true)
    (hz : b.all (fun x => !(parity (sProject blocks) x)) = true)
    (hodd : parity (sProject blocks) v = true)
    (p : Int) (hp : 0 < p) (t : Form) :
    let z := support p t v
    z.length ≤ v.length ∧
      logical p columns z.length (b.map (specialize t)) (a.map (specialize t)) z := by
  intro z
  obtain ⟨hn, hl, hs⟩ := unmatched_properties (lift p 0 (specialize t v))
  rw [lift, specialize, List.length_map, List.length_map] at hl
  refine ⟨hl, ?_, hn, rfl, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro q hq
    have h := hs hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    apply decide_eq_true
    exact ⟨of_decide_eq_true (List.all_eq_true.mp hv j hj),
      Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hp⟩
  · intro x hx r
    have hc := symbolic_css p t hpair x hx (specialize t v) (by simp) r 0
    unfold z support
    rw [dot_comm, dot, parity_unmatched]
    exact (dot_comm _ _).trans hc
  · intro hspan
    have hproj : ∀ x ∈ b.map (specialize t), parity (projects blocks) x = false := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      rw [specialization_projection]
      simpa only [Bool.not_eq_true'] using List.all_eq_true.mp hz j hj
    have he := projection_annihilates hproj hspan
    rw [(show z = unmatched (lift p 0 (specialize t v)) from rfl),
        parity_unmatched, lift, parity_map] at he
    change parity (projects blocks) (specialize t v) = false at he
    rw [specialization_projection, hodd] at he
    contradiction

def Template.dual (s : Template) : List Symbolic := s.rows.map (symbolicReflect s.table)

theorem Template.zRows (s : Template) (p : Int) (t : Form) :
    (s.instantiate p t).zRows = s.dual.map (specialize t) := by
  simp only [dual, Code.zRows, reflected, instantiate, List.map_map, Function.comp_def,
    specialize_reflect]

def six : Template := ⟨
  [(9, (0, 0, 0, 0, 0, 0)), (10, (0, 0, 0, 0, 0, 0)), (11, (0, 0, 0, 0, 0, 0)), (12, (0, 0, 0, 0, 0, 0)), (13, (0, 0, 0, 0, 0, 0)), (14, (0, 0, 0, 0, 0, 0)), (15, (0, 0, 0, 0, 0, 0)), (16, (0, 0, 0, 0, 0, 0)), (17, (0, 0, 0, 0, 0, 0)), (0, (0, 0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 0, 0)), (2, (0, 0, 0, 0, 0, 0)), (3, (0, 0, 0, 0, 0, 0)), (4, (0, 0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 0, 0)), (8, (0, 0, 0, 0, 0, 0))],
  [[(0, (0, 0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 0, 0)), (8, (0, 0, 0, 0, 0, 0)), (10, (0, 0, 0, 0, 0, 0)), (17, (0, 0, -2, 0, 0, 0))],
   [(4, (0, 0, 0, 0, 0, 0)), (8, (0, 0, 0, 0, 0, 0)), (9, (0, 0, -2, 0, 0, 0)), (13, (-1, 0, -1, 0, 0, 0)), (16, (0, 0, -1, 0, 0, 0)), (17, (0, 0, -1, 0, 0, 0))],
   [(2, (0, 0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 0, 0)), (10, (0, 0, 0, 1, 0, 0)), (11, (0, 1, -2, 0, 0, 0)), (14, (-1, 1, -3, 0, 0, 0))],
   [(2, (0, 0, 0, 0, 0, 0)), (4, (1, 0, 0, 0, 0, 0)), (5, (1, 0, 1, 0, 0, 0)), (7, (0, 0, 0, 0, 0, 0)), (9, (1, 0, 0, 1, 0, 0)), (16, (1, 0, 0, 1, 0, 0))],
   [(3, (0, 0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 0, 0)), (8, (0, 0, 2, 0, 0, 0)), (13, (0, 0, 1, 0, 0, 0)), (14, (0, 0, 0, 0, 0, 0)), (15, (0, 0, 0, 0, 0, 0))],
   [(0, (0, 0, 0, 0, 0, 0)), (1, (1, 0, 0, 0, 0, 0)), (2, (1, -1, 2, 0, 0, 0)), (4, (1, 0, -1, 0, 0, 0)), (11, (1, 0, 0, 1, 0, 0)), (15, (1, 0, 0, 0, 0, 0))],
   [(3, (0, 0, 0, 0, 0, 0)), (10, (0, 0, 2, 0, 0, 0)), (11, (0, 1, 0, 0, 0, 0)), (12, (0, 1, 0, 0, 0, 0)), (15, (0, 1, 0, 0, 0, 0)), (16, (0, 1, 0, 0, 0, 0))],
   [(1, (0, 0, 0, 0, 0, 0)), (3, (0, 0, 1, 0, 0, 0)), (7, (0, 0, 1, 0, 0, 0)), (12, (0, 0, 2, 0, 0, 0)), (14, (0, 0, 0, 1, 0, 0)), (17, (0, 0, 0, 0, 0, 0))]]⟩

def eight : Template := ⟨
  [(7, (0, 0, 0, 0, 0, 0)), (2, (1, -1, 0, 0, 1, 0)), (1, (1, -1, 0, 0, 1, 0)), (4, (0, 0, 1, -1, 0, 1)), (3, (0, 0, 1, -1, 0, 1)), (6, (1, -1, 1, -1, 1, 1)), (5, (1, -1, 1, -1, 1, 1)), (0, (0, 0, 0, 0, 0, 0))],
  [[(0, (0, 0, 0, 0, 0, 0)), (1, (0, 0, 0, 0, 0, 0)), (2, (0, 0, 0, 0, 0, 0)), (3, (0, 0, 0, 0, 0, 0)), (4, (0, 0, 0, 0, 0, 0)), (5, (0, 0, 0, 0, 0, 0)), (6, (0, 0, 0, 0, 0, 0)), (7, (0, 0, 0, 0, 0, 0))],
   [(0, (0, 0, 0, 0, 0, 0)), (1, (0, -1, 0, 0, 1, 0)), (2, (1, -1, 0, 0, 1, 0)), (3, (0, -1, 1, -1, 0, 1)), (4, (0, 0, 0, -1, 0, 1)), (5, (0, -1, 1, -1, 1, 1)), (6, (1, -1, 0, -1, 1, 1)), (7, (0, -1, 0, 0, 0, 0))],
   [(0, (0, 0, 0, 0, 0, 0)), (1, (1, -1, 0, -1, 1, 0)), (2, (1, -1, 0, 0, 0, 0)), (3, (0, 0, 1, -1, 0, 0)), (4, (0, 0, 1, -1, 0, 1)), (5, (1, -1, 1, -1, 1, 0)), (6, (1, -1, 1, -1, 0, 1)), (7, (0, 0, 0, -1, 0, 0))]]⟩

def sixBound : Symbolic :=
  [(0, (-2, 0, 0, -1, 0, 0)), (0, (-2, 0, 2, 0, 0, 0)), (0, (-2, 0, 2, -1, 0, 0)), (0, (-2, 0, 1, -1, 0, 0)), (1, (-1, 0, 0, -1, 0, 0)), (1, (-2, 0, 1, -1, 0, 0)), (1, (-1, 0, 1, -1, 0, 0)), (4, (-2, 0, 0, -1, 0, 0)), (4, (-1, 0, 1, -1, 0, 0)), (7, (-2, 0, 0, -1, 0, 0)), (7, (-2, 0, 2, -1, 0, 0)), (7, (-1, 0, 2, -1, 0, 0)), (9, (-1, 0, 0, 0, 0, 0)), (9, (-2, 0, 0, 0, 0, 0)), (9, (-1, 0, 1, 0, 0, 0)), (9, (0, 0, 2, 0, 0, 0)), (17, (-2, 0, -1, -1, 0, 0)), (17, (-1, 0, 0, -1, 0, 0)), (13, (-1, 0, 3, 0, 0, 0)), (13, (-2, 0, 1, 0, 0, 0)), (8, (-2, 0, 2, 0, 0, 0)), (15, (-1, 0, 2, 0, 0, 0)), (16, (-1, 0, 2, 0, 0, 0))]

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem six_css (p : Int) (t : Form) :
    CSS p (six.instantiate p t).xRows (six.instantiate p t).zRows :=
  Template.css six (by decide +kernel) p t

theorem eight_css (p : Int) (t : Form) :
    CSS p (eight.instantiate p t).xRows (eight.instantiate p t).zRows :=
  Template.css eight (by decide +kernel) p t

/- At any positive period, either support can shrink through coincident
   terms. Odd block parity keeps both classes nonzero after cancellation. -/
theorem six_wall (p : Int) (hp : 0 < p) (t : Form) :
    let c := six.instantiate p t
    let z := support p t sixBound
    let x := support p t (symbolicReflect six.table sixBound)
    x.length ≤ 23 ∧ logical p 18 x.length c.xRows c.zRows x ∧
    z.length ≤ 23 ∧ logical p 18 z.length c.zRows c.xRows z := by
  intro c z x
  have hz := logical_cap six.rows six.dual sixBound [1,2,9] 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp t
  have hx := logical_cap six.dual six.rows (symbolicReflect six.table sixBound) [10,11,0] 18
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) p hp t
  unfold c
  rw [Template.zRows]
  exact ⟨hx.1, hx.2, hz⟩

#print axioms rectangular_pair_partition
#print axioms six_css
#print axioms eight_css
#print axioms six_wall
#print axioms d_involutive

end Pairs
