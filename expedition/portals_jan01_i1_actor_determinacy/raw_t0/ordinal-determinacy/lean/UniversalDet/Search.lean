import UniversalDet.Trees
import Mathlib.Data.Set.Countable

/-!
# Trees for small forcing names

Use the fixed ground tables on the support containing all the small orders, their dense
subsets, names and letters. For finite histories choose countable sets in the correctness
club, increasing along extensions. A condition at round n meets the first n+1 open
dense requirements from each of the first n+1 scheduled sets. No test on an infinite
new hull is built into either tree.
-/

namespace UniversalDet.Search

open Descriptive
universe u v

/-- All entries are sets in the ground. A test on an order, name, condition and
sign means that the condition forces the name to be a play of that sign. -/
structure Tables (X : Type u) (U : Type v) where
  code : X → U
  valid : U → U → Prop
  condition : U → U → Prop
  below : U → U → U → Prop
  denseOpen : U → U → Prop
  hits : U → U → Prop
  verdict : U → U → U → Bool → Prop
  reads : U → U → U → ℕ → X → Prop

/-- Countable subsets, cofinal under inclusion and closed under increasing ω-unions. -/
structure Club (U : Type v) where
  carrier : Set (Set U)
  small : ∀ L ∈ carrier, L.Countable
  cofinal : ∀ S : Set U, S.Countable → ∃ L ∈ carrier, S ⊆ L
  closed : ∀ L : ℕ → Set U, (∀ n, L n ∈ carrier) →
    (∀ n, L n ⊆ L (n+1)) → (⋃ n, L n) ∈ carrier

/-- The witness coordinates specify an order, a name and a condition. -/
abbrev Letter (U : Type v) := U × U × U
abbrev Entry (X : Type u) (U : Type v) := X × Letter U
abbrev Stage (X : Type u) (U : Type v) := List (Entry X U)

variable {X : Type u} {U : Type v}

theorem prefix_succ {A : Type*} (a : Play A) (n : ℕ) :
    prefixAt a (n+1) = prefixAt a n ++ [a n] := by
  unfold prefixAt
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

theorem prefix_length {A : Type*} (a : Play A) (n : ℕ) :
    (prefixAt a n).length = n := by simp [prefixAt]

theorem prefix_take {A : Type*} (a : Play A) {m n : ℕ} (h : m ≤ n) :
    (prefixAt a n).take m = prefixAt a m := by
  induction n, h using Nat.le_induction with
  | base => exact List.take_of_length_le (by rw [prefix_length])
  | succ n h ih =>
    rw [prefix_succ, List.take_append_of_le_length (by rwa [prefix_length]), ih]

theorem prefix_mem {A : Type*} (a : Play A) {m n : ℕ} (h : m < n) :
    a m ∈ prefixAt a n := by
  rw [prefixAt, List.mem_ofFn]
  exact ⟨⟨m,h⟩, rfl⟩

variable (T : Tables X U)

/-- The pointwise table test for a forcing name relative to the indicated trace. -/
structure Local (L : Set U) (r τ : U) (s : Bool) (x : Play X) (p : Play U) : Prop where
  order_mem : r ∈ L
  name_mem : τ ∈ L
  valid : T.valid r τ
  cond : ∀ n, T.condition r (p n)
  cond_mem : ∀ n, p n ∈ L
  input_mem : ∀ n, T.code (x n) ∈ L
  descending : ∀ i n, i < n → T.below r (p n) (p i)
  meet : ∀ D ∈ L, T.denseOpen r D → ∃ n, T.hits D (p n)
  verdict : T.verdict r τ (p 0) s
  reads : ∀ n, T.reads r τ (p n) n (x n)

/-- A local assertion for the stationary tower argument. -/
def Correct (A : Set (Play X)) (L : Set U) : Prop :=
  ∀ r τ s x p, Local T L r τ s x p → (x ∈ A ↔ s = true)

/-- The scheduled sets are enumerated by ground functions. -/
structure Schedule (C : Club U) where
  list : Stage X U → ℕ → U
  member : ∀ t, Set.range (list t) ∈ C.carrier
  extends_old : ∀ t a, Set.range (list t) ⊆ Set.range (list (t ++ [a]))
  includes : ∀ t a,
    let L := Set.range (list (t ++ [a]))
    T.code a.1 ∈ L ∧ a.2.1 ∈ L ∧ a.2.2.1 ∈ L ∧ a.2.2.2 ∈ L

namespace Club
variable (C : Club U)

private noncomputable def enlarge (u : U) (S : Set U) (hc : S.Countable) :
    {L : Set U // L ∈ C.carrier ∧ L.Nonempty ∧ S ⊆ L} := by
  let e := C.cofinal (insert u S) (hc.insert u)
  let L := e.choose
  have hL := e.choose_spec.1
  have hin := e.choose_spec.2
  exact ⟨L,hL,⟨u,hin (by simp)⟩,fun _ h => hin (Set.mem_insert_of_mem _ h)⟩

/-- Read the input in reverse order to implement recursion by appending one pair. -/
private noncomputable def byLast (u : U) :
    Stage X U → {L : Set U // L ∈ C.carrier ∧ L.Nonempty}
  | [] =>
    let L := C.enlarge u ∅ Set.countable_empty
    ⟨L.val,L.property.1,L.property.2.1⟩
  | a :: t =>
    let L := byLast u t
    let S := insert (T.code a.1) (insert a.2.1 (insert a.2.2.1 (insert a.2.2.2 L.val)))
    let d := C.enlarge u S ((((C.small L.val L.property.1).insert _).insert _).insert _ |>.insert _)
    ⟨d.val,d.property.1,d.property.2.1⟩

private theorem grow (u : U) (a : Entry X U) (t : Stage X U) :
    insert (T.code a.1) (insert a.2.1 (insert a.2.2.1
      (insert a.2.2.2 (C.byLast T u t).val))) ⊆ (C.byLast T u (a :: t)).val := by
  rw [byLast]
  let L := C.byLast T u t
  exact (C.enlarge u _ ((((C.small L.val L.property.1).insert a.2.2.2).insert a.2.2.1).insert a.2.1 |>.insert (T.code a.1))).property.2.2

/-- Every such club admits the required finite-history schedule. -/
noncomputable def schedule (u : U) : Schedule T C := by
  let L := fun t : Stage X U => C.byLast T u t.reverse
  have he (t) := (C.small (L t).val (L t).property.1).exists_eq_range (L t).property.2
  let e := fun t => (he t).choose
  have hr (t) : Set.range (e t) = (C.byLast T u t.reverse).val := (he t).choose_spec.symm
  refine ⟨e, fun t => ?_, fun t a => ?_, fun t a => ?_⟩
  · rw [hr]
    exact (L t).property.1
  · rw [hr,hr,List.reverse_append,List.reverse_singleton,List.singleton_append]
    exact fun _ h => C.grow T u a t.reverse (by simp [h])
  · simp only [hr, List.reverse_append, List.reverse_singleton, List.singleton_append]
    exact ⟨C.grow T u a t.reverse (by simp), C.grow T u a t.reverse (by simp),
      C.grow T u a t.reverse (by simp), C.grow T u a t.reverse (by simp)⟩
end Club

/-- Every test uses a single finite stem, an additional entry, and the fixed table
and enumeration function. In particular it uses no predicate on countably many data. -/
structure Check (e : Stage X U → ℕ → U) (s : Bool) (t : Stage X U) (a : Entry X U) : Prop where
  valid : T.valid a.2.1 a.2.2.1
  cond : T.condition a.2.1 a.2.2.2
  follows : ∀ b ∈ t, a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ T.below a.2.1 a.2.2.2 b.2.2.2
  meets : ∀ i ≤ t.length, ∀ k ≤ t.length, T.denseOpen a.2.1 (e (t.take i) k) →
    T.hits (e (t.take i) k) a.2.2.2
  verdict : T.verdict a.2.1 a.2.2.1 a.2.2.2 s
  reads : T.reads a.2.1 a.2.2.1 a.2.2.2 t.length a.1

/-- One tree for each sign. The enumeration is a parameter in its own right, so
using the tree in an extension requires no club-closure assertion there. -/
def searchTree (e : Stage X U → ℕ → U) (s : Bool) : tree (X × Letter U) :=
  ⟨{l | ∀ t a, t ++ [a] <+: l → Check T e s t a}, by
    intro l b h t a ht
    exact h t a (ht.trans (l.prefix_append [b]))⟩

theorem branch_iff (e : Stage X U → ℕ → U) (s : Bool) (x : Play X) (w : Play (Letter U)) :
    Branch (searchTree T e s) x w ↔
    ∀ n, Check T e s (prefixAt (fun i => (x i,w i)) n) (x n,w n) := by
  let f := fun i => (x i, w i)
  constructor
  · intro h n
    exact h (n+1) _ _ (by rw [prefix_succ])
  · intro h n t a ht
    change t ++ [a] <+: prefixAt f n at ht
    have hl := ht.length_le
    rw [List.length_append,List.length_singleton,prefix_length] at hl
    have hh := List.prefix_iff_eq_take.mp ht
    rw [List.length_append,List.length_singleton,prefix_take f hl,prefix_succ] at hh
    obtain ⟨h1,h2⟩ := List.append_inj hh (by rw [prefix_length])
    have ha : a = f t.length := List.singleton_inj.mp h2
    have hh' : Check T e s (prefixAt f t.length) (f t.length) := h t.length
    rw [← h1, ← ha] at hh'
    exact hh'

variable {T} {C : Club U}

/-- Traces of schedules are defined on arbitrary streams, including external ones. -/
def scheduled (e : Stage X U → ℕ → U) (x : Play X) (w : Play (Letter U)) (n : ℕ) : Set U :=
  Set.range (e (prefixAt (fun i => (x i,w i)) n))

/-- The pointwise reconstruction needs only this finite-history property.
The union below is not required to lie in a club in the outer universe. -/
theorem local_at_union (e : Stage X U → ℕ → U)
    (inc_entry : ∀ t a,
      let L := Set.range (e (t ++ [a]))
      T.code a.1 ∈ L ∧ a.2.1 ∈ L ∧ a.2.2.1 ∈ L ∧ a.2.2.2 ∈ L)
    {s : Bool} {x : Play X} {w : Play (Letter U)} (hb : Branch (searchTree T e s) x w) :
    Local T (⋃ n, scheduled e x w n) (w 0).1 (w 0).2.1 s x (fun n => (w n).2.2) := by
  let f := fun i => (x i,w i)
  let L := fun n => Set.range (e (prefixAt f n))
  have test (n : ℕ) : Check T e s (prefixAt f n) (x n,w n) :=
    (branch_iff T e s x w).mp hb n
  have inc (n) : T.code (x n) ∈ ⋃ i, L i ∧ (w n).1 ∈ ⋃ i, L i ∧
      (w n).2.1 ∈ ⋃ i, L i ∧ (w n).2.2 ∈ ⋃ i, L i := by
    have h := inc_entry (prefixAt f n) (f n)
    simp only [←prefix_succ] at h
    exact ⟨Set.mem_iUnion.mpr ⟨n+1,h.1⟩,Set.mem_iUnion.mpr ⟨n+1,h.2.1⟩,
      Set.mem_iUnion.mpr ⟨n+1,h.2.2.1⟩,Set.mem_iUnion.mpr ⟨n+1,h.2.2.2⟩⟩
  have eq (n) : (w n).1 = (w 0).1 ∧ (w n).2.1 = (w 0).2.1 := by
    cases n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n =>
      have m := (test (n+1)).follows _ (prefix_mem f (Nat.zero_lt_succ n))
      exact ⟨m.1,m.2.1⟩
  refine ⟨(inc 0).2.1, (inc 0).2.2.1,
    (test 0).valid, ?_, fun n => (inc n).2.2.2, fun n => (inc n).1, ?_, ?_, (test 0).verdict, ?_⟩
  · intro n
    rw [← (eq n).1]
    exact (test n).cond
  · intro i n h
    rw [← (eq n).1]
    exact ((test n).follows _ (prefix_mem f h)).2.2
  · intro D hd hD
    obtain ⟨i,k,rfl⟩ := Set.mem_iUnion.mp hd
    let n := max i k
    have hi := le_max_left i k
    have hk := le_max_right i k
    have h := (test n).meets i (by rwa [prefix_length]) k (by rwa [prefix_length])
    change T.denseOpen (w n).1 _ → T.hits _ (w n).2.2 at h
    rw [prefix_take f hi,(eq n).1] at h
    exact ⟨n,h hD⟩
  · intro n
    rw [←(eq n).1,←(eq n).2]
    have m := (test n).reads
    rw [prefix_length] at m
    exact m

/-- Reconstruct a member of the ground club and its sequence of decisions. -/
theorem Schedule.local_of_branch (e : Schedule T C) {s : Bool} {x : Play X} {w : Play (Letter U)}
    (hb : Branch (searchTree T e.list s) x w) :
    ∃ L ∈ C.carrier, Local T L (w 0).1 (w 0).2.1 s x (fun n => (w n).2.2) := by
  refine ⟨_, C.closed (scheduled e.list x w) (fun n => e.member _) ?_,
    local_at_union e.list e.includes hb⟩
  intro n
  unfold scheduled
  rw [prefix_succ]
  exact e.extends_old _ _

theorem Schedule.sound (e : Schedule T C) {A : Set (Play X)}
    (hc : ∀ L ∈ C.carrier, Correct T A L) {s : Bool} {x : Play X} {w : Play (Letter U)}
    (hb : Branch (searchTree T e.list s) x w) : x ∈ A ↔ s = true := by
  obtain ⟨L,hL,h⟩ := e.local_of_branch hb
  exact hc L hL _ _ _ _ _ h

end UniversalDet.Search
