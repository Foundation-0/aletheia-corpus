import UniversalDet.SearchCoverage
import UniversalDet.SearchRank

/-!
# Complementing tree pairs in separate scopes

Ground correctness and closure under unions are required only on internal
streams. The ground rank of the synchronized product prevents collisions
even on new plays. In a further extension we use only name truth and the
ordinary rank dichotomy for sections.
-/
namespace UniversalDet.Search

universe u v
variable {X : Type u} {U : Type v}
variable {T : Tables X U} {e : Stage X U → ℕ → U}

def pair (T : Tables X U) (e : Stage X U → ℕ → U) : PairTrees X (Letter U) (Letter U) :=
  ⟨searchTree T e true,searchTree T e false⟩

def CorrectIn (T : Tables X U) (A : Set (Play X)) (I : Play X → Prop)
    (Q : Play U → Prop) (L : Set U) :=
  ∀ r τ s x p, I x → Q p → Local T L r τ s x p → (x ∈ A ↔ s = true)

/-- The hypotheses on the ground schedule. The scopes I,H,Q and J refer respectively
to letters, triples, conditions, and sequences of sets. The first three fields are
pointwise statements on finite histories. -/
structure Scoped (T : Tables X U) (e : Stage X U → ℕ → U) (C : Set (Set U))
    (I : Play X → Prop) (H : Play (Letter U) → Prop) (Q : Play U → Prop)
    (J : (ℕ → Set U) → Prop) : Prop where
  member : ∀ t, Set.range (e t) ∈ C
  extends_old : ∀ t a, Set.range (e t) ⊆ Set.range (e (t ++ [a]))
  includes : ∀ t a,
    let L := Set.range (e (t ++ [a]))
    T.code a.1 ∈ L ∧ a.2.1 ∈ L ∧ a.2.2.1 ∈ L ∧ a.2.2.2 ∈ L
  condition_scope : ∀ w, H w → Q (fun n => (w n).2.2)
  chain_scope : ∀ x w, I x → H w → J (scheduled e x w)
  closed : ∀ L : ℕ → Set U, J L → (∀ n, L n ∈ C) →
    (∀ n, L n ⊆ L (n+1)) → (⋃ n, L n) ∈ C

/-- When the ambient universe supplies all paths there is no extra closure premise. -/
theorem Schedule.scoped {C : Club U} (a : Schedule T C) :
    Scoped T a.list C.carrier (fun _ => True) (fun _ => True)
      (fun _ => True) (fun _ => True) :=
  ⟨a.member,a.extends_old,a.includes,fun _ _ => trivial,fun _ _ _ _ => trivial,
    fun L _ => C.closed L⟩

variable {I : Play X → Prop} {H : Play (Letter U) → Prop}
variable {Q : Play U → Prop} {J : (ℕ → Set U) → Prop} {C : Set (Set U)}
variable {A : Set (Play X)}

/-- From individual name decisions and ranks of sections obtain joint coverage.
Only the fixed scheduling function occurs, with no reference to the club. -/
theorem cover_scoped (L : Laws T) {x : Play X} (N : Named T x)
    (rank : ∀ s, PathOrRank (sectionAt (searchTree T e s) x) H) :
    ∃ s, Projects (searchTree T e s) H x := by
  obtain ⟨s,w,b⟩ := cover L e N
  exact ⟨s,project_of_external_branch (rank s) b⟩

theorem Scoped.sound (a : Scoped T e C I H Q J) (good : ∀ Z ∈ C, CorrectIn T A I Q Z)
    {x : Play X} (hx : I x) {s : Bool} (proj : Projects (searchTree T e s) H x) :
    x ∈ A ↔ s = true := by
  obtain ⟨w,hw,hb⟩ := proj
  have ok : (⋃ n, scheduled e x w n) ∈ C := by
    refine a.closed _ (a.chain_scope x w hx hw) (fun n => a.member _) ?_
    intro n
    unfold scheduled
    rw [prefix_succ]
    exact a.extends_old _ _
  exact good _ ok _ _ _ _ _ hx (a.condition_scope w hw) (local_at_union e a.includes hb)

/-- Ground projections on precisely the plays and witnesses of the ground.
For the ground name argument it suffices to use the trivial forcing. -/
theorem represents (a : Scoped T e C I H Q J) (good : ∀ Z ∈ C, CorrectIn T A I Q Z)
    (L : Laws T) (name : ∀ x, I x → Nonempty (Named T x))
    (rank : ∀ x, I x → ∀ s, PathOrRank (sectionAt (searchTree T e s) x) H) :
    (pair T e).Represents I H H (fun x => x ∈ A) := by
  intro x hx
  obtain ⟨s,p⟩ := cover_scoped L (name x hx).some (rank x hx)
  have hp := a.sound good hx p
  exact ⟨⟨fun h => (a.sound good hx (s := true) h).mpr rfl,fun h => by
      rw [hp.mp h] at p
      exact p⟩,
    ⟨fun h ha => Bool.false_ne_true ((a.sound good hx (s := false) h).mp ha),fun h => by
      cases s with
      | false => exact p
      | true => exact (h (hp.mpr rfl)).elim⟩⟩

theorem covers (L : Laws T) (barrier : Ranked (synchronized (pair T e)))
    (name : ∀ x, I x → Nonempty (Named T x))
    (rank : ∀ x, I x → ∀ s, PathOrRank (sectionAt (searchTree T e s) x) H) :
    (pair T e).Covers I H H := by
  intro x hx
  refine ⟨fun p n => no_simultaneous barrier p n, fun absent => ?_⟩
  obtain ⟨s,p⟩ := cover_scoped L (name x hx).some (rank x hx)
  cases s with
  | true => exact p
  | false => exact (absent p).elim

/-- One fixed pair at every listed extension. Ground and extension scopes of
inputs and witnesses vary independently. -/
theorem absolute_pair {ι : Type*} (a : Scoped T e C I H Q J)
    (good : ∀ Z ∈ C, CorrectIn T A I Q Z) (L : Laws T)
    (name : ∀ x, I x → Nonempty (Named T x))
    (rank : ∀ x, I x → ∀ s, PathOrRank (sectionAt (searchTree T e s) x) H)
    (sync : PathOrRank (synchronized (pair T e)) (tripleScope I H H))
    (I' : ι → Play X → Prop) (H' : ι → Play (Letter U) → Prop)
    (name' : ∀ i x, I' i x → Nonempty (Named T x))
    (rank' : ∀ i x, I' i x → ∀ s, PathOrRank (sectionAt (searchTree T e s) x) (H' i)) :
    (pair T e).Represents I H H (fun x => x ∈ A) ∧
      ∀ i, (pair T e).Covers (I' i) (H' i) (H' i) := by
  have ground := represents a good L name rank
  have r := synchronized_rank ground sync
  exact ⟨ground,fun i => covers L r (name' i) (rank' i)⟩

end UniversalDet.Search
