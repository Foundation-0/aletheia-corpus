import ExteriorHigh.FlowExclude
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}


theorem current_append {X P : Z} (s : Letter P) (f : Letter P → Letter X → Letter P)
    (l : List (Letter X)) (y : Letter X) :
    Machine.current s f (l ++ [y]) = f (Machine.current s f l) y := by
  have e : ∀ i ≤ l.length, Machine.run s f (l ++ [y]) i = Machine.run s f l i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i a =>
      rw [Machine.run,Machine.run,dite_eq_left (show i < l.length from hi),dite_eq_left (by simp; omega),
        List.getElem_append_left hi,a (by omega)]
  unfold Machine.current
  rw [List.length_append,List.length_singleton,Machine.run,dite_eq_left (by simp),
    List.getElem_append_right le_rfl,e _ le_rfl]
  simp

structure Walk (M P X : Z) (s : Frame) where
  base : Base M P
  letter : X ∈ P
  c : List (Letter X) → State
  start : c [] = init s
  length : ∀ l, (c l).n = l.length
  sound : ∀ l, Sound M P X (c l)
  log : ∃ S ∈ M, ∀ l z, pair (posZ l) z ∈ S ↔ (c l).pack = z
  t : List (Letter X) → Letter X → Round
  next : ∀ l y, ∃ q b, Advance M P X (c l) (t l y) y.val q b ∧
    c (l ++ [y]) = (c l).append (t l y) y.val q b
  play : ∀ x : Play (Letter X), playZ x ∈ M →
    ∃ r : Play (Letter P), playZ r ∈ M ∧ ∀ n, (r n).val = (c (prefixAt x n)).pack

theorem walk {s : Frame} (d : Base M P) (u : On M P X 0 s) :
    Nonempty (Walk M P X s) := by
  obtain ⟨w,z⟩ := fresh d u
  have xp := d.inner.1.trans _ u.ready.world.mem u.visible
  obtain ⟨b,h⟩ := tables d xp
  let step : Letter P → Letter X → Letter P :=
    fun r y => ⟨_,b.maps _ (d.inner.1.ordered r.property (d.inner.1.trans _ xp y.property))⟩
  have tab : Machine.Table (graphOn P b.run) step := by
    intro r y v
    rw [pair_graphOn]
    exact ⟨fun k => k.2.symm,fun k =>
      ⟨d.inner.1.ordered r.property (d.inner.1.trans _ xp y.property),k.symm⟩⟩
  let a : Letter P := ⟨_,w⟩
  let Act := fun l : List (Letter X) => {c : State //
    (Machine.current a step l).val = c.pack ∧ c.n = l.length ∧ Sound M P X c}
  have ex (l) (y : Letter X) (c : Act l) :
      ∃ c' : Act (l ++ [y]), ∃ t q v, Advance M P X c.val t y.val q v ∧
        c'.val = c.val.append t y.val q v := by
    obtain ⟨t,q,v,k,e⟩ := h _ (c.property.1 ▸ (Machine.current a step l).property)
      c.property.2.2 _ y.property
    refine ⟨⟨_,?_,?_,k.sound⟩,t,q,v,k,rfl⟩
    · rw [current_append]
      exact (congrArg (fun r => b (pair r y.val)) c.property.1).trans e
    simp [State.append,c.property.2.1]
  choose succ t q v h' e using ex
  let C : ∀ l, Act l := fun l => List.reverseRecOn (motive := Act) l
    ⟨init s,rfl,rfl,z⟩ (fun l y c => succ l y c)
  have eq (l y) : C (l ++ [y]) = succ l y (C l) := by
    unfold C
    rw [List.reverseRecOn_concat]
  have x := d.outer.1.trans _ d.domain xp
  refine ⟨⟨d,xp,fun l => (C l).val,?_,fun l => (C l).property.2.1,
    fun l => (C l).property.2.2,⟨_,Machine.states_mem a step d.outer.1 x d.domain b.graph tab,?_⟩,
    fun l y => t l y (C l),?_,?_⟩⟩
  · simp [C]
  · intro l z'
    rw [Machine.states_iff]
    exact ⟨fun h => (C l).property.1.symm.trans h,fun h => (C l).property.1.trans h⟩
  · intro l y
    rw [eq]
    exact ⟨_,_,h' l y (C l),e l y (C l)⟩
  intro f i
  refine ⟨_,Machine.path_mem a step d.outer.1 x d.domain b.graph tab i,?_⟩
  intro n
  rw [← Machine.current_path]
  exact (C _).property.1

end
end UniversalDet.ExteriorHigh.Flow
