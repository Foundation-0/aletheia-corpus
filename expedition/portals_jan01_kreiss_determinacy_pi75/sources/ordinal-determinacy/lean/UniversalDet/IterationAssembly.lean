import UniversalDet.IterationSupport
import UniversalDet.IterationQuotient

/-!
Support of merged names, and the gap in the master condition.
The direct-limit assumption is internal to D, including at cuts that
are not externally regular. The formation obligations are explicit, so
well-typed labels and bounded supports are not confused with membership
of a graph in the choiceless ground.
-/

namespace UniversalDet.Iteration.Frame
open ZFSet

universe u p x y
variable {P : Type p} {X : Type x} {Y : Type y} [Preorder P]
  {T : Frame Ordinal.{u} P X Y}
  {D : ZFSet.{u}} {h b c δ : Ordinal.{u}} {q : P} {F : Set (P × P)}

def Bounded (v : Plan Ordinal.{u} P X Y) (h : Ordinal.{u}) : Prop :=
  ∃ a < h, ∀ k < h, (v k).Nonempty → k < a

def Typed (T : Frame Ordinal.{u} P X Y) (v : Plan Ordinal.{u} P X Y) : Prop :=
  ∀ j < T.endPt, ∀ a e, (a,e) ∈ v j → T.proj j a = a ∧ e ∈ T.tokens j

theorem bounded_merge (hq : Bounded (T.read q) h)
    (hp : ∃ a < h, ∀ s p : P, (s,p) ∈ F → ∀ j < h, (T.read p j).Nonempty → j < a) :
    Bounded (T.merge b q F) h := by
  obtain ⟨a,ha,hu⟩ := hp
  obtain ⟨r,hr,hrq⟩ := hq
  refine ⟨max a r,max_lt ha hr,?_⟩
  intro j hj he
  by_cases hl : j < b
  · rw [merge,ite_eq_left hl] at he
    exact (hrq j hj he).trans_le (le_max_right _ _)
  · obtain ⟨s,p,hsp,hv⟩ := T.merge_support (le_of_not_gt hl) he
    exact (hu s p hsp j hj hv).trans_le (le_max_left _ _)

omit [Preorder P] in
theorem bounded_splice {s p : P} (hs : Bounded (T.read s) h) (hp : Bounded (T.read p) h) :
    Bounded (T.splice b s p) h := by
  obtain ⟨a,ha,hu⟩ := hp
  obtain ⟨r,hr,hrq⟩ := hs
  refine ⟨max a r,max_lt ha hr,?_⟩
  intro j hj he
  by_cases hl : j < b
  · rw [splice,ite_eq_left hl] at he
    exact (hrq j hj he).trans_le (le_max_right _ _)
  · rw [splice,ite_eq_right hl] at he
    exact (hu j hj he).trans_le (le_max_left _ _)

theorem typed_merge (A : T.Presentation) : T.Typed (T.merge b q F) := by
  intro j hj a e he
  by_cases hl : j < b
  · rw [merge,ite_eq_left hl] at he
    exact A.typed le_rfl (A.readNative le_rfl q) j hj a e he
  · rw [merge,ite_eq_right hl] at he
    obtain ⟨hf,s,p,_,_,t,ht,_⟩ := he
    exact ⟨hf,(A.typed le_rfl (A.readNative le_rfl p) j hj t e ht).2⟩

theorem typed_splice {s p : P} (A : T.Presentation) : T.Typed (T.splice b s p) := by
  intro j hj a e he
  by_cases hl : j < b
  · rw [splice,ite_eq_left hl] at he
    exact A.typed le_rfl (A.readNative le_rfl s) j hj a e he
  · rw [splice,ite_eq_right hl] at he
    exact A.typed le_rfl (A.readNative le_rfl p) j hj a e he

/-- D-codes of conditions with omitted empty labels. -/
structure Coding (D : ZFSet.{u}) (T : Frame Ordinal.{u} P X Y) where
  code : P → ZFSet.{u}
  poset : ZFSet.{u}
  known : poset ∈ D
  range : ∀ z ∈ poset, ∃ p : P, code p = z
  supports : ∀ p j, j < T.endPt → (Uses (code p) j ↔ (T.read p j).Nonempty)
  cuts : Set Ordinal.{u}
  cutLe : ∀ h ∈ cuts, h ≤ T.endPt
  direct : ∀ h ∈ cuts, Direct D h
  bounded : ∀ h ∈ cuts, ∀ p, Bounded (T.read p) h
  ground : Plan Ordinal.{u} P X Y → Prop
  formation : ∀ v, ground v → T.Typed v → (∀ h ∈ cuts, Bounded v h) →
    ∀ j ≤ T.endPt, T.native j v

variable (C : Coding D T)

omit [Preorder P] in
theorem Coding.supported {C : Coding D T} (hh : h ∈ C.cuts) :
    ∀ p ∈ C.poset, Supported h p := by
  intro z hz
  obtain ⟨p,rfl⟩ := C.range _ hz
  obtain ⟨a,ha,hb⟩ := C.bounded _ hh p
  exact ⟨a,ha,fun j hj he => hb j hj ((C.supports p j (hj.trans_le (C.cutLe h hh))).mp he)⟩

theorem Coding.spliceNative (A : T.Presentation)
    (hs : ∀ b ≤ T.endPt, ∀ s p, C.ground (T.splice b s p)) : T.SpliceNative := by
  intro j hj s p
  exact C.formation _ (hs j hj s p) (typed_splice A)
    (fun h hh => bounded_splice (C.bounded h hh s) (C.bounded h hh p))

/-- A D-coded partial table of all decisions above a prefix. -/
structure DecisionTable (C : Coding D T) (b τ : Ordinal.{u}) (F : Set (P × P)) where
  base : ZFSet.{u}
  base_mem : base ∈ D
  table : ZFSet.{u}
  mem : table ∈ D
  partialMap : PartialTable (prod τ.toZFSet base) C.poset table
  covers : ∀ s p, (s,p) ∈ F → ∃ i, pair (pair i (C.code s)) (C.code p) ∈ table
  small : ∀ h ∈ C.cuts, b < h → τ < h ∧ base.rank < h

/-- D-coded simultaneous support check for the quotient construction. -/
theorem quotient_native (A : T.Presentation) (d : Rudimentary D)
    {τ : Ordinal.{u}} (L : DecisionTable C b τ F)
    (hc : C.ground (T.merge b q F)) : ∀ j ≤ T.endPt, T.native j (T.merge b q F) := by
  apply C.formation _ hc (typed_merge A)
  intro h hh
  by_cases hsmall : b < h
  · obtain ⟨ht,hl⟩ := L.small h hh hsmall
    obtain ⟨a,ha,hu⟩ := quotient_support d (C.direct h hh) ht L.base_mem hl
      C.known L.mem L.partialMap (Coding.supported hh)
    apply bounded_merge (C.bounded h hh q)
    refine ⟨a,ha,?_⟩
    intro s p hsp j hj he
    obtain ⟨i,hi⟩ := L.covers s p hsp
    exact hu i (C.code s) (C.code p) hi j hj
      ((C.supports p j (hj.trans_le (C.cutLe _ hh))).mpr he)
  · obtain ⟨a,ha,hu⟩ := C.bounded h hh q
    refine ⟨a,ha,?_⟩
    intro j hj he
    rw [merge,ite_eq_left (hj.trans_le (le_of_not_gt hsmall))] at he
    exact hu j hj he

/-- D-code of a graph on the smaller prefix, landing in the long iteration. -/
structure MasterTable (C : Coding D T) (b c : Ordinal.{u}) (φ : P → P) where
  base : ZFSet.{u}
  base_mem : base ∈ D
  table : ZFSet.{u}
  mem : table ∈ D
  graph : IsFunc base C.poset table
  covers : ∀ s, pair (C.code (T.proj b s)) (C.code (φ s)) ∈ table
  small : base.rank < c

def imageGuards (φ : P → P) : Set (P × P) := {e | φ e.1 = e.2}

theorem image_gap (A : T.Presentation) {φ : P → P}
    (hc : c ≤ T.endPt) (hδ : δ ≤ b)
    (emptyTail : ∀ p i j, i ≤ j → j < T.endPt → T.read (T.proj i p) j = ∅)
    (jump : ∀ p, T.proj c (φ p) = T.proj δ p)
    {j : Ordinal.{u}} (hbj : b ≤ j) (hj : j < c) :
    T.read (φ q) j = ∅ := by
  have h := A.decode hc (A.readNative hc (φ q))
    (fun i hi => A.readLegal (φ q) i (hi.trans_le hc)) j hj
  rw [A.readNormal (φ q) j (hj.trans_le hc)] at h
  exact h.symm.trans ((congrArg (fun p => T.read p j) (jump q)).trans
    (emptyTail q δ j (hδ.trans hbj) (hj.trans_le hc)))

theorem master_native (A : T.Presentation) (d : Rudimentary D)
    {φ : P → P} (tbl : MasterTable C b c φ)
    (hg : C.ground (T.merge b q (imageGuards φ)))
    (gapAt : ∀ p j, b ≤ j → j < c → T.read (φ p) j = ∅) :
    ∀ j ≤ T.endPt, T.native j (T.merge b q (imageGuards φ)) := by
  apply C.formation _ hg (typed_merge A)
  intro h hh
  by_cases hsmall : c < h
  · obtain ⟨a,ha,hu⟩ := master_support d (C.direct h hh) tbl.base_mem
      (tbl.small.trans hsmall) C.known tbl.mem tbl.graph (Coding.supported hh)
    apply bounded_merge (C.bounded h hh q)
    refine ⟨a,ha,?_⟩
    intro s p hsp j hj he
    change φ s = p at hsp
    subst p
    exact hu _ _ (tbl.covers s) j hj
      ((C.supports _ _ (hj.trans_le (C.cutLe _ hh))).mpr he)
  · obtain ⟨a,ha,hu⟩ := C.bounded h hh q
    refine ⟨a,ha,?_⟩
    intro j hj he
    by_cases hjb : j < b
    · rw [merge,ite_eq_left hjb] at he
      exact hu j hj he
    · obtain ⟨s,p,hsp,hv⟩ := T.merge_support (le_of_not_gt hjb) he
      change φ s = p at hsp
      subst p
      rw [gapAt s j (le_of_not_gt hjb) (hj.trans_le (le_of_not_gt hsmall))] at hv
      exact hv.elim (fun _ ha => ha.elim)

end UniversalDet.Iteration.Frame
