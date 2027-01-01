import UniversalDet.IterationAssembly
import UniversalDet.IterationDomain

/-!
Assembly for the bounded quotient and the master. All tests of the
cardinality of the domain of a graph take place in its prefix model.
The master has empty prefix through the jump, even though its later
entries read the generic at the old cut.
-/

namespace UniversalDet.Iteration
open ZFSet
noncomputable section

/-- A coded family in the intermediate world W. In the quotient,
the indices are the length of the name for the list. In the master
they are the elements of the ground order at the old cut, enumerated
by a column strictly before the jump. Inactive entries can be empty. -/
structure IndexedIn (W : Z) (κ : Ord) (family : Set (Set Z)) : Prop where
  presentation : ∃ α < κ, ∃ B ∈ W, ∃ f ∈ W, IsFunc α.toZFSet B f ∧
    (∀ i X, pair i X ∈ f → X = ∅ ∨ (X : Set Z) ∈ family) ∧
    (∀ s ∈ family, ∃ i X, pair i X ∈ f ∧ (X : Set Z) = s)

structure Row (small : Set (Set Z)) where
  W : Z
  model : ModelsZF W
  κ : Ord
  positive : 0 < κ
  inside : κ.toZFSet ∈ W
  choice : SmallChoice W κ
  regular : RegularBound W κ
  productBound : Packs W κ
  criterion : ∀ s : Set Z, s ∈ small ↔ SmallDomain W κ s

theorem Row.empty {small : Set (Set Z)} (a : Row small) : (∅ : Set Z) ∈ small := by
  apply (a.criterion _).mpr
  exact ⟨0,a.positive,∅,a.model.empty,fun _ _ _ hx => (ZFSet.notMem_empty _ hx).elim,fun _ hx => hx.elim⟩

theorem Row.union {small family : Set (Set Z)} (a : Row small)
    (idx : IndexedIn a.W a.κ family) (hs : ∀ s ∈ family, s ∈ small) :
    ⋃₀ family ∈ small := by
  apply (a.criterion _).mpr
  obtain ⟨α,ha,B,hB,f,hf,hfun,source,target⟩ := idx.presentation
  apply small_union a.model a.inside a.choice a.regular a.productBound ha hB hf hfun
  · intro i X he
    apply (a.criterion _).mp
    rcases source i X he with rfl|hh
    · simpa only [ZFSet.coe_empty] using a.empty
    · exact hs _ hh
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := Set.mem_sUnion.mp hx
    obtain ⟨i,X,he,rfl⟩ := target s hs
    exact ⟨i,X,he,hxs⟩

theorem Row.iUnion {small : Set (Set Z)} (a : Row small) {L : Type*}
    (f : L → Set Z) (idx : IndexedIn a.W a.κ (Set.range f)) (hs : ∀ i, f i ∈ small) :
    (⋃ i, f i) ∈ small := by
  change ⋃₀ Set.range f ∈ small
  apply a.union idx
  rintro _ ⟨i,rfl⟩
  exact hs i

theorem Row.biUnion {small : Set (Set Z)} (a : Row small) {L : Type*}
    (f : L → Set Z) (U : Set L) (idx : IndexedIn a.W a.κ (f '' U))
    (hs : ∀ i ∈ U, f i ∈ small) :
    (⋃ i ∈ U, f i) ∈ small := by
  rw [← Set.sUnion_image]
  apply a.union idx
  rintro _ ⟨i,hi,rfl⟩
  exact hs i hi

namespace Frame

universe p y
variable {P : Type p} {Y : Type y} [Preorder P]
  {T : Frame Ord P Z Y} {D : Z} {b c δ : Ord} {q : P} {φ : P → P}

/-- λ=b, q(δ)=c, with δ≤b<c. The output m is one condition with
trivial c-prefix. All the required images belong to every generic
containing m. No global lift of the forcing iteration is assumed. -/
theorem jump_master (C : Coding D T) (A : T.Presentation) (d : ModelsZF D)
    (hδ : δ ≤ b) (hbc : b < c) (hc : c ≤ T.endPt)
    (top : ∀ j < T.endPt, T.read q j = ∅)
    (emptyTail : ∀ p i j, i ≤ j → j < T.endPt → T.read (T.proj i p) j = ∅)
    (mon : ∀ s t, T.proj b s ≤ T.proj b t → φ s ≤ φ t)
    (jump : ∀ s, T.proj c (φ s) = T.proj δ s)
    (tbl : MasterTable C b c φ) (ground : C.ground (T.merge b q (imageGuards φ)))
    (rows : ∀ j, j < T.endPt → ∀ g, g ∈ T.worlds → Row (T.small j g))
    (idx : ∀ j, c ≤ j → ∀ hj : j < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds,
      T.stem j (T.merge b q (imageGuards φ)) ∈ g →
      IndexedIn (rows j hj g hg).W (rows j hj g hg).κ
        ((fun p => domain (T.entries p j g)) '' T.active b (imageGuards φ) g)) :
    ∃ m, T.proj c m = T.proj c q ∧
      ∀ g ∈ T.worlds, m ∈ g → ∀ s, T.proj b s ∈ g → φ s ∈ g := by
  have hb := hbc.le.trans hc
  have absent : ∀ s j, b ≤ j → j < c → T.read (φ s) j = ∅ :=
    fun _ _ hj hjc => image_gap A hc hδ emptyTail jump hj hjc
  have raw := master_native C A d.rudimentary tbl ground absent
  have base : ∀ s p : P, (s,p) ∈ imageGuards φ → T.proj b s ≤ T.proj b p := by
    intro s p he
    change φ s = p at he
    subst p
    rw [← proj_proj A hbc.le hc (φ s),jump]
    apply A.mono le_rfl hb
    exact (A.proj_le (hδ.trans hb) s).trans (A.proj_le hb _)
  have un : ∀ j, b ≤ j → j < T.endPt → ∀ g ∈ T.worlds,
      T.stem j (T.merge b q (imageGuards φ)) ∈ g →
      (∀ p ∈ T.active b (imageGuards φ) g, domain (T.entries p j g) ∈ T.small j g) →
      (⋃ p ∈ T.active b (imageGuards φ) g, domain (T.entries p j g)) ∈ T.small j g := by
    intro j hbj hj g hg hr hs
    by_cases hjc : j < c
    · have he : (⋃ p ∈ T.active b (imageGuards φ) g, domain (T.entries p j g)) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
        obtain ⟨⟨s,hsp,_⟩,v,a,_,w,hw,_⟩ := Set.mem_iUnion.mp hp
        change φ s = p at hsp
        subst p
        rw [absent s j hbj hjc] at hw
        exact hw
      rw [he]
      exact (rows j hj g hg).empty
    · exact (rows j hj g hg).biUnion _ _ (idx j (le_of_not_gt hjc) hj g hg hr) hs
  obtain ⟨m,_,readM,hit⟩ := master A hb raw base (fun _ hg => image_directed A hb φ mon hg) un
  refine ⟨m,?_,?_⟩
  · apply A.restrict hc le_rfl
    intro j hj
    have hj' := hj.trans_le hc
    rw [readM j hj',top j hj']
    by_cases hjb : j < b
    · rw [merge,ite_eq_left hjb,top j hj',normal_empty T A]
    · have he := T.gap (q := q) (F := imageGuards φ) (le_of_not_gt hjb) (by
        intro s p hp
        change φ s = p at hp
        rw [← hp]
        exact absent s j (le_of_not_gt hjb) hj)
      rw [he,normal_empty T A]
  · intro g hg hm s hs
    exact hit g hg hm (φ s) ⟨s,rfl,hs⟩

/-- Simultaneous quotient bound for one prefix name for a descending
list. No hypothesis that the list was already in D. -/
theorem list_bound (C : Coding D T) (A : T.Presentation) (d : ModelsZF D)
    (spliceGround : ∀ i ≤ T.endPt, ∀ s p, C.ground (T.splice i s p))
    (truth : T.DecidesNe) {τ : Ord} {u : Set P → Set.Iio τ → P}
    (hb : b ≤ T.endPt) (names : T.NamedList b q u)
    (desc : ∀ g ∈ T.worlds, T.proj b q ∈ g → ∀ i l, i ≤ l → T.sepLE b g (u g l) (u g i))
    (tbl : DecisionTable C b τ (T.guards b q u))
    (ground : C.ground (T.merge b q (T.guards b q u)))
    (rows : ∀ j, j < T.endPt → ∀ g, g ∈ T.worlds → Row (T.small j g))
    (idx : ∀ j, b ≤ j → ∀ hj : j < T.endPt, ∀ g, ∀ hg : g ∈ T.worlds, T.proj b q ∈ g →
      IndexedIn (rows j hj g hg).W (rows j hj g hg).κ
        (Set.range fun i => domain (T.entries (u g i) j g))) :
    ∃ m : P, T.proj b m = T.proj b q ∧
      ∀ g ∈ T.worlds, T.proj b q ∈ g → m ∈ T.quotient b g ∧
        ∀ i, T.sepLE b g m (u g i) := by
  apply quotient_sequence A (C.spliceNative A spliceGround) truth hb names desc
    (quotient_native C A d.rudimentary tbl ground)
  intro j hbj hj g hg hq hs
  exact (rows j hj g hg).iUnion _ (idx j hbj hj g hg hq) hs

end Frame
end
end UniversalDet.Iteration
