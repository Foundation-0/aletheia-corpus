import UniversalDet.FixedClub

/-!
# One witness for two weak comparisons

At a common seed both club witnesses hold. Apply the all-generics
criterion to their actual intersection as computed in the stage.
-/
namespace UniversalDet.Fixed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration
variable {M D P R q t U V A B C E F L w z a X Y : Z}

variable {δ : Ord} {S : Z} {f g : Probe D Y δ}

theorem meet (m : ModelsZFC M) (high : Companion.Abundant M)
    (hu : U ∈ M) (l : ClosedUnbounded M U A) (r : ClosedUnbounded M U B) :
    OnClub M U (A ∩ B) := by
  obtain ⟨τ,b,lim,⟨s⟩⟩ := high _ (m.1.rankOrdinal hu)
  have k := m.1.intersection l.member r.member
  apply s.criterion _ hu b _ k (fun _ t => l.domain (mem_inter.mp t).1)
  intro i
  let j := s.images i
  have code : Expressible (fun _ (v : Fin 3 → Z) =>
      ∀ a ∈ v 0, a ∈ v 1 → a ∈ v 2) := by firstOrder
  have hv : InModel M ![A,B,A ∩ B] :=
    by intro a; fin_cases a; exact l.member; exact r.member; exact k
  have test : ∀ a ∈ A, a ∈ B → a ∈ A ∩ B := fun _ ha hb => mem_inter.mpr ⟨ha,hb⟩
  exact (code.transfer j.elem m.1.trans j.trans _ hv).mp test _
    (seed_club m hu lim b s i l) (seed_club m hu lim b s i r)

theorem equal_at (fg : a ∈ comparison false f g) (gf : a ∈ comparison false g f) :
    Test D f.support Y f.graph S a ↔ Test D g.support Y g.graph S a := by
  obtain ⟨x,hx,y,hy,l,r,v,_,w,_,fv,gw,k⟩ := (mem_sep.mp fg).2
  obtain ⟨y',_,x',_,r',l',w',_,v',_,gw',fv',k'⟩ := (mem_sep.mp gf).2
  obtain rfl := r.unique r'
  obtain rfl := l.unique l'
  obtain rfl := (g.fn.2 _ hy).unique gw gw'
  obtain rfl := (f.fn.2 _ hx).unique fv fv'
  have eq : v = w := by
    change v ∈ w ∨ v = w at k
    change w ∈ v ∨ w = v at k'
    exact k.elim (fun h => (k'.resolve_left (ZFSet.mem_asymm h)).symm) id
  rw [test_iff f.fn hx l fv,test_iff g.fn hy r gw,eq]

theorem agree_club (m : ModelsZFC M) (high : Companion.Abundant M)
    (hu : f.support ∪ g.support ∈ M)
    (fg : GH false M f g) (gf : GH false M g f) (S : Z) :
    ∃ C, ClosedUnbounded M (f.support ∪ g.support) C ∧
      ∀ a ∈ C, Test D f.support Y f.graph S a ↔ Test D g.support Y g.graph S a := by
  obtain ⟨A,ha,l⟩ := fg
  obtain ⟨B,hb,r⟩ := gf
  have same : g.support ∪ f.support = f.support ∪ g.support := by
    ext x
    rw [mem_union,mem_union,or_comm]
  rw [same] at hb
  obtain ⟨C,hc,sub⟩ := meet m high hu ha hb
  exact ⟨C,hc,fun a k => equal_at (l (mem_inter.mp (sub k)).1) (r (mem_inter.mp (sub k)).2)⟩

theorem rule_of_agree (m : ModelsZFC M) (hu : U ∈ M)
    (sv : V = CountableIn M U) (sl : L = CountableIn M X)
    (left : f.support ⊆ U) (right : g.support ⊆ U)
    (c : ClosedUnbounded M U C)
    (same : ∀ a ∈ C, Test D f.support Y f.graph S a ↔ Test D g.support Y g.graph S a) :
    Rule U V L ∅ (answers D f.support Y f.graph S L) (answers D g.support Y g.graph S L) C := by
  constructor
  · intro a ha
    obtain ⟨b,hb,l⟩ := c.cofinal _ (sv ▸ ha)
    exact ⟨b,sv.symm ▸ c.domain hb,fun _ t => l t,hb⟩
  intro z hz ok r
  have sub : Restricts U z (z ∩ U) := ⟨fun _ k => (mem_inter.mp k).symm,
    fun _ h k => mem_inter.mpr ⟨h,k⟩⟩
  have cl := r.trace m hu sv c (sl ▸ hz : z ∈ CountableIn M X) ok
  rw [answers,answers,mem_sep,mem_sep,and_iff_right hz,and_iff_right hz,
    test_restrict left sub,test_restrict right sub]
  exact same _ cl

end
end UniversalDet.Fixed
