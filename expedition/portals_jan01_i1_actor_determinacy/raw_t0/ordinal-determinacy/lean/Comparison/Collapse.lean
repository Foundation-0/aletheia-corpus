import Comparison.Mitchell

/-! Check the identification of old subsets with cuts in the normal
ultrapower. The only members are classes of constants. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}


def ConstantClass (V f x : Z) :=
  ∃ S ∈ V, ∀ i ∈ S, pair i x ∈ f

theorem constant_exists (m : ModelsZF D) (hi : I ∈ D) (v : IsMeasure D I V) (hx : x ∈ D) :
    ∃ K f, Rep D I K f ∧ ConstantClass V f x := by
  have g := m.sing hx
  have e : x ∈ ({x} : Z) := mem_singleton.mpr rfl
  exact ⟨_,_,⟨g,m.product hi g,fun _ z => z,fun _ a => ⟨_,pair_mem_prod.mpr ⟨a,e⟩,
    fun _ k => mem_singleton.mp (pair_mem_prod.mp k).2⟩⟩,_,v.unit,
    fun _ t => pair_mem_prod.mpr ⟨t,e⟩⟩

theorem CutClass.members (m : ModelsZF D) (hi : I ∈ D) (o : I.IsOrdinal)
    (v : OrdNormal D I V) (ha : A ⊆ I) (r : Rep D I L F) (t : CutClass V F A)
    (q : Rep D I K f) : Belongs V f F ↔ ∃ x ∈ A, ConstantClass V f x := by
  obtain ⟨S,s,h⟩ := t
  have w := v.toIsMeasure
  constructor
  · rintro ⟨T,u,b⟩
    obtain ⟨B,_,Y,y,g⟩ := v.predict m hi o q.graph
    obtain ⟨i,ei,e,a⟩ := w.somewhere (v.inter _ s _ u) y
    obtain ⟨j,k⟩ := mem_inter.mp e
    obtain ⟨x,p,_⟩ := q.fn.2 _ ei
    obtain ⟨z,l,_⟩ := r.fn.2 _ ei
    have d := b i k _ p _ l
    rw [h i j z l] at d
    obtain ⟨hx,lt⟩ := mem_inter.mp d
    have hb := (g i a x lt).mp p
    refine ⟨_,hx,_,v.inter _ y _ (v.tails _ (ha hx)),?_⟩
    intro i t
    obtain ⟨a,c⟩ := mem_inter.mp t
    exact (g i a x (mem_sep.mp c).2).mpr hb
  · rintro ⟨x,hx,T,u,b⟩
    refine ⟨_,v.inter _ (v.inter _ s _ u) _ (v.tails x (ha hx)),?_⟩
    intro i e y k z l
    obtain ⟨g,c⟩ := mem_inter.mp e
    obtain ⟨a,d⟩ := mem_inter.mp g
    rw [(q.fn.2 _ ((w.parts s).2 a)).unique k (b _ d),h _ a _ l]
    exact mem_inter.mpr ⟨hx,(mem_sep.mp c).2⟩

theorem ConstantClass.unique (v : IsMeasure D I V) (r : Rep D I K f)
    (a : ConstantClass V f x) (b : ConstantClass V f y) : x = y := by
  obtain ⟨_,s,p⟩ := a
  obtain ⟨_,t,q⟩ := b
  obtain ⟨i,h,u,w⟩ := v.somewhere s t
  exact (r.fn.2 _ h).unique (p _ u) (q _ w)

end
end UniversalDet.TA
