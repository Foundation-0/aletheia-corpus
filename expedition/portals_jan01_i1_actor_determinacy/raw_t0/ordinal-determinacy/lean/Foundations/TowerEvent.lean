import Foundations.TowerSeed

/-! A common coordinate space for Łoś's theorem. Only cylinders with
small ground support can witness eventual truth. The property itself
may be an arbitrary external predicate. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
variable {P Q : Z → Prop}

abbrev Samples (M : Z) (κ : Ord) := CountableIn M (rankIn M κ)

def Event (M : Z) (κ : Ord) (g : Z) (P : Z → Prop) :=
  ∃ X A, pair X A ∈ g ∧ ∀ a ∈ Samples M κ, a ∩ X ∈ A → P a

theorem inside (m : ModelsZF M) (sk : SupercompactIn M κ)
    (hx : X ∈ rankIn M κ) : X ⊆ rankIn M κ :=
  fun _ k => (Magidor.cut m sk).trans _ hx k

theorem Event.mono (h : Event M κ g P) (k : ∀ a ∈ Samples M κ, P a → Q a) :
    Event M κ g Q := by
  obtain ⟨X,A,r,f⟩ := h
  exact ⟨_,_,r,fun a ha w => k _ ha (f _ ha w)⟩

theorem Event.conj (u : Run M κ g) (h : Event M κ g P) (k : Event M κ g Q) :
    Event M κ g (fun a => P a ∧ Q a) := by
  obtain ⟨X,A,r,f⟩ := h
  obtain ⟨Y,B,s,l⟩ := k
  obtain ⟨p,hp,e,w⟩ := u.gen.directed _ r _ s
  obtain ⟨U,_,C,rfl,_⟩ := unpack u.model.1 (u.gen.cond _ hp)
  obtain ⟨i,t⟩ := (below u.model.1 (u.gen.cond _ hp) (u.gen.cond _ r)).mp e
  obtain ⟨j,q⟩ := (below u.model.1 (u.gen.cond _ hp) (u.gen.cond _ s)).mp w
  refine ⟨_,_,hp,?_⟩
  intro a ha z
  exact ⟨f _ ha (trace_trace i ▸ t _ z),l _ ha (trace_trace j ▸ q _ z)⟩

theorem Event.some (u : Run M κ g) (h : Event M κ g P) : ∃ a ∈ Samples M κ, P a := by
  obtain ⟨X,A,r,f⟩ := h
  obtain ⟨hx,t⟩ := u.parts r
  obtain ⟨a,k⟩ := t.exists u.model (low hx)
  have ha := count_mono (t.domain k) (inside u.model.1 u.card hx)
  exact ⟨_,ha,f _ ha (by rwa [trace_self (countable_parts (t.domain k)).2])⟩

theorem Event.not (u : Run M κ g) (h : Event M κ g (fun a => ¬ P a)) : ¬ Event M κ g P := by
  intro k
  obtain ⟨a,_,l,r⟩ := (h.conj u k).some u
  exact l r

theorem Run.always (u : Run M κ g) (k : ∀ a ∈ Samples M κ, P a) : Event M κ g P :=
  ⟨_,_,u.full (Magidor.cut u.model.1 u.card).empty,fun _ h _ => k _ h⟩

theorem Run.event (u : Run M κ g) (hx : X ∈ rankIn M κ) (ha : A ∈ M)
    (s : A ⊆ CountableIn M X) (k : ∀ a ∈ Samples M κ, a ∩ X ∈ A ↔ P a) :
    Event M κ g P ↔ pair X A ∈ g := by
  refine ⟨fun h => ?_,fun r => ⟨_,_,r,fun _ t => (k _ t).mp⟩⟩
  by_contra n
  have e := (u.decides hx ha s).mpr n
  exact Event.not u ⟨_,_,e,fun _ t w l => (mem_sdiff.mp w).2 ((k _ t).mpr l)⟩ h

theorem Run.dichotomy (u : Run M κ g) (hx : X ∈ rankIn M κ)
    (k : ∀ a ∈ Samples M κ, P (a ∩ X) ↔ P a)
    (ha : (CountableIn M X).sep P ∈ M) :
    Event M κ g (fun a => ¬ P a) ↔ ¬ Event M κ g P := by
  refine ⟨Event.not u,?_⟩
  intro n
  have e : pair X ((CountableIn M X).sep P) ∉ g :=
    fun h => n ⟨_,_,h,fun _ t w => (k _ t).mp (mem_sep.mp w).2⟩
  have r := (u.decides hx ha sep_subset).mpr e
  exact ⟨_,_,r,fun _ t w l => (mem_sdiff.mp w).2
    (mem_sep.mpr ⟨trace_count u.model.1 t (low hx),(k _ t).mpr l⟩)⟩

end
end UniversalDet.Foundations.Tower
