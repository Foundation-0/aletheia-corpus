import Foundations.SubtowerGuard

/-! The union of the canonical filter captures every member of the
tower generic. Two points of a condition suffice to retain that fact
in larger samples of the filter. -/
namespace UniversalDet.Foundations.Subtower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

theorem freezes (gen : Generic M P (endSteps K P) H) (ha : a ∈ H)
    (k : X ∈ K) (e : X ∈ a) : Restricts X a ((⋃₀ H) ∩ X) := by
  constructor
  · intro x hx
    obtain ⟨t,u⟩ := mem_inter.mp hx
    obtain ⟨b,hb,s⟩ := mem_sUnion.mp t
    obtain ⟨c,_,r,l⟩ := gen.directed _ ha _ hb
    exact ⟨u,(end_step.mp r).2.2.2 _ e k _ ((end_step.mp l).2.2.1 _ s) u⟩
  exact fun _ h t => mem_inter.mpr ⟨mem_sUnion.mpr ⟨_,ha,h⟩,t⟩

theorem capture_down (d : ModelsZF D) (hp : p ∈ D) (k : Captures V a p) : Captures D a p := by
  obtain ⟨l,X,_,A,_,rfl,t⟩ := k
  exact ⟨l,_,fst_in d.trans hp,_,snd_in d.trans hp,rfl,t⟩

variable (w : Founded M κ g)

theorem protect (s : Site M κ U P) (unb : UnboundedSupercompacts M) (hp : p ∈ g) :
    ∃ b ∈ canonical w U P, ∀ a ∈ canonical w U P, b ⊆ a →
      Captures (extension M g) a (w.map p) := by
  have m := w.model.1
  have k := w.gen.cond _ hp
  obtain ⟨X,hx,A,rfl,h⟩ := unpack m k
  have gen := s.generic w unb
  obtain ⟨B,z,l⟩ := s.through w unb (s.sub (mem_sep.mp k).1)
  obtain ⟨C,v,r⟩ := s.through w unb (s.sub hx)
  obtain ⟨b,hb,u,t⟩ := gen.directed _ (z.mem w) _ (v.mem w)
  have i : w.map (pair X A) ∈ b := (end_step.mp u).2.2.1 _
    (mem_range.mpr ⟨⟨_,l⟩,rfl⟩)
  have j : w.map X ∈ b := (end_step.mp t).2.2.1 _ (mem_range.mpr ⟨⟨_,r⟩,rfl⟩)
  refine ⟨_,hb,?_⟩
  intro a ha sub
  have e := freezes gen ha ((w.elem.mem (low hx) (m.rank_mem w.card.2.1.1)).mp hx) (sub j)
  rw [s.union w unb] at e
  have d : Restricts (w.map X) (imageSupport w.map U) (imageSupport w.map X) :=
    restrict_seed m w.image (low hx) s.levels.member
    (fun _ q => s.sub (inside m w.card hx q))
  rw [trace.unique d] at e
  exact ⟨sub i,_,w.internal (w.elem.maps (low hx)),_,w.internal (w.elem.maps h.member),
    w.pair_map (low hx) h.member,_,(w.test hx h.member h.domain).mpr hp,e⟩

abbrev opens (M : Z) (κ : Ord) := openSets M (space M κ) (Tower.order M κ)

theorem opens_mem (m : ModelsZF M) (hk : κ.toZFSet ∈ M) : opens M κ ∈ M :=
  openSets_in m (space_mem m hk) (order_mem m hk)

theorem guard_exists (s : Site M κ U P) (unb : UnboundedSupercompacts M)
    (hd : D ∈ imageSupport w.map U) (k : D ∈ w.map (opens M κ)) :
    ∃ b ∈ canonical w U P, Guard (extension M g) (canonical w U P) D b := by
  obtain ⟨d,rfl⟩ := mem_range.mp hd
  have m := w.model.1
  have t := (w.elem.mem (m.trans _ s.levels.member d.property)
    (opens_mem m w.card.2.1.1)).mpr k
  obtain ⟨a,e⟩ := openSets_iff.mp t
  obtain ⟨q,hq,x⟩ := w.gen.meet _ a e
  obtain ⟨b,hb,v⟩ := protect w s unb hq
  exact ⟨_,hb,_,(w.elem.mem (w.forcing.point (w.gen.cond _ hq)) a).mp x,
    fun _ i f => v _ i (fun _ z => f _ z)⟩

end
end UniversalDet.Foundations.Subtower
