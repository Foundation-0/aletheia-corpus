import Foundations.SubtowerTransfer

/-! Arbitrarily large bounded parts of the tower can be included
in a small induced order on which the actual generic restricts to
a ground-model generic. The induced order need not be an entire
rank initial segment. -/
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

abbrev good (M : Z) (κ : Ord) (T : Z) :=
  certified M (space M κ) (Tower.order M κ) (rankIn M κ) T

theorem dense (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    (ht : T ∈ rankIn M κ) (s : T ⊆ space M κ) :
    DenseSet M κ (good M κ T) := by
  intro p hp
  have b := base m.1 sk.2.1.1
  have d := Magidor.cut m.1 sk
  have v := opens_mem m.1 sk.2.1.1
  obtain ⟨δ,l,sc⟩ := unb _ (m.1.rankOrdinal (m.1.pair _ sk.2.1.1 _ v))
  have r := (rank_lt_of_mem (mem_pair.mpr (.inl rfl))).trans l
  rw [Ordinal.rank_toZFSet] at r
  have y := rankIn_iff.mpr ⟨v,(rank_lt_of_mem (mem_pair.mpr (.inr rfl))).trans l⟩
  obtain ⟨U,hu,t,j,z,_⟩ := site_above m sk r sc y
  have a := self_generic m cnt unb sk hp z.levels z.sub
  have h := d.adjoin (mem_sep.mp hp).1 ht
  obtain ⟨η,ζ,w,hx,e,k⟩ := Focus.make m.1 sk unb h (m.1.ordered
    (m.1.ordered b.order.conditions b.order.order) (m.1.ordered (low hu) a.member))
  obtain ⟨o,i⟩ := w.split k
  obtain ⟨⟨Q,hq,q⟩,S,hs,u⟩ := w.split o
  obtain ⟨⟨X,x,f⟩,A,g,c⟩ := w.split i
  have slice : Slice w Q S := ⟨hq,hs,q,u⟩
  have sub : insert p T ⊆ space M κ := by
    intro y hy
    rcases mem_insert_iff.mp hy with rfl|l
    · exact hp
    exact s l
  have z' : Positive M (w.j X) (w.j A) := by rw [f,c]; exact a
  have t' : (w.j X).IsTransitive := by rwa [f]
  have k' := slice.below m sk x g z' t' (slice.contains hx e sub (mem_insert _ _)) (by
    rw [c]; exact fun _ r => (mem_sep.mp r).2.1)
  have cert := slice.pull hx e sub x g t' (by rw [f]; exact fun _ l => t _ j l) (by
    rw [c]; exact fun _ l => (mem_sep.mp l).2.2)
  have small := rankIn_iff.mpr ⟨low hq,(rankIn_iff.mp hq).2.trans w.small⟩
  exact ⟨_,mem_sep.mpr ⟨b.left k',_,low x,_,low g,rfl,_,small,cert.1,
    fun _ l => cert.2.1 _ (mem_insert_of_mem _ l),cert.2.2⟩,k'⟩

theorem restricts (u : Run M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (ht : T ∈ rankIn M κ) (s : T ⊆ space M κ) :
    ∃ Q ∈ rankIn M κ, T ⊆ Q ∧ Reflects (space M κ) (Tower.order M κ) Q ∧
      Base M Q (induced (Tower.order M κ) Q) ∧
      Generic M Q (induced (Tower.order M κ) Q) (g ∩ Q) := by
  obtain ⟨p,hp⟩ := u.gen.nonempty
  have k := u.gen.cond _ hp
  have b := u.forcing
  have m := u.model
  have a := u.card
  have h := (Magidor.cut m.1 a).adjoin (mem_sep.mp k).1 ht
  have z : insert p T ⊆ space M κ := by
    intro y hy
    rcases mem_insert_iff.mp hy with rfl|l
    · exact k
    exact s l
  have d := dense m cnt unb a h z
  obtain ⟨q,hq,l⟩ := b.meet u.gen (certified_mem m.1 b.order.conditions b.order.order
    (m.1.rank_mem a.2.1.1) (low h)) (fun _ e => d _ (u.gen.cond _ e))
  obtain ⟨X,_,A,_,rfl,Q,t,v⟩ := (mem_sep.mp l).2
  exact ⟨_,t,fun _ e => v.2.1 _ (mem_insert_of_mem _ e),v.1,
    Fixed.induced_base b (low t) (fun _ r => v.1.1 _ r),
    certificate_generic u hq (low t) v ⟨_,mem_inter.mpr ⟨hp,v.2.1 _ (mem_insert _ _)⟩⟩⟩

end
end UniversalDet.Foundations.Subtower
