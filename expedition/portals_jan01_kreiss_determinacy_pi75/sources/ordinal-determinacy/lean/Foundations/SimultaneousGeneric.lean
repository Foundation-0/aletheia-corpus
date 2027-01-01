import Foundations.SimultaneousFamily

/-! A sufficient form of Berkeley Lemma 2.33. The conclusion
uses one tower condition for all the dense traces at once. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def Cut (M : Z) (κ : Ord) (S : Z) :=
  S ∈ rankIn M κ ∧ S.IsTransitive ∧ ∀ Y ∈ S, ∃ X ∈ S, Y ∈ X

theorem simultaneous (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (sk : SupercompactIn M κ) (c : Cut M κ S) (hp : p ∈ space M κ) (s : p ∈ S) :
    ∃ q ∈ space M κ, relates (Tower.order M κ) q p ∧
      ∀ g, Generic M (space M κ) (Tower.order M κ) g → q ∈ g →
        ∀ D ∈ traces M κ S, ∃ y ∈ D, y ∈ g := by
  let E := traces M κ S
  obtain ⟨hs,t,e⟩ := c
  have k := Magidor.cut m.1 sk
  have he := traces_small m.1 sk hs
  obtain ⟨U,hu,z,a,b⟩ := k.bound hs he
  obtain ⟨Y,hy,A,rfl,_⟩ := unpack m.1 hp
  obtain ⟨X,hx,x⟩ := e _ (fst_in t s)
  have u : S ⊆ U := fun _ l => z _ a l
  have r := positive m unb sk (low hs) (fun _ k' => k.trans _ hs k') (low he)
    (fun _ d => (traces_iff.mp d).2.1) (fun _ d => (traces_iff.mp d).2.2.2)
    hu z u hp s hx x
  have q := r.condition m.1 sk hu
  refine ⟨_,q,(Tower.below m.1 q hp).mpr ⟨fun _ l => u (t _ (fst_in t s) l),?_⟩,?_⟩
  · exact fun _ h => ((captures_iff m.1 hp).mp (mem_sep.mp h).2.1).2
  intro g gen h D d
  let w : Run M κ g := ⟨m,sk,gen⟩
  obtain ⟨C,l,f⟩ := contains_on m (low hu) (z _ b d)
  obtain ⟨o,i,y,_⟩ := w.choose_hit (w.both h (w.club hu l)) z
    (traces_iff.mp d).1 (traces_iff.mp d).2.1 (by
      intro a ha
      obtain ⟨v,j⟩ := mem_inter.mp ha
      exact (mem_sep.mp v).2.2 _ (f _ j) d)
  exact ⟨_,i,y⟩

theorem trace_master (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (sk : SupercompactIn M κ) (c : Cut M κ S) (hp : p ∈ space M κ) (s : p ∈ S) :
    ∃ q ∈ space M κ, relates (Tower.order M κ) q p ∧
      ∀ g, Generic M (space M κ) (Tower.order M κ) g → q ∈ g →
        ∀ D ∈ Subtower.opens M κ, Useful M S D → ∃ y ∈ D, y ∈ S ∧ y ∈ g := by
  obtain ⟨q,hq,l,k⟩ := simultaneous m unb sk c hp s
  refine ⟨_,hq,l,?_⟩
  intro g gen h D hd u
  obtain ⟨y,t,j⟩ := k _ gen h _ (belongs m.1 (low c.1) c.2.1 hd u)
  exact ⟨_,(mem_inter.mp t).1,(mem_inter.mp t).2,j⟩

theorem rank_cut (m : ModelsZF M) (sk : SupercompactIn M κ)
    (l : β < κ) (lim : IsSuccLimit β) : Cut M κ (rankIn M β) := by
  have t := m.trans _ sk.2.1.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
  refine ⟨rankIn_iff.mpr ⟨m.rank_mem t,(rankIn_le _ _).trans_lt l⟩,rankIn_trans m.trans _,?_⟩
  intro Y h
  have a := m.pair _ (low h) _ (low h)
  have u : ({Y,Y} : Z).rank < β := by
    simp only [pair_eq_singleton,rank_singleton]
    exact lim.succ_lt (rankIn_iff.mp h).2
  exact ⟨_,rankIn_iff.mpr ⟨a,u⟩,mem_pair.mpr (.inl rfl)⟩

end
end UniversalDet.Foundations.Simultaneous
