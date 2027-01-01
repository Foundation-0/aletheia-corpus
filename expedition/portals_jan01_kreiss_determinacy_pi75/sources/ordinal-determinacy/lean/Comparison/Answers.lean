import Comparison.Prepare

/-! Parameter requirements for the restricted referee and for
exhausting countable moves. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {R : Z}

namespace Prepare

theorem requests (m : ModelsZF D) (hr : R ∈ D) :
    Prepare D (fun _ H => ∀ x ∈ H, ∀ y, pair x y ∈ R → ∃ z ∈ H, pair x z ∈ R) := by
  apply (named m hr).refine_of
  intro Y _ tr H hh c k x a y e
  exact c.request tr (countable_parts hh).2 k a e

theorem splits (m : ModelsZF D) (dc : DC D) (ha : A ∈ D) (hb : B ∈ D) :
    Prepare D (fun _ H => ∀ x ∈ A, ∀ y ∈ B, pair x y ∈ H → x ∈ H ∧ y ∈ H) := by
  let P := fun (_ : Z) (v : Fin 1 → Z) z x => ∃ y ∈ v 0, z = pair x y
  let Q := fun (_ : Z) (v : Fin 1 → Z) z y => ∃ x ∈ v 0, z = pair x y
  have a : Definable P := by intro β g z x; unfold P; firstOrder
  have b : Definable Q := by intro β g z y; unfold Q; firstOrder
  have e := m.product ha hb
  have l := internal_pairs m (m.product e ha) (@a) (v := fun _ => B) (fun _ => hb)
  have r := internal_pairs m (m.product e hb) (@b) (v := fun _ => A) (fun _ => ha)
  apply (both m dc (requests m l) (requests m r)).refine_of
  rintro Y _ _ H _ _ ⟨k,t⟩ x hx y hy h
  have u := pair_mem_prod.mpr ⟨hx,hy⟩
  obtain ⟨p,hp,s⟩ := k _ h x (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u,hx⟩,_,hy,rfl⟩)
  obtain ⟨q,hq,v⟩ := t _ h y (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u,hy⟩,_,hx,rfl⟩)
  obtain ⟨_,_,_,e⟩ := pair_filterPairs.mp s
  obtain ⟨_,_,_,f⟩ := pair_filterPairs.mp v
  exact ⟨(pair_inj.mp e).1.symm ▸ hp,(pair_inj.mp f).2.symm ▸ hq⟩

theorem referee (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (w : Weak.Program D X) :
    Prepare D (fun _ H => w.start.val ∈ H ∩ w.state ∧
      Tape.Available w (H ∩ w.state) (H ∩ X)) := by
  let keys := prod (Positions D X) w.state
  let R := w.rule ∩ prod keys (prod w.state X)
  have hk : keys ∈ D := m.product (positions_in m hx) w.states
  have hr : R ∈ D := m.intersection w.instructions (m.product hk (m.product w.states hx))
  have a := both m dc (naturals m) (both m dc (bound m hk) (bound m (positions_in m hx)))
  have b := both m dc (requests m hr) (splits m dc w.states hx)
  apply (both m dc (named m (m.trans _ w.states w.start.property)) (both m dc a b)).refine_of
  rintro Y _ tr H _ c ⟨q,⟨o,k⟩,req,split⟩
  refine ⟨mem_inter.mpr ⟨q,w.start.property⟩,?_⟩
  intro l r h
  obtain ⟨rh,rs⟩ := mem_inter.mp h
  have sub : H ∩ X ⊆ X := fun _ u => (mem_inter.mp u).2
  have t : posZ l ∈ Positions D X := by rw [← same_pos sub l]; exact position m hx _
  have key := pair_mem_prod.mpr ⟨t,rs⟩
  have pos : Positions D X ∈ Y := k.2
  have lh := c.positions m hx tr pos o sub (fun _ u => (mem_inter.mp u).1) l
  have kh := c.pairing lh rh (tr _ k.1 key)
  obtain ⟨z,hz⟩ := w.total (l.map (incl sub)) ⟨r,rs⟩
  rw [same_pos] at hz
  obtain ⟨u,e⟩ := mem_sep.mp hz
  obtain ⟨v,hv,vi⟩ := req _ kh z (mem_inter.mpr ⟨e,pair_mem_prod.mpr ⟨key,u⟩⟩)
  obtain ⟨ok,p⟩ := mem_inter.mp vi
  obtain ⟨g,hg,x,hx,rfl⟩ := mem_prod.mp (pair_mem_prod.mp p).2
  obtain ⟨gh,xh⟩ := split _ hg _ hx hv
  exact ⟨_,pair_mem_prod.mpr ⟨mem_inter.mpr ⟨gh,hg⟩,mem_inter.mpr ⟨xh,hx⟩⟩,ok⟩

theorem countables (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) :
    Prepare D (fun _ H => ∀ a ∈ H, a ∈ CountableIn D X → a ⊆ H) := by
  let P := fun (_ : Z) (v : Fin 2 → Z) a f => ReadsList (v 0) (v 1) f a
  have e : Definable P := by intro β g a f; unfold P ReadsList ListsAll; firstOrder
  have v : InModel D ![omegaZ,X] := by intro i; fin_cases i; exact m.omega_mem; exact hx
  have k := internal_pairs m (m.product (countable_in m hx)
    (m.power _ (m.product m.omega_mem hx))) (@e) v
  apply (both m dc (naturals m) (requests m k)).refine_of
  rintro Y _ tr H hh c ⟨o,r⟩ a ha h
  obtain ⟨f,hf,u⟩ := list_exists m h
  obtain ⟨g,hg,b⟩ := r _ ha _ (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,hf⟩,u⟩)
  have p : ReadsList omegaZ X g a := (pair_filterPairs.mp b).2
  intro x t
  obtain ⟨i,hi,s⟩ := p.1.2 _ t
  exact c.value tr (countable_parts hh).2 hg (o hi) p.unique s

end Prepare

end
end UniversalDet.TA
