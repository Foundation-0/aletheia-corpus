import Foundations.SimultaneousGeneric

/-! A single ground function suffices for families with a common trace. -/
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

def selectLocal : Rule3 (Fin 4) := fun M v D X z =>
  D ∈ v 0 → X ∈ v 1 → ∃ L ∈ v 1, ∃ B ∈ v 1, ∃ C ∈ v 1,
    ∃ U ∈ M, ∃ a ∈ M, a = pair B C ∧ z = pair L a ∧
      setup M (v 2) (v 3) D X L U B C

theorem select_code : Described3 selectLocal := by
  intro β v d x z
  unfold selectLocal
  iterate 2 apply Expressible.impl (by firstOrder)
  iterate 3 apply Expressible.bounded
  iterate 2 apply Expressible.bound
  iterate 2 apply Expressible.conj (by firstOrder)
  apply setup_code

theorem select_witnesses (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (sk : SupercompactIn M κ) :
    ∃ F ∈ M, ∀ a S : Z, a ∩ rankIn M κ = S → S.IsTransitive →
      Closed (rankIn M κ) F a → ∀ D ∈ a, D ∈ Subtower.opens M κ → Useful M S D := by
  let E := Subtower.opens M κ
  let K := rankIn M κ
  have he := Subtower.opens_mem m.1 sk.2.1.1
  have hk := m.1.rank_mem sk.2.1.1
  have k := Magidor.cut m.1 sk
  have h : InModel M ![E,K,omegaZ,∅] := by
    intro i; fin_cases i; exact he; exact hk; exact m.1.omega_mem; exact m.1.empty
  obtain ⟨F,hf,q⟩ := binary m (m.1.un he hk) hk select_code h (by
    intro D _ X _
    by_cases t : D ∈ E ∧ X ∈ K
    · obtain ⟨L,l,B,b,C,c,r⟩ := localize m sk unb t.1 t.2
      have u := m.1.power _ (low l)
      exact ⟨_,k.ordered l (k.ordered b c),fun _ _ =>
        ⟨_,l,_,b,_,c,_,u,_,low (k.ordered b c),rfl,rfl,(setup_iff m.1 u (low b) (low c)).mpr ⟨rfl,r⟩⟩⟩
    exact ⟨_,k.empty,fun a b => (t ⟨a,b⟩).elim⟩)
  obtain ⟨f,j⟩ := book_iff.mp hf
  refine ⟨_,f,?_⟩
  intro a S e t close D d hd X x
  have i := mem_inter.mp (e ▸ x : X ∈ a ∩ rankIn M κ)
  have l : D ∈ E ∪ K := mem_union.mpr (.inl hd)
  have r : X ∈ E ∪ K := mem_union.mpr (.inr i.2)
  obtain ⟨z,o,_⟩ := j.2 _ (pair_mem_prod.mpr ⟨l,r⟩)
  have hz := (pair_mem_prod.mp (j.1 o)).2
  have w : z ∈ S := e ▸ (mem_inter.mpr ⟨close _ d _ i.1 _ hz o,hz⟩ : z ∈ a ∩ rankIn M κ)
  obtain ⟨L,_,B,b,C,c,U,u,y,_,rfl,rfl,v⟩ := q _ l _ r _ o hd i.2
  exact ⟨_,fst_in t w,_,fst_in t (snd_in t w),_,snd_in t (snd_in t w),
    ((setup_iff m.1 u (low b) (low c)).mp v).2⟩

theorem uniform (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (sk : SupercompactIn M κ) :
    ∃ F ∈ M, ∀ S, Cut M κ S → ∀ p ∈ space M κ, p ∈ S →
      ∃ q ∈ space M κ, relates (Tower.order M κ) q p ∧
      ∀ g, Generic M (space M κ) (Tower.order M κ) g → q ∈ g →
      ∀ a : Z, a ∩ rankIn M κ = S → Closed (rankIn M κ) F a →
      ∀ D ∈ a, D ∈ Subtower.opens M κ → ∃ y ∈ D, y ∈ a ∧ y ∈ g := by
  obtain ⟨F,f,h⟩ := select_witnesses m unb sk
  refine ⟨_,f,?_⟩
  intro S c p hp s
  obtain ⟨q,l,r,t⟩ := trace_master m unb sk c hp s
  refine ⟨_,l,r,?_⟩
  intro g gen j a e w D d hd
  obtain ⟨y,k,v,o⟩ := t _ gen j _ hd (h _ _ e c.2.1 w _ d hd)
  exact ⟨_,k,(mem_inter.mp (e ▸ v : y ∈ a ∩ rankIn M κ)).1,o⟩

end
end UniversalDet.Foundations.Simultaneous
