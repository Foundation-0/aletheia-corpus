import Foundations.SimultaneousDiagonal

/-! A bounded certificate for the dense-set traces that can
be met simultaneously. -/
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

def setup (M o e D X L U B C : Z) :=
  (∀ x ∈ L, ∀ y ∈ x, y ∈ L) ∧ e ∈ L ∧ (∀ x ∈ L, ∀ y ∈ L, pair x y ∈ L) ∧
  X ∈ L ∧ PowerStep M L U ∧
  ClubCode.Club M o U B ∧ ClubCode.Club M o U C ∧
  (∀ b ∈ C, e ∈ b ∧
    (∀ x ∈ b, x ∈ L → ∀ y ∈ b, y ∈ L → pair x y ∈ b) ∧
    ∀ f ∈ b, UniqueValues f → ∀ x ∈ b, ∀ y ∈ L, pair x y ∈ f → y ∈ b) ∧
  ∀ a ∈ B, ∃ b ∈ C, EndExtends L a b ∧ ∃ p ∈ D, p ∈ L ∧ Captures M b p

theorem setup_code (o e d x l u i j : ι) :
    Expressible (fun W v => setup W (v o) (v e) (v d) (v x) (v l) (v u) (v i) (v j)) := by
  unfold setup PowerStep EndExtends Captures Restricts
  iterate 5 apply Expressible.conj (by firstOrder)
  apply Expressible.conj (ClubCode.club_code _ _ _)
  apply Expressible.conj (ClubCode.club_code _ _ _)
  apply Expressible.conj
  · apply Expressible.boundedAll
    apply Expressible.conj (by firstOrder)
    apply Expressible.conj (by firstOrder)
    apply Expressible.boundedAll
    apply Expressible.impl (Search.Code.Collapse.unique_expressible _)
    firstOrder
  firstOrder

theorem setup_iff (m : ModelsZF M) (hu : U ∈ M) (hb : B ∈ M) (hc : C ∈ M) :
    setup M omegaZ ∅ D X L U B C ↔ U = ambient M L ∧ Local M D X L B C := by
  unfold setup
  rw [power_iff m hu,ClubCode.club m hu hb,ClubCode.club m hu hc]
  constructor
  · rintro ⟨t,e,p,x,rfl,b,c,r,q⟩
    refine ⟨rfl,t,e,?_,x,b,c,?_,?_⟩
    · intro z h
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp h
      exact p _ hx _ hy
    · intro a h
      obtain ⟨z,i,j⟩ := r _ h
      refine ⟨z,?_,j⟩
      intro u k
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp k
      obtain ⟨l,d⟩ := mem_inter.mp hx
      obtain ⟨f,g⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨i _ l d _ f g,p _ d _ g⟩
    intro a h
    obtain ⟨u,i,j,y,hy,l,v⟩ := q _ h
    exact ⟨_,i,j,_,mem_inter.mpr ⟨hy,l⟩,v⟩
  rintro ⟨rfl,h⟩
  refine ⟨h.trans,h.empty,fun _ k _ l => h.pairs (pair_mem_prod.mpr ⟨k,l⟩),
    h.contains,rfl,h.starts,h.answers,?_,?_⟩
  · intro b hb
    obtain ⟨e,t,u⟩ := h.ready _ hb
    exact ⟨e,fun _ x k _ y l => (mem_inter.mp (t
      (pair_mem_prod.mpr ⟨mem_inter.mpr ⟨x,k⟩,mem_inter.mpr ⟨y,l⟩⟩))).1,u⟩
  intro a ha
  obtain ⟨b,hb,e,p,hp,c⟩ := h.next _ ha
  exact ⟨_,hb,e,_,(mem_inter.mp hp).1,(mem_inter.mp hp).2,c⟩

end
end UniversalDet.Foundations.Simultaneous
