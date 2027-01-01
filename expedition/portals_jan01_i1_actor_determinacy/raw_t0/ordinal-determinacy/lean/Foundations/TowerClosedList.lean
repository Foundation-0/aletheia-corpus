import Foundations.TowerLiftList

/-! A club of samples simultaneously closed under every operation
from a ground countable list. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

def Closes (R W a : Z) := ∀ F ∈ R, Closed W F a

def joint (M W R : Z) := (CountableIn M W).sep (Closes R W)

theorem joint_mem (m : ModelsZF M) (hw : W ∈ M) (hr : R ∈ M) :
    joint M W R ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) => Closes (v (some 0)) (v (some 1)) (v none)) := by
    unfold Closes
    apply Expressible.boundedAll
    exact closed_code _ _ _
  exact e.sep m (countable_in m hw) ![R,W] (by intro i; fin_cases i; exact hr; exact hw)

theorem closure_list (m : ModelsZFC M) (hw : W ∈ M) (hr : R ∈ CountableIn M (ops M W)) :
    ∃ D ∈ CountableIn M ((CountableIn M W).powerset ∩ M),
      ∀ C, C ∈ D ↔ ∃ F ∈ R, C = closures M W F := by
  let V := CountableIn M W
  let H := V.powerset ∩ M
  have hv := countable_in m.1 hw
  have hh := m.1.power _ hv
  obtain ⟨r,s⟩ := countable_parts hr
  let T : Forcing.Binary (Fin 2) := fun _ v F C =>
    (∀ a ∈ C, a ∈ v 0) ∧ ∀ a ∈ v 0, a ∈ C ↔ Closed (v 1) F a
  have code : Definable T := by
    intro β v f c
    unfold T
    apply Expressible.conj (by firstOrder)
    apply Expressible.boundedAll
    exact (Expressible.member _ _).iff (closed_code _ _ _)
  have e : InModel M ![V,W] := by intro i; fin_cases i; exact hv; exact hw
  have spec (F C : Z) : T M ![V,W] F C ↔ C = closures M W F := by
    constructor
    · rintro ⟨a,b⟩
      ext x
      exact ⟨fun q => mem_sep.mpr ⟨a _ q,(b _ (a _ q)).mp q⟩,
        fun q => (b _ (mem_sep.mp q).1).mpr (mem_sep.mp q).2⟩
    rintro rfl
    exact ⟨fun _ t => (mem_sep.mp t).1,fun _ a => mem_sep.trans (and_iff_right a)⟩
  obtain ⟨G,hg,g,k⟩ := Omega.select m r hh (relation_mem m.1 code e r hh) (by
    intro F l
    have c := closures_club m hw (s l)
    have t : closures M W F ∈ H := mem_inter.mpr ⟨mem_powerset.mpr c.domain,c.member⟩
    exact ⟨_,t,relation_iff.mpr ⟨l,t,(spec _ _).mpr rfl⟩⟩)
  have eq {f y} (t : pair f y ∈ G) := (spec f y).mp (relation_iff.mp (k t)).2.2
  refine ⟨values R H G,count_of_lists m.1 (values_mem m.1 r hh hg) (fun _ z => (mem_sep.mp z).1)
    (values_list m.1 r hh hg (lists_of_count m.1 hr) (isFunc_unique g)),?_⟩
  intro C
  constructor
  · intro h
    obtain ⟨f,l,t⟩ := (mem_sep.mp h).2
    exact ⟨_,l,eq t⟩
  rintro ⟨f,l,rfl⟩
  obtain ⟨y,t,_⟩ := g.2 _ l
  rw [← eq t]
  exact mem_sep.mpr ⟨(pair_mem_prod.mp (g.1 t)).2,_,l,t⟩

theorem joint_club (m : ModelsZFC M) (hw : W ∈ M) (hr : R ∈ CountableIn M (ops M W)) :
    ClosedUnbounded M W (joint M W R) := by
  obtain ⟨r,s⟩ := countable_parts hr
  refine ⟨joint_mem m.1 hw r,by unfold joint; exact sep_subset,?_,?_⟩
  · obtain ⟨D,hd,k⟩ := closure_list m hw hr
    obtain ⟨C,c,t⟩ := common_club m hw hw hd (by
      intro B h
      obtain ⟨f,l,rfl⟩ := (k _).mp h
      exact closures_club m hw (s l))
    intro a ha
    obtain ⟨b,hb,i⟩ := c.cofinal _ ha
    obtain ⟨z,_,rfl,h⟩ := t _ hb
    exact ⟨_,mem_sep.mpr ⟨c.domain hb,fun f l =>
      (mem_sep.mp (h _ ((k _).mpr ⟨_,l,rfl⟩))).2⟩,i⟩
  intro f hf k inc
  have v n := (mem_sep.mp (k n)).1
  refine mem_sep.mpr ⟨count_chain m hw f hf v,?_⟩
  intro G h
  exact (mem_sep.mp ((closures_club m hw (s h)).closed f hf
    (fun n => mem_sep.mpr ⟨v n,(mem_sep.mp (k n)).2 _ h⟩) inc)).2

end
end UniversalDet.Foundations.Tower
