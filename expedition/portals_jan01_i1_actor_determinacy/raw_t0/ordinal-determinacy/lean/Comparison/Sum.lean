import Comparison.Product

/-! Form the common countably complete measure in D. The two
countable lists are handled in succession. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Square
variable {P Q E : Z}


def rows : Binary (Fin 1) := fun _ v R y => pair (v 0) y ∈ R
theorem rows_code : Definable rows := by intro β g R y; unfold rows; firstOrder

theorem row_mem (m : ModelsZF D) (hi : I ∈ D) (hr : R ∈ D) (hx : x ∈ I) :
    row I R x ∈ powers D I :=
  mem_powers.mpr ⟨section_mem m hi (@rows_code) (v := ![x])
    (by intro j; fin_cases j; exact m.trans _ hi hx) hr,sep_subset⟩

theorem complement (m : ModelsZF D) (hi : I ∈ D) (h : Family D I F)
    (hr : R ∈ D) : major D I F (prod I I \ R) = I \ major D I F R := by
  ext x
  rw [mem_sdiff]
  by_cases hx : x ∈ I
  · obtain ⟨T,t,a⟩ := (isFunc_iff.mp h.2).2.2 _ hx
    have u := measures_iff.mp t
    have eq : row I (prod I I \ R) x = I \ row I R x := by
      ext y
      rw [row,mem_sep,mem_sdiff,pair_mem_prod,mem_sdiff,row,mem_sep]
      tauto
    rw [row_iff h a,row_iff h a,eq,and_iff_right hx]
    exact ⟨fun e k => u.excludes k e,fun k => (u.decides _ (row_mem m hi hr hx)).resolve_left k⟩
  exact iff_of_false (fun t => hx (mem_sep.mp t).1) (fun t => hx t.1)

theorem simultaneously (m : ModelsZF D) (dc : DC D) (hi : I ∈ D)
    (u : IsMeasure D I U) (h : Family D I F) (hs : s ∈ traces D (prod I I)) :
    ∃ p ∈ prod I I, Hits (limit D I U F) s p := by
  have a : powers D (prod I I) ∈ D := m.power _ (m.product hi hi)
  obtain ⟨_,_,_,b,k,l⟩ := Prepare.some_hull m dc (Prepare.both m dc (Prepare.seed a hs)
    (Prepare.sets m a hi (@section_code) (names m hi h)))
  obtain ⟨S,e,v⟩ := u.common m b
  obtain ⟨x,w⟩ := u.nonempty e
  have hx := (u.parts e).2 w
  obtain ⟨T,t,d⟩ := (isFunc_iff.mp h.2).2.2 _ hx
  have z := measures_iff.mp t
  obtain ⟨_,_,_,c,g,r⟩ := Prepare.some_hull m dc (Prepare.both m dc (Prepare.seed a hs)
    (Prepare.sets m a hi (@rows_code) (v := ![x]) (by intro i; fin_cases i; exact m.trans _ hi hx)))
  obtain ⟨Y,y,j⟩ := z.common m c
  obtain ⟨q,hq⟩ := z.nonempty y
  refine ⟨_,pair_mem_prod.mpr ⟨hx,(z.parts y).2 hq⟩,?_⟩
  intro R f o
  obtain ⟨hr,p⟩ := mem_sep.mp o
  have s' : x ∈ major D I F R := v _ (l _ hr (k f)) p w
  have b' : q ∈ row I R x := j _ (r _ hr (g f)) ((row_iff h d).mp s') hq
  exact (mem_sep.mp b').2

theorem limit_measure (m : ModelsZF D) (dc : DC D) (hi : I ∈ D)
    (u : IsMeasure D I U) (h : Family D I F) : IsMeasure D (prod I I) (limit D I U F) := by
  apply from_tests m (m.product hi hi) (limit_mem m hi u h) (by unfold limit; exact sep_subset)
    _ (fun _ t => simultaneously m dc hi u h t)
  intro R hr
  have r := (mem_powers.mp hr).1
  rcases u.decides _ (major_mem m hi h r) with e|e
  · exact Or.inl (mem_sep.mpr ⟨hr,e⟩)
  rw [← complement m hi h r] at e
  exact Or.inr (mem_sep.mpr ⟨mem_powers.mpr ⟨m.difference (m.product hi hi) r,
    fun _ k => (mem_sdiff.mp k).1⟩,e⟩)
end Square

end
end UniversalDet.TA
