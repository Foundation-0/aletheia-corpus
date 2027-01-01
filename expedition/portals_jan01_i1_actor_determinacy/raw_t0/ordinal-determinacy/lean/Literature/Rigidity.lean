import Literature.Average
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace ComparisonStep
open Propagation
variable {S T E R' U' V' : Z}


theorem split_event (m : ModelsZF D) (u : IsMeasure D K U) {p q : Z → Prop} (h : Pred D p)
    (e : AE U fun z => p z ∨ q z) : AE U p ∨ AE U q := by
  by_cases a : AE U p
  · exact .inl a
  exact .inr ((e.and u (AE.other a m u h)).mono u fun _ _ t => t.1.resolve_left t.2)

def Minimal (D K U V F : Z) := Represents D K U V F ∧
  ∀ G, Represents D K U V G → ¬ Drops D K U F G

namespace Coding
variable {c : Coding D K}

def Earlier (c : Coding D K) (G i j : Z) (d : Z → Z) (a : Z) :=
  AE (ev G (c.pack (pair i j))) fun x => d x ∈ a

theorem dichotomy (m : ModelsZF D) (u : IsMeasure D K U)
    (f : Family D K K F) (g : Family D K K G)
    (s : c.Packed U F N) (lt : AE N fun z => z ∈ ev G z) :
    (AE U fun i => AE (ev F i) fun j => c.Earlier G i j c.first i) ∨
    (AE U fun i => AE (ev F i) fun j => c.Earlier G i j c.second j) := by
  have k := dom u
  have y := f.1
  have z := g.1
  have a := c.first_fn
  have b := c.pack_fn
  apply split_event m u (by unfold Earlier; model)
  refine ((s _ (by model)).mp lt).mono u ?_
  intro i r e
  have d := m.trans _ k r
  apply split_event m (f.atIndex r) (by unfold Earlier; model)
  refine e.mono (f.atIndex r) ?_
  intro j t w
  have v := g.atIndex (c.into _ r _ t)
  apply split_event m v (by model)
  exact ⟨_,w,c.less _ r _ t⟩

theorem first_rigid (m : ModelsZF D) (o : K.IsOrdinal) (u : IsMeasure D K U)
    (f : Family D K K F) (g : Family D K K G)
    (l : Represents D K U U (c.projection c.first F G)) :
    ¬ AE U fun i => AE (ev F i) fun j => c.Earlier G i j c.first i := by
  intro bad
  have k := dom u
  apply no_loop m o u (measures_internal m k)
  refine (characterize m o u u).mpr ⟨_,l,bad.mono u ?_⟩
  intro i b t
  have a : i ∈ powers D K := mem_powers.mpr ⟨m.trans _ k b,o.subset_of_mem b⟩
  exact (project_mem m k f g c.first_fn c.first_in b a).mpr t

theorem second_rigid (m : ModelsZF D) (dc : DC D) (o : K.IsOrdinal) (u : IsMeasure D K U)
    (f : Minimal D K U V F) (g : Family D K K G)
    (l : Represents D K U V (c.projection c.second F G)) :
    ¬ AE U fun i => AE (ev F i) fun j => c.Earlier G i j c.second j := by
  intro bad
  apply f.2 _ l
  have k := dom u
  apply bad.mono u
  intro i b t
  have w := f.1.1.atIndex b
  have p := l.1.atIndex b
  apply to_minimum m dc k o p w
  apply (characterize m o w p).mpr
  rw [projection,ev_graph b]
  have r := c.fibre_family c.second m k g c.second_fn c.second_in b
  refine ⟨_,(average m w r).2,t.mono w ?_⟩
  intro j h e
  rw [fibre,ev_graph h]
  exact (push_iff (mem_powers.mpr ⟨m.trans _ k h,o.subset_of_mem h⟩)).mpr e

theorem least (m : ModelsZF D) (dc : DC D) (o : K.IsOrdinal) (u : IsMeasure D K U)
    (f : Minimal D K U V F) (s : c.Packed U F N) (n : IsMeasure D K N)
    (y : IsMeasure D K Y) (p : Marginal D K Y U c.first) (q : Marginal D K Y V c.second) :
    ¬ Ketonen D K Y N := by
  intro e
  obtain ⟨G,g,t⟩ := (characterize m o n y).mp e
  have l := project m u f.1.1 s n y g c.first_fn c.first_in p
  have r := project m u f.1.1 s n y g c.second_fn c.second_in q
  exact (dichotomy m u f.1.1 g.1 s t).elim (first_rigid m o u f.1.1 g.1 l)
    (second_rigid m dc o u f g.1 r)

end Coding

end ComparisonStep

end
end UniversalDet.Literature
