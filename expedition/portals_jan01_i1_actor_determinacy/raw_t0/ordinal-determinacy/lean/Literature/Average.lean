import Literature.Packed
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

namespace Coding
variable (c : Coding D K) (d : Z → Z)

def fibre (G i : Z) := graphOn K fun j => push D K (ev G (c.pack (pair i j))) d

def projection (F G : Z) := graphOn K fun i => avg D K (ev F i) (c.fibre d G i)

theorem fibre_fn (m : ModelsZF D) (k : K ∈ D) (g : G ∈ D) (hd : Fn D d) :
    Fn D (c.fibre d G) := by
  have p := m.power _ k
  have h := c.pack_fn
  unfold fibre push
  model

theorem fibre_family (m : ModelsZF D) (k : K ∈ D) (g : Family D K K G) (hd : Fn D d)
    (r : ∀ z ∈ K, d z ∈ K) (b : i ∈ K) : Family D K K (c.fibre d G i) := by
  refine ⟨(c.fibre_fn d m k g.1 hd).val (m.trans _ k b),graph_fn ?_⟩
  intro j y
  have e := g.atIndex (c.into _ b _ y)
  exact measures_iff.mpr (push_measure m e k hd (.of_all e r))

variable {c d}

theorem projection_family (m : ModelsZF D) (k : K ∈ D) (f : Family D K K F)
    (g : Family D K K G) (hd : Fn D d) (r : ∀ z ∈ K, d z ∈ K) :
    Family D K K (c.projection d F G) := by
  have p := m.power _ k
  have y := f.1
  have t := g.1
  have z := c.pack_fn
  apply family_graph m k
  · unfold avg
    model
  intro i b
  exact (average m (f.atIndex b) (c.fibre_family d m k g hd r b)).1

theorem project_mem (m : ModelsZF D) (k : K ∈ D) (f : Family D K K F)
    (g : Family D K K G) (hd : Fn D d) (r : ∀ z ∈ K, d z ∈ K) (b : i ∈ K)
    (a : A ∈ powers D K) :
    A ∈ ev (c.projection d F G) i ↔
      AE (ev F i) fun j => AE (ev G (c.pack (pair i j))) fun l => d l ∈ A := by
  rw [projection,ev_graph b]
  have v := average m (f.atIndex b) (c.fibre_family d m k g hd r b)
  rw [v.2.2 _ a]
  apply AE.congr (f.atIndex b)
  intro j t
  rw [fibre,ev_graph t,push_iff a]

theorem project (m : ModelsZF D) (u : IsMeasure D K U)
    (f : Family D K K F) (s : c.Packed U F N) (n : IsMeasure D K N)
    (y : IsMeasure D K Y) (g : Represents D K N Y G)
    (hd : Fn D d) (r : ∀ z ∈ K, d z ∈ K) (l : Marginal D K Y V d) :
    Represents D K U V (c.projection d F G) := by
  have k := dom u
  have q := g.1.1
  refine ⟨projection_family m k f g.1 hd r,?_⟩
  intro A a
  have a' := (mem_powers.mp a).1
  rw [l _ a,g.event_iff m n y (by model),s _ (by model)]
  exact AE.congr u fun i b => (project_mem m k f g.1 hd r b a).symm

end Coding

end ComparisonStep

end
end UniversalDet.Literature
