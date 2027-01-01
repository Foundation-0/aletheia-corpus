import Literature.CodeOrder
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
variable (c : Coding D K)

def swap (m : ModelsZF D) : Coding D K where
  pack := fun z => c.pack (pair (right z) (left z))
  first := c.second
  second := c.first
  pack_fn := by
    have l : Fn D left := by unfold left; model
    have r : Fn D right := by unfold right; model
    exact c.pack_fn.use (by model)
  first_fn := c.second_fn
  second_fn := c.first_fn
  into := fun i a j b => by simp only [left_pair,right_pair]; exact c.into j b i a
  first_at := fun i a j b => by simp only [left_pair,right_pair]; exact c.second_at j b i a
  second_at := fun i a j b => by simp only [left_pair,right_pair]; exact c.first_at j b i a
  first_in := c.second_in
  second_in := c.first_in
  less := fun i a j b => by
    simp only [left_pair,right_pair]
    exact fun x t => (c.less j b i a x t).symm

def Packed (U F N : Z) :=
  ∀ p, Pred D p → (AE N p ↔ AE U fun i => AE (ev F i) fun j => p (c.pack (pair i j)))

theorem pack_measure (m : ModelsZF D) (u : IsMeasure D K U) (f : Family D K K F) :
    ∃ N, IsMeasure D K N ∧ c.Packed U F N := by
  obtain ⟨B,b,r⟩ := rolled m u f
  have e := AE.of_all b (p := fun z => c.pack z ∈ K) fun z hz => by
    obtain ⟨i,a,j,l,rfl⟩ := mem_prod.mp hz
    exact c.into _ a _ l
  refine ⟨_,push_measure m b (dom u) c.pack_fn e,fun p hp => ?_⟩
  exact (push_event m b (dom u) c.pack_fn e hp).trans (r _ (hp.use c.pack_fn))

end Coding

def Marginal (D K N U : Z) (d : Z → Z) :=
  ∀ A ∈ powers D K, A ∈ U ↔ AE N fun z => d z ∈ A

namespace Coding
variable {c : Coding D K}

theorem Packed.marginals (r : c.Packed U F N) (u : IsMeasure D K U)
    (f : Represents D K U V F) :
    Marginal D K N U c.first ∧ Marginal D K N V c.second := by
  have l := c.first_fn
  have s := c.second_fn
  constructor
  · intro A a
    have y := (mem_powers.mp a).1
    rw [r _ (by model)]
    refine Iff.trans (show A ∈ U ↔ AE U fun i => i ∈ A from
      ⟨AE.of_mem,fun t => t.to_mem u a⟩) (AE.congr u ?_)
    intro i b
    refine (AE.const (f.1.atIndex b)).symm.trans (AE.congr (f.1.atIndex b) ?_)
    intro j t
    rw [c.first_at i b j t]
  intro A a
  have y := (mem_powers.mp a).1
  rw [r _ (by model),f.2 _ a]
  apply AE.congr u
  intro i b
  have p := f.1.atIndex b
  refine Iff.trans (show A ∈ ev F i ↔ AE (ev F i) fun j => j ∈ A from
    ⟨AE.of_mem,fun t => t.to_mem p a⟩) (AE.congr p ?_)
  intro j t
  rw [c.second_at i b j t]

end Coding

end ComparisonStep

end
end UniversalDet.Literature
