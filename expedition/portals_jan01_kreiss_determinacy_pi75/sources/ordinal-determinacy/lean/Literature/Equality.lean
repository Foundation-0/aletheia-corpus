import Literature.Rigidity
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


def Total (D K : Z) :=
  ∀ U V, IsMeasure D K U → IsMeasure D K V → U = V ∨ Ketonen D K U V ∨ Ketonen D K V U

theorem equal (m : ModelsZF D) (dc : DC D) (o : K.IsOrdinal)
    (u : IsMeasure D K U) (v : IsMeasure D K V) (t : Total D K)
    (f : Minimal D K U V F) (g : Minimal D K V U G) (c : Coding D K)
    (n : IsMeasure D K N) (s : c.Packed U F N)
    (w : IsMeasure D K W) (r : (c.swap m).Packed V G W) :
    N = W := by
  obtain ⟨p,q⟩ := s.marginals u f.1
  obtain ⟨a,b⟩ := r.marginals v g.1
  exact (t _ _ n w).resolve_right fun k =>
    k.elim (Coding.least m dc o v g r w n q p) (Coding.least m dc o u f s n w b a)

theorem coupling (m : ModelsZF D) (u : IsMeasure D K U) (v : IsMeasure D K V)
    (f : Family D K K F) (g : Family D K K G) (c : Coding D K)
    (s : c.Packed U F N) (r : (c.swap m).Packed V G N) : Coupling D K K U V F G := by
  refine ⟨f,g,?_⟩
  intro E e
  have a := (mem_powers.mp e).1
  have b := c.first_fn
  have d := c.second_fn
  let p := fun z => pair (c.first z) (c.second z) ∈ E
  have hp : Pred D p := by unfold p; model
  unfold Law
  refine Iff.trans (AE.congr u ?_) (((s p hp).symm.trans (r p hp)).trans (AE.congr v ?_))
  · intro i hi
    refine AE.congr (f.atIndex hi) ?_
    intro j hj
    simp only [p,c.first_at i hi j hj,c.second_at i hi j hj]
  intro j hj
  refine AE.congr (g.atIndex hj) ?_
  intro i hi
  simp only [p,Coding.swap,left_pair,right_pair,c.first_at i hi j hj,c.second_at i hi j hj]

/-- The direction of Goldberg 3.8 needed at the uncountable initial
base of the positive comparison argument. -/
theorem of_total (m : ModelsZF D) (dc : DC D) (k : K ∈ D)
    (o : K.IsOrdinal) (a : Initial D K) (t : Total D K) :
    (∀ U V, IsMeasure D K U → IsMeasure D K V → ProductTest D K K U V) ∧
    TA.Square.UAAt D K := by
  have all (U V) (u : IsMeasure D K U) (v : IsMeasure D K V) : ProductTest D K K U V := by
    obtain ⟨c⟩ := has_coding m k o a
    obtain ⟨F,f⟩ := minimal m dc o u v
    obtain ⟨G,g⟩ := minimal m dc o v u
    obtain ⟨N,n,s⟩ := c.pack_measure m u f.1.1
    obtain ⟨W,w,r⟩ := (c.swap m).pack_measure m v g.1.1
    obtain rfl := equal m dc o u v t f g c n s w r
    exact ⟨_,_,coupling m u v f.1.1 g.1.1 c s r⟩
  exact ⟨all,(ua_at_iff m k).mpr fun _ _ u v => square_of_test m u v (all _ _ u v)⟩

end ComparisonStep

end
end UniversalDet.Literature
