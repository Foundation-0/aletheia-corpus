import Literature.Presentations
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

variable {j' : Z → Z}

theorem base (w : ModelsZFC W) (lr : IsLR W N) (ad : AD N)
    (t : Theta N K) (b : j' I ∈ K) (a : Initial N (j' I))
    (m : ModelsZF D) (i : I ∈ D) (z : I.Nonempty)
    (p : Pullback.Indexed N) (games : ∀ i ∈ j' I, Pullback.CutTree.Available N i)
    (g : GenericPoints D N I j') :
    (∀ U V, IsMeasure N (j' I) U → IsMeasure N (j' I) V → ProductTest N (j' I) (j' I) U V) ∧
      TA.Square.UAAt N (j' I) := by
  obtain ⟨_,r⟩ := z
  obtain ⟨_,_,_,h,_⟩ := g _ (point_measure m i r)
  have l := reflect_total h (linear w lr ad t b p games g)
  exact of_total lr.1.1 (dependent w lr p) (h.elem.maps i) (t.2.1.mem b) a l

/-- Roadmap with the open geometric and strength inputs visible.
The coordinator separately derives p and small for the specified L(R). -/
theorem assemble (w : ModelsZFC W) (lr : IsLR W N) (ad : AD N)
    (t : Theta N K) (b : j' I ∈ K) (a : Initial N (j' I))
    (m : ModelsZF D) (i : I ∈ D) (z : I.Nonempty)
    (p : Pullback.Indexed N) (games : ∀ i ∈ j' I, Pullback.CutTree.Available N i)
    (g : GenericPoints D N I j')
    (strong : ∀ L ∈ K, j' I ∈ L → Initial N L → Strength N (j' I) L)
    (small : ∀ X ∈ N, X.IsOrdinal → ∀ U, IsMeasure N X U → Reduction.Carried N U) :
    (∀ X ∈ N, X.IsOrdinal → ∀ U V, IsMeasure N X U → IsMeasure N X V → ProductTest N X X U V) ∧
    TA.UA N ∧ OrdinalUA N ∧ ¬ RealUA N ∧ ¬ ArbitraryUA N ∧ MartinPart N :=
  Propagation.from_inputs w lr ad t b a (base w lr ad t b a m i z p games g).2 strong small

end ComparisonStep

end
end UniversalDet.Literature
