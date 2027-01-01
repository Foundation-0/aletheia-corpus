import Boundary.Factor
import Boundary.Tower
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Forcing

theorem Upper.reflect {N : Type 1} {R : N → N → Prop} {r : Raw D I U} (a : Upper R r)
    (b c : Unary D) :
    (a.arrow b = a.arrow c ↔ Same U b c) ∧ (R (a.arrow b) (a.arrow c) ↔ Belongs U b c) := by
  have t (p : Z → Prop) : r.test (fun i _ => p i) ↔ AE U p :=
    AE.by_agreement r.base (r.good.mono r.base fun _ _ k => AE.const k)
  exact ⟨(a.eq _ _).trans (t (fun i => b i = c i)),(a.mem _ _).trans (t (fun i => b i ∈ c i))⟩

theorem square_internal (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V) :
    Square D I J U V ↔ Internal D I J U V :=
  (square_iff m u v).trans (internal_iff m u v).symm

theorem tower_square (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    {K : Z} (k : OmegaOne D K) (hi : i ∈ D) (o : i.IsOrdinal) (a : j ∈ i) :
    let X := level D K j
    let Y := level D K i
    let P := fun t => t ∩ X
    Projects D (CountableIn D X) (CountableIn D Y) (quasi D X) (quasi D Y) P ∧
    ¬ Square D (CountableIn D X) (CountableIn D Y) (quasi D X) (quasi D Y) ∧
    ¬ Disintegrates D (CountableIn D X) (CountableIn D Y) (quasi D X) (quasi D Y) P := by
  obtain ⟨t,b,_,d⟩ := pair_failure m dc ta k hi o a
  exact ⟨t,fun h => b (h.to_internal m),d⟩


end
end UniversalDet.Boundary

