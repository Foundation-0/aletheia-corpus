import Literature.Expansion
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 230000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}

namespace Point
variable (r : Point D I U P H Y x)
include r


theorem read_at (a : F ∈ H) (f : IsFunc (Cantor D) L F)
    (l : L ∈ H) (o : L.IsOrdinal) (m : maps D I L ∈ H) :
    ∃ G ∈ H, IsFunc I L G ∧ ev F x = ev G (ev P x) := by
  obtain ⟨A,y,b,t⟩ := r.meets _ (r.toRoom.options a l m) (r.toRoom.option_dense a f l o)
  have p : Expressible (fun _ (v : Option (Fin 6) → Z) =>
    v none ∈ v (some 0) ∧ Matches (v (some 1)) (v (some 2)) (v none)
      (v (some 3)) (v (some 4)) (v (some 5))) := by unfold Matches; firstOrder
  obtain ⟨g,u,v⟩ := (mem_sep.mp b).2
  obtain ⟨G,j,e,w⟩ := r.hull.reflect p ![maps D I L,P,F,I,L,A]
    (by intro j; fin_cases j; exact m; exact r.mapH; exact a; exact r.ordH; exact l; exact y)
    ⟨_,r.hull.trans _ (r.hull.sub m) u,u,v⟩
  have h := (maps_iff.mp e).2
  exact ⟨G,j,h, (read_iff r.fn f h
    (mem_powers.mp (mem_sep.mp (mem_sep.mp b).1).1).2).mp w _ t⟩



end Point

end Fusion

end
end UniversalDet.Literature
