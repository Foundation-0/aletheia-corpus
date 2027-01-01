import Literature.Options
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}


/-- The closed limit part of a scale. The convergence test uses sequences in D. -/
def Tracks (D L A F : Z) := IsFunc omegaZ (maps D (Cantor D) L) F ∧
  ∀ x ∈ Cantor D, ∀ z ∈ D, IsFunc omegaZ (Cantor D) z → Approaches z x →
    (∃ n : ℕ, ∀ k : ℕ, n ≤ k → ev z (natZ k) ∈ A) →
    (∀ i ∈ omegaZ, ∃ v ∈ L, ∃ n : ℕ, ∀ k : ℕ, n ≤ k →
      ev (ev F i) (ev z (natZ k)) = v) → x ∈ A

def Scales (D L C T : Z) := refines C T ∧ ∀ A ∈ C, ∀ F, pair A F ∈ T → Tracks D L A F

theorem Room.intersection (r : Room D I U P H Y) (ad : AD D)
    (s : Scales D L (pos D U P) T) (l : L ∈ H) (o : L.IsOrdinal) (m : maps D I L ∈ H)
    (q : Chain D (pos D U P) H T Q) :
    ∀ n : ℕ, target Q ∈ ev Q (natZ n) := by
  obtain ⟨b,i,z,d,f,w⟩ := thread r.zf ad r.base (r.prior r.mapH) q
  have a := r.approaches q (fun n => (w n).1)
  intro n
  obtain ⟨F,h,e⟩ := q.2.2.2.1 n
  obtain ⟨g,y⟩ := s.2 _ (q.at_time n) _ e
  apply y _ (target_real r.zf q.1) _ d f a ⟨n,fun k j => q.down j (w k).1⟩
  intro j u
  obtain ⟨k,G,_,b',t⟩ := r.read q (entry_ev r.hull h (r.basic u) g u)
    (maps_iff.mp (value g u)).2 l o m
  refine ⟨_,value b' i,k,fun v j => ?_⟩
  rw [t _ (q.down j (w v).1),(w v).2]

def Meets (D C H x : Z) :=
  ∀ E ∈ H, E ∈ dense D C → ∃ A ∈ H, A ∈ E ∧ x ∈ A

theorem Room.point (r : Room D I U P H Y) (ad : AD D) (dc : DC D)
    (hh : H ∈ CountableIn D Y) (s : Scales D L (pos D U P) T)
    (t : T ∈ H) (l : L ∈ H) (o : L.IsOrdinal) (m : maps D I L ∈ H)
    (a : Cantor D ∈ H) (e : im (Cantor D) (ev P) = I) :
    ∃ x ∈ Cantor D, Meets D (pos D U P) H x := by
  have c : Cantor D ∈ pos D U P := by
    refine mem_sep.mpr ⟨mem_powers.mpr ⟨cantor_mem r.zf,fun _ t => t⟩,?_⟩
    rw [e]
    exact r.base.unit
  obtain ⟨Q,q⟩ := chain r.zf dc r.old r.hull hh r.cond t s.1 c a
  have j := r.intersection ad s l o m q
  refine ⟨_,target_real r.zf q.1,fun E y z => ?_⟩
  obtain ⟨n,A,h,v,w⟩ := q.2.2.2.2 _ y z
  exact ⟨_,h,v,w (j n)⟩

end Fusion

end
end UniversalDet.Literature
