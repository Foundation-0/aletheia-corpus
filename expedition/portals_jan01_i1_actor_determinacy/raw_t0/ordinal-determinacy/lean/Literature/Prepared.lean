import Literature.Stages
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
open Pullback.CutTree
namespace Narrow


/-- Local inputs to the base construction. The ordinal bound may depend on U. -/
def Input (D I U : Z) := ∃ P ∈ D, IsFunc (Cantor D) I P ∧ im (Cantor D) (ev P) = I ∧
  Uniform D U P ∧ ∃ L ∈ D, L.IsOrdinal ∧ ∃ T ∈ D, Scales D L (pos D U P) T

theorem prepare (m : ModelsZF D) (ad : AD D) (dc : DC D) (idx : Pullback.Indexed D)
    (u : IsMeasure D I U) (r : Input D I U) :
    Prepare D (fun Y H => U ∈ H ∧ (Hull H Y → ∃ P x, Point D I U P H Y x)) := by
  obtain ⟨P,p,f,e,d,L,l,o,T,t,s⟩ := r
  have i := dom u
  have c := cantor_mem m
  have k := pos_old m u.internal p
  have a := (Prepare.both m dc (Prepare.named m u.internal)
      (Prepare.both m dc (Prepare.named m p)
      (Prepare.both m dc (Prepare.named m i)
      (Prepare.both m dc (Prepare.named m k)
      (Prepare.both m dc (Prepare.named m (m.power _ k))
      (Prepare.both m dc (Prepare.named m m.omega_mem)
      (Prepare.both m dc (Prepare.named m c)
      (Prepare.both m dc (Prepare.named m l)
      (Prepare.both m dc (Prepare.named m t)
      (Prepare.named m (maps_old m i l)))))))))))
  apply a.refine_of
  rintro Y y _ H h _ ⟨hu,hp,hi,r,b,z,v,w,j,g⟩
  refine ⟨hu,fun q => ?_⟩
  have room : Room D I U P H Y := ⟨m,u,y,q,hp,f,hi,r,q.sub b,z⟩
  obtain ⟨x,a,t'⟩ := room.point ad dc h s j w o g v e
  exact ⟨_,_,room,a,t',v,d,collection_of_indexed m idx⟩

theorem total (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (b : I ∈ K) (idx : Pullback.Indexed D)
    (g : ∀ i ∈ I, Available D i) (p : ∀ U, IsMeasure D I U → Input D I U) :
    ComparisonStep.Total D I := by
  intro U V u v
  have m := lr.1.1
  have dc := ComparisonStep.dependent w lr idx
  have i := dom u
  obtain ⟨_,_,_,e,F,f,r,_⟩ := Reduction.indices w lr ad t b (u.nonempty u.unit)
  obtain ⟨X,k,j⟩ := bound_exists m dc i f
  have a := Prepare.both m dc (Language.context m dc i (t.2.1.mem b))
    (Prepare.both m dc (data_early m dc i e f r k j)
    (Prepare.both m dc (prepare m ad dc idx u (p _ u)) (prepare m ad dc idx v (p _ v))))
  obtain ⟨Y,_,_,_,_,_,⟨H,h,s,y⟩,q⟩ := Language.elementary_stage m dc i a
  obtain ⟨c,d,⟨hu,x⟩,hv,z⟩ := q _ h s y
  obtain ⟨_,_,x⟩ := x y
  obtain ⟨_,_,z⟩ := z y
  exact compare w lr.1 x z (c y) d hu hv g

theorem base (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (b : I ∈ K) (a : Propagation.Initial D I) (idx : Pullback.Indexed D)
    (g : ∀ i ∈ I, Available D i) (p : ∀ U, IsMeasure D I U → Input D I U) :
    (∀ U V, IsMeasure D I U → IsMeasure D I V → ProductTest D I I U V) ∧
      TA.Square.UAAt D I :=
  ComparisonStep.of_total lr.1.1 (ComparisonStep.dependent w lr idx)
    (lr.1.1.trans _ t.1 b) (t.2.1.mem b) a (total w lr ad t b idx g p)

theorem assemble (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (b : I ∈ K) (a : Propagation.Initial D I) (idx : Pullback.Indexed D)
    (g : ∀ i ∈ I, Available D i) (p : ∀ U, IsMeasure D I U → Input D I U)
    (strong : ∀ L ∈ K, I ∈ L → Propagation.Initial D L → Propagation.Strength D I L)
    (small : ∀ X ∈ D, X.IsOrdinal → ∀ U, IsMeasure D X U → Reduction.Carried D U) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
    TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D :=
  Propagation.from_inputs w lr ad t b a (base w lr ad t b a idx g p).2 strong small

end Narrow

end Fusion

end
end UniversalDet.Literature
