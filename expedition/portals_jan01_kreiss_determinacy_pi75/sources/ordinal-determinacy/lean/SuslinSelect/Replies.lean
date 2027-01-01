import SuslinSelect.Strategies

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD

def Run (D : Z) (r : Seat) (s p w : Z) :=
  p ∈ sequences D omegaZ ∧ w ∈ sequences D omegaZ ∧ Describes D s w ∧
    ∀ i ∈ Weak.Device.rounds r D, pair (graphOn i (ev p)) (ev p i) ∈ table D w

theorem runs (m : ModelsZF D) (r : Seat) (a : s ∈ Cantor D) :
    p ∈ responses D r s ↔ ∃ w, Run D r s p w := by
  rw [responses,mem_sep]
  constructor
  · rintro ⟨k,F,_,f,l,g⟩
    obtain ⟨w,q,b,d⟩ := describe_exists m f a l
    exact ⟨_,k,q,b,by rwa [d]⟩
  rintro ⟨w,k,h,b,d⟩
  exact ⟨k,_,(table_fn m).val (stream.mp h).1,table_typed m h,describe m h a b,d⟩

theorem DataLim.natural {f : ℕ → Z} (h : DataLim f x) (k : x ∈ sequences D K)
    (b : Soon fun i => f i ∈ sequences D omegaZ) : x ∈ sequences D omegaZ := by
  obtain ⟨v,l⟩ := stream.mp k
  have w (i) (a : i ∈ omegaZ) : ev x i ∈ omegaZ := by
    obtain ⟨_,g,e⟩ := (b.both (h _ a)).some
    rw [←e]
    exact value (stream.mp g).2 a
  refine stream.mpr ⟨v,?_,l.2⟩
  intro z p
  obtain ⟨i,h,j,_,rfl⟩ := mem_prod.mp (l.1 p)
  exact pair_mem_prod.mpr ⟨h,ev_eq (isFunc_iff.mp l).2.1 p ▸ w _ h⟩

theorem DataLim.history {f : ℕ → Z} (h : DataLim f x) (b : i ∈ omegaZ) :
    Soon (fun n => graphOn i (ev (f n)) = graphOn i (ev x)) := by
  have k := Soon.finite (p := fun j n => ev (f n) j = ev x j) b
    (fun _ e => h _ ((isOrdinal_toZFSet Ordinal.omega0).mem_trans e b))
  refine k.map ?_
  intro n p
  ext z
  rw [mem_graphOn,mem_graphOn]
  exact exists_congr fun j => and_congr_right fun a => by rw [p j a]

theorem run_closed {f g h : ℕ → Z} (m : ModelsZF D) (r : Seat)
    (u : p ∈ sequences D K) (v : w ∈ sequences D K)
    (l : RealLim f s) (q : DataLim g p) (t : DataLim h w)
    (b : Soon fun n => Run D r (f n) (g n) (h n)) : Run D r s p w := by
  have k := q.natural u (b.map fun _ z => z.1)
  have e := t.natural v (b.map fun _ z => z.2.1)
  refine ⟨k,e,?_,?_⟩
  · intro i a j c
    obtain ⟨_,o,d,z⟩ := (b.both ((t _ a).both (l _ (num_mem m a c)))).some
    rw [←d,←z]
    exact o.2.2.1 _ a _ c
  intro i a
  have i' := (mem_sep.mp a).1
  obtain ⟨j,rfl⟩ := omegaZ_cases i'
  have e' : IsFunc (natZ j) omegaZ (graphOn (natZ j) (ev p)) :=
    graph_fn fun _ u => value (stream.mp k).2
      ((isOrdinal_toZFSet Ordinal.omega0).mem_trans u i')
  obtain ⟨o,_,d⟩ := posZ_onto e'
  obtain ⟨n,c,y,z,r'⟩ := (b.both ((q.history i').both
    ((q _ i').both (t _ (natZ_in_omega (Stronger.Cone.code o)))))).some
  have b' := c.2.2.2 _ a
  rw [y,z,←d,table_entry m c.2.1 o,r'] at b'
  rw [←d,table_entry m e o]
  exact b'

end
end VerificationMaster.SuslinSelect
