import SieveInventory
import TransportBinary

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}


namespace Real
open Cutoffs
local notation "Bin" => (natZ 2)

def group (W d : Z) := (sequences W Bin).sep fun y => degree W (subset y) = d
def ideal (W s : Z) := ⋃₀ (im s fun y => degree W (subset y))
def quotientSpace (W : Z) := im (degrees W) (group W)

theorem group_fn (m : ModelsZF W) : Fn W (group W) := by
  have h := (binary m).right
  have f := (binary m).invFn
  have d := Machine.degree_fn m
  unfold group Fn
  apply Tm.sep m (Tm.const h)
  exact (d.use (f.use (Tm.var none))).eq (Tm.var (some ()))

theorem ideal_fn (m : ModelsZF W) : Fn W (ideal W) := by
  have f := (binary m).invFn
  have d := Machine.degree_fn m
  unfold ideal Fn
  apply Tm.union m
  apply Tm.image m (Tm.var ())
  exact d.use (f.use (Tm.var none))

theorem degree_old (m : ModelsZF W) : degrees W ∈ W :=
  im_mem m (cantor_mem m) (Machine.degree_fn m)

theorem cancel (m : ModelsZF W) {d : Z} (a : d ∈ degrees W) :
    ideal W (group W d) = d := by
  ext z
  rw [ideal,mem_sUnion]
  constructor
  · rintro ⟨y,b,t⟩
    obtain ⟨x,c,rfl⟩ := im_iff.mp b
    exact (mem_sep.mp c).2 ▸ t
  · intro b
    obtain ⟨x,hx,rfl⟩ := im_iff.mp a
    have e := binary m
    exact ⟨_,im_iff.mpr ⟨_,mem_sep.mpr ⟨e.forward x hx,by rw [e.cancel x hx]⟩,by rw [e.cancel x hx]⟩,b⟩

theorem iso (m : ModelsZF W) :
    Correspondence W (degrees W) (quotientSpace W) (group W) (ideal W) := by
  have a := degree_old m
  refine ⟨a,im_mem m a (group_fn m),group_fn m,ideal_fn m,
    fun _ h => im_iff.mpr ⟨_,h,rfl⟩,?_,fun _ h => cancel m h,?_⟩
  · intro _ h
    obtain ⟨d,a,rfl⟩ := im_iff.mp h
    rw [cancel m a]
    exact a
  · intro _ h
    obtain ⟨d,a,rfl⟩ := im_iff.mp h
    rw [cancel m a]

def Correct := ∀ x y : Z, Sieve.reducible (stream x) (stream y) ↔ Computes y x

theorem class_iff (m : ModelsZF W) (h : Correct) (hx : x ∈ Cantor W) :
    Sieve.collect (group W (degree W x)) (fun y => y ∈ sequences W Bin ∧
      Sieve.reducible (stream x) y ∧ Sieve.reducible y (stream x)) := by
  intro y
  rw [group,mem_sep]
  apply and_congr_right
  intro hy
  have e := binary m
  have k := e.back _ hy
  generalize eq : subset y = z at *
  have r := e.reverse y hy
  rw [eq] at r
  rw [←r,h,h]
  exact eq_comm.trans (degree_equiv hx k)

theorem classes (m : ModelsZF W) (h : Correct) :
    Sieve.degrees (Sieve.inside W) (sequences W Bin) (quotientSpace W) := by
  have e := binary m
  have d := iso m
  refine ⟨d.right,?_⟩
  intro B
  constructor
  · intro k
    have b := m.trans _ d.right k
    obtain ⟨s,a,rfl⟩ := im_iff.mp k
    obtain ⟨x,u,rfl⟩ := im_iff.mp a
    exact ⟨b,_,e.forward x u,class_iff m h u⟩
  · rintro ⟨_,y,k,t⟩
    have b := class_iff m h (e.back _ k)
    rw [e.reverse y k] at b
    have eq : B = group W (degree W (subset y)) := ZFSet.ext fun i => (t i).trans (b i).symm
    exact im_iff.mpr ⟨_,im_iff.mpr ⟨_,e.back _ k,rfl⟩,eq.symm⟩

theorem above (m : ModelsZF W) (h : Correct) (hx : x ∈ Cantor W) (a : I ∈ degrees W) :
    (∃ y ∈ group W I, Sieve.reducible (stream x) y) ↔ x ∈ I := by
  have e := binary m
  constructor
  · rintro ⟨y,b,r⟩
    obtain ⟨t,p⟩ := mem_sep.mp b
    rw [←e.reverse y t] at r
    rw [←p]
    exact mem_sep.mpr ⟨hx,(h _ _).mp r⟩
  · intro k
    obtain ⟨z,b,rfl⟩ := im_iff.mp a
    exact ⟨_,mem_sep.mpr ⟨e.forward _ b,by rw [e.cancel _ b]⟩,(h _ _).mpr (mem_sep.mp k).2⟩

def measure (W : Z) := push W (quotientSpace W) (martin W) (group W)
theorem cones (m : ModelsZF W) (h : Correct) (v : IsMeasure W (degrees W) (martin W)) :
    Sieve.martin (Sieve.inside W) (sequences W Bin) (quotientSpace W) (measure W) := by
  have e := binary m
  have d := iso m
  refine ⟨(d.push m v).internal,?_⟩
  intro B
  constructor
  · intro k
    unfold measure push at k
    obtain ⟨b,t⟩ := mem_sep.mp k
    obtain ⟨x,hx,p⟩ := martin_base t
    refine ⟨(mem_powers.mp b).1,fun _ a => (mem_powers.mp b).2 a,_,e.forward _ hx,?_⟩
    intro s hs
    obtain ⟨i,a,rfl⟩ := im_iff.mp hs
    exact fun z => p _ a ((above m h hx a).mp z)
  · rintro ⟨hb,b,y,k,t⟩
    have l := e.back _ k
    rw [←e.reverse y k] at t
    apply (push_iff (mem_powers.mpr ⟨hb,fun _ => b _⟩)).mpr
    apply (martin_fine m v l).mono v
    exact fun i a r => t _ (d.forward i a) ((above m h l a).mpr r)

end Real


end
end SieveTransport
