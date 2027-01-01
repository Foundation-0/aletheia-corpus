import Continuum.BlockPresentation
import UniversalDet.StageSupport

/- Adapted from UniversalDet.StageFlat for mixed row types. -/
namespace CanonicalContinuum.Flat.Block.Layer
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Search.Code ZFSet
open UniversalDet.Stages (Series Data Table Background Fits Cut Tidy Over over_iff Limits
  limits_code limits_iff line in_line line_mem Fiber fiber_iff tidy_code tidy_take line_take
  twice terms terms_mem entries entries_mem take_sub joinAt join_low join_high join_take)
local notation "Ord" => UniversalDet.Ord
variable {M H P R p N x y w : Z} {S : Series} {i j k : Ord}
    {d : Layer M S i H P R} {v : d.Labels} {a : d.Point}

def Ground (d : Layer M S i H P R) (v : d.Labels) :=
  ∃ N ∈ M, ∀ j < i, ∀ (a : d.Point) (x y : Z), pair (pair j.toZFSet a.code) (pair x y) ∈ N ↔ (a,x,y) ∈ v j

def Convert (M P N j w : Z) :=
  ∃ a ∈ P, ∃ t ∈ M, w = pair a t ∧ ∃ u ∈ M, u = pair j a ∧ pair u t ∈ N

def rawCode (_d : Layer M S i H P R) (N : Z) :=
  filterPairs (prod i.toZFSet (entries M H)) (Convert M P N)

theorem raw_mem (d : Layer M S i H P R) (hn : N ∈ M) : d.rawCode N ∈ M := by
  let v := ![P,N]
  have hv : InModel M v := by intro a; fin_cases a; exact d.carrier; exact hn
  let u := fun j : Fin 2 => some (some (some j))
  have e : Expressible (fun W (v : Option (Option (Option (Fin 2))) → Z) =>
      Convert W (v (u 0)) (v (u 1)) (v (some none)) (v none)) := by
    unfold Convert; firstOrder
  obtain ⟨φ,f⟩ := e
  have h := d.model.product d.height (entries_mem d.model d.tab)
  apply d.model.filter h _ v hv φ
  intro a ha b hb z hz
  exact f M d.model.trans _ _ (((hv.cons (d.model.trans _ h hz)).cons ha).cons hb)

theorem raw_tidy (d : Layer M S i H P R) (N : Z) : Tidy i.toZFSet (d.rawCode N) := by
  intro z hz
  unfold rawCode filterPairs at hz
  obtain ⟨a,j,w,rfl,_⟩ := mem_sep.mp hz
  exact ⟨j,(pair_mem_prod.mp a).1,w,rfl⟩

theorem raw_read (hj : j < i)
    (f : ∀ (a : d.Point) (x y : Z), pair (pair j.toZFSet a.code) (pair x y) ∈ N ↔ (a,x,y) ∈ v j)
    (t : d.frame.Typed v) :
    w ∈ line j.toZFSet (d.rawCode N) ↔
      ∃ (a : d.Point) (x y : Z), (a,x,y) ∈ v j ∧ w = Row.triple a.code x y := by
  have k := Ordinal.toZFSet_mem_toZFSet_iff.mpr hj
  rw [in_line,rawCode,pair_filterPairs,pair_mem_prod]
  constructor
  · rintro ⟨⟨_,e⟩,p,hp,z,_,rfl,u,_,rfl,h⟩
    obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp e).2
    exact ⟨⟨p,hp⟩,x,y,(f ⟨p,hp⟩ x y).mp h,rfl⟩
  · rintro ⟨a,x,y,h,rfl⟩
    obtain ⟨m,r⟩ := t j hj a (x,y) h
    have hp := (a.earlier hj).mp m
    have b := d.tab.token d.model hj (x := x) (y := y) r.1 r.2
    have q := rankIn_trans d.model.trans H.rank _ (d.tab.bounds d.model hj).1 hp
    exact ⟨⟨k,pair_mem_prod.mpr ⟨q,b⟩⟩,a.code,a.mem,_,
      d.model.trans _ (terms_mem d.model d.tab) b,rfl,_,
      d.model.ordered (d.ordinal hj.le) (d.base.point a.mem),rfl,(f a x y).mpr h⟩

theorem Ground.formation (h : d.Ground v) (t : d.frame.Typed v)
    (bd : ∀ b ≤ i, Cut M S b → Frame.Bounded v b) : d.Native i v := by
  obtain ⟨N,hn,f⟩ := h
  have e (j : Ord) (hj : j < i) (w : Z) := raw_read (w := w) hj (f j hj) t
  refine ⟨d.rawCode N,⟨d.raw_mem hn,d.raw_tidy N,?_,?_⟩,?_⟩
  · intro j hj w hw
    obtain ⟨a,x,y,r,rfl⟩ := (e j hj w).mp hw
    obtain ⟨s,u⟩ := t j hj a (x,y) r
    exact pair_mem_prod.mpr ⟨(a.earlier hj).mp s,pair_mem_prod.mpr u⟩
  · intro b hb cut
    obtain ⟨r,hr,s⟩ := bd b hb cut
    refine ⟨r,hr,?_⟩
    rintro j hj ⟨w,hw⟩
    obtain ⟨a,x,y,z,_⟩ := (e j (hj.trans_le hb) w).mp (in_line.mpr hw)
    exact s j hj ⟨(a,x,y),z⟩
  · intro j hj
    ext ⟨a,x,y⟩
    change Row.triple a.code x y ∈ line j.toZFSet (d.rawCode N) ↔ (a,x,y) ∈ v j
    rw [e j hj]
    constructor
    · rintro ⟨b,u,w,z,eq⟩
      obtain ⟨r,g⟩ := pair_inj.mp eq
      obtain rfl := Point.inj r
      obtain ⟨rfl,rfl⟩ := pair_inj.mp g
      exact z
    · exact fun r => ⟨a,x,y,r,rfl⟩

end
end CanonicalContinuum.Flat.Block.Layer
