import Continuum.BlockFrame
import UniversalDet.StageSupport

/- Adapted from UniversalDet.StageDecode for mixed row types. -/
namespace CanonicalContinuum.Flat.Block.Layer
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Search.Code ZFSet
open UniversalDet.Stages (Series Data Table Background Fits Cut Tidy Over over_iff Limits
  limits_code limits_iff line in_line line_mem Fiber fiber_iff tidy_code tidy_take line_take
  twice terms entries entries_mem take_sub joinAt join_low join_high join_take)
local notation "Ord" => UniversalDet.Ord
variable {M H P R p G x y : Z} {S : Series} {i j k : Ord}
    {d : Layer M S i H P R} {v : d.Labels} {a : d.Point}

theorem Represents.test (r : d.Represents k p v) (hi : k ≤ i) (hj : j < k)
    (gen : Generic M P R G) :
    (x,d.frame.value j (d.visible G) y) ∈
        eval (v j) (d.visible G) (d.frame.value j (d.visible G)) ↔
      Row.Active (line j.toZFSet p) (G ∩ (S j).P) x (val (G ∩ (S j).P) y) := by
  rw [r.eval_eq hi hj gen]
  have e : d.frame.value j (d.visible G) y = val (G ∩ (S j).P) y :=
    congrArg (fun u => val u y) (d.atRow_eq gen j)
  rw [e]; rfl

theorem Represents.normal (r : d.Represents k p v) (hi : k ≤ i) (hj : j < k) :
    (a,x,y) ∈ d.frame.normal j (v j) ↔
      Row.triple a.code x y ∈ normAt (S j) M (line j.toZFSet p) := by
  have l := hj.trans_le hi
  have h := line_mem d.model (d.ordinal l.le) r.1.mem
  rw [normAt,Label.normal_iff (d.ctx _ l) (d.terms _ l) h (r.1.rows _ hj)]
  constructor
  · rintro ⟨fix,t,w⟩
    have u := (a.earlier l).mp fix
    refine ⟨u,t.1,t.2,?_⟩
    intro F gen ha
    obtain ⟨G,g,hg,e⟩ := d.continue_from l gen ha
    have b := w (d.visible G) ⟨G,g,rfl⟩ hg
    rw [← e]
    exact ⟨(r.ok hi hj g).mp b.1,(r.test hi hj g).mp b.2⟩
  · rintro ⟨u,hx,hy,w⟩
    refine ⟨(a.earlier l).mpr u,⟨hx,hy⟩,?_⟩
    rintro _ ⟨G,g,rfl⟩ ha
    have b := w _ (d.projected g l) (mem_inter.mpr ⟨ha,u⟩)
    exact ⟨(r.ok hi hj g).mpr b.1,(r.test hi hj g).mpr b.2⟩

theorem Represents.decode (r : d.Represents k p v) (hi : k ≤ i) (hj : j < k) :
    d.decode (d.stem k v).code j = d.frame.normal j (v j) := by
  have n : d.Native k v := ⟨p,r⟩
  have e := (n.output hi).line_eq r hi hj
  ext ⟨a,x,y⟩
  change Row.triple a.code x y ∈ line j.toZFSet (d.stem k v).code ↔ _
  rw [e,r.normal hi hj]

theorem Point.normal (a : d.Point) (hj : j < i) :
    d.frame.normal j (d.decode a.code j) = d.decode a.code j := by
  have k := a.read.decode le_rfl hj
  rwa [a.output.stem_eq le_rfl,eq_comm] at k

theorem Represents.decide (r : d.Represents k p v) (hi : k ≤ i) (hj : j < k)
    (gen : Generic M P R G)
    (h : d.frame.ok j (d.visible G) (eval (v j) (d.visible G) (d.frame.value j (d.visible G)))) :
    ∃ a ∈ d.visible G, d.frame.proj j a = a ∧ ∀ w ∈ d.frame.worlds, a ∈ w →
      d.frame.ok j w (eval (v j) w (d.frame.value j w)) := by
  have l := hj.trans_le hi
  have s := d.projected gen l
  obtain ⟨q,hq,f⟩ := Label.decide (d.ctx _ l) (line_mem d.model (d.ordinal l.le) r.1.mem)
    (r.1.rows _ hj) s ((r.ok hi hj gen).mp h)
  obtain ⟨u,b⟩ := mem_inter.mp hq
  let a : d.Point := ⟨q,gen.cond _ u⟩
  refine ⟨a,u,(a.earlier l).mpr b,?_⟩
  rintro _ ⟨F,g,rfl⟩ ha
  exact (r.ok hi hj g).mpr (f _ (d.projected g l) (mem_inter.mpr ⟨ha,b⟩))

theorem Point.legal (a : d.Point) : d.frame.legal i (d.decode a.code) := by
  rintro j hj _ ⟨G,g,rfl⟩ _
  apply (a.read.ok le_rfl hj g).mpr
  exact Label.Canonical.valid (d.ctx _ hj) (d.terms _ hj)
    (line_mem d.model (d.ordinal hj.le) a.cond.mem) (a.cond.rows _ hj) (d.projected g hj)

end
end CanonicalContinuum.Flat.Block.Layer
