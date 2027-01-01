import MLPrefix
import MLStage

/-! Every fixed prefix is followed by a stage with an elementary rank
    as large as needed. At that stage the tail is relatively homogeneous. -/
namespace UniversalDet.MitchellChoice.Actual
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Stages
variable {D W G X : Z} {i j : Ord} {α : Type} [Fintype α]
variable (a : Actual D W G)
include a

theorem relative (lt : i < j) (hj : j.toZFSet ∈ D) :
    RelativeHomogeneous D (series D j).P (series D j).R (series D i).P := by
  have r := a.run
  have d := r.layer hj
  have old := fun k h => (r.older hj k h).success
  obtain ⟨C,A,w,p,t,cuts,_⟩ := r.real d old
  have cut : ∀ h ∈ C.cuts, Stages.Cut D (series D) h := fun h hh => ((cuts h).mp hh).2
  have e := Frame.Levels.of_success cut old
  have h := Frame.relative_homogeneous w.pres r.basis.model (w.realized e)
    (w.tokens e) (w.size e) (show i < d.frame.endPt from lt) w.tail
  rwa [p,t,w.earlier _ lt] at h

theorem reflected (hi : i.toZFSet ∈ D) (hx : X ∈ W) :
    ∃ j > i, j.toZFSet ∈ D ∧ ∃ b : Ord, b.toZFSet ∈ D ∧
      X ∈ rankIn (pre D G j) b ∧ Elementary (fun _ => False) (rankIn (pre D G j) b) W id := by
  obtain ⟨U,P,R,u,c,h⟩ := a.given
  obtain ⟨b,lt,A,S,t,k,v⟩ := c _ (a.ords _ (a.zfc.1.rankOrdinal hx))
  have e := (u.result k v).2.2.1
  rw [← h] at e
  obtain ⟨j,l,hj,y⟩ := a.later hi (a.zfc.1.rank_mem (a.sub k.high))
  have z := (a.run.built hj).success.ctx.base.zf (a.stage hj)
  have eq : rankIn (pre D G j) b = rankIn W b := by
    ext x
    rw [rankIn_iff,rankIn_iff]
    exact ⟨fun ⟨r,s⟩ => ⟨a.preSub hj r,s⟩,fun w => ⟨z.trans _ y (rankIn_iff.mpr w),w.2⟩⟩
  refine ⟨j,l,hj,b,k.high,?_⟩
  rw [eq]
  exact ⟨rankIn_iff.mpr ⟨hx,lt⟩,e⟩

theorem for_args (hi : i.toZFSet ∈ D) (hx : X ∈ W) {v : α → Z} (hv : InModel W v) :
    ∃ j > i, j.toZFSet ∈ D ∧ ∃ b : Ord, b.toZFSet ∈ D ∧
      X ∈ rankIn (pre D G j) b ∧ InModel (rankIn (pre D G j) b) v ∧
      Elementary (fun _ => False) (rankIn (pre D G j) b) W id := by
  let f := Fintype.equivFin α
  have w : InModel W (v ∘ f.symm) := fun j => hv _
  obtain ⟨j,l,hj,b,k,z,e⟩ := a.reflected hi (a.zfc.1.pair _ hx _ (tuple_mem a.zfc.1 w))
  have t := rankIn_trans ((a.run.built hj).success.ctx.base.zf (a.stage hj)).trans b
  have x := t _ z (mem_pair.mpr (.inl rfl))
  have y := t _ z (mem_pair.mpr (.inr rfl))
  refine ⟨j,l,hj,b,k,x,fun i => t _ y (mem_range.mpr ⟨f i,?_⟩),e⟩
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

#print axioms relative
#print axioms for_args
end
end UniversalDet.MitchellChoice.Actual
