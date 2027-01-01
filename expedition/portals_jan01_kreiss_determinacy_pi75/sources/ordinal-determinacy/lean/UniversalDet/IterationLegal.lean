import UniversalDet.IterationSeries
import UniversalDet.IterationLiteral
import UniversalDet.StageReal
import UniversalDet.LimitRun

/-! The concrete countable-ground construction. The hypotheses are
exactly the basis and external countability. The interfaces for the
recursion, the prefix order and the row worlds are discharged here. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing Order
variable {M H I P R t K Y X : Z} {α : Type} {S : Series} {i j σ κ : Ord}

namespace Run
variable (r : Run M)
include r

theorem closed (hi : i.toZFSet ∈ M) :
    LiteralClosed M (series M i).P (series M i).R := by
  have d := r.layer hi
  have old := fun j hj => (r.older hi j hj).success
  obtain ⟨C,a,w,p,t,cuts,_⟩ := r.real d old
  have cut : ∀ h ∈ C.cuts, Cut M (series M) h := fun h hh => ((cuts h).mp hh).2
  have k := w.closed (Frame.Levels.of_success cut old) d.top_empty
  rwa [p,t] at k

theorem legal : Limit.Family.Legal rule M (series M) :=
  ⟨r.process,fun _ hi => r.prior hi,fun _ hi => (r.built hi).hom,fun _ hi => r.closed hi⟩

end Run

theorem run (b : Limit.Basis M) (cnt : (M : Set Z).Countable) : Run M :=
  ⟨b,cnt,modelsLayer M⟩

theorem legal (b : Limit.Basis M) (cnt : (M : Set Z).Countable) :
    Limit.Family.Legal rule M (series M) := (run b cnt).legal

theorem success (b : Limit.Basis M) (cnt : (M : Set Z).Countable) (hi : i.toZFSet ∈ M) :
    Success M (series M) i ∅ (series M i) := ((run b cnt).built hi).success

theorem realization (b : Limit.Basis M) (cnt : (M : Set Z).Countable) (hi : i.toZFSet ∈ M) :
    Limit.Realization M (series M i).P (series M i).R i (Limit.Reflected M) :=
  (run b cnt).reflected hi

theorem complete : Limit.Family.Complete rule :=
  fun D b cnt => ⟨series D,legal b cnt,fun _ h => realization b cnt h.mem⟩

theorem universal : Limit.Family.Universal rule := complete.universal

theorem system (b : Limit.Basis M) : ∃ S, Limit.Family.System rule M S :=
  universal.system b

end
end UniversalDet.Stages
