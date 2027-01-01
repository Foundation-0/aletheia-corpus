import UniversalDet.IterationRule
import UniversalDet.LimitCutSemantics

/-! The single first-order recursion for all set forcing stages.
The record decoder is applied to a totalized process. Induction proves
that each ground ordinal actually uses the unique legal proposal. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing Order
variable {M H I P R t K Y X : Z} {α : Type} {S : Series} {i j σ κ : Ord}

open Classical in
def unrecord (Y : Z) : Data :=
  if h : ∃ d : Data, d.code = Y then h.choose else ⟨∅,∅,0,0,∅⟩

theorem unrecord_code (d : Data) : unrecord d.code = d := by
  have h : ∃ x : Data, x.code = d.code := ⟨d,rfl⟩
  rw [unrecord,dite_eq_left h]
  exact code_inj h.choose_spec

def series (M : Z) : Series :=
  fun i => unrecord (Recurrence.process rule M ∅ i.toZFSet)

structure Built (M : Z) (i : Ord) : Prop where
  record : Recurrence.process rule M ∅ i.toZFSet = (series M i).code
  success : Success M (series M) i ∅ (series M i)
  law : Identifies M (series M) i (series M i).P (series M i).R
  hom : RelativeHomogeneous M (series M i).P (series M i).R {∅}

theorem prior_of_built (b : Limit.Basis M) (cnt : (M : Set Z).Countable)
    (hi : i.toZFSet ∈ M) (old : ∀ j < i, Built M j) : Prior M (series M) i :=
  ⟨⟨b.model,cnt,hi,fun _ hj => (old _ hj).success.ctx,fun _ hj => (old _ hj).success.terms⟩,
    fun _ hj => (old _ hj).law⟩

theorem table_of_built (b : Limit.Basis M) (hi : i.toZFSet ∈ M) (old : ∀ j < i, Built M j) :
    Table M (series M) i (graphOn i.toZFSet (Recurrence.process rule M ∅)) := by
  refine ⟨(Recurrence.graph rule_code b.model b.model.empty (isOrdinal_toZFSet _) hi).1,?_⟩
  intro j hj y
  rw [pair_graphOn,and_iff_right (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj),(old j hj).record]

theorem Layer.record_unique (d : Layer M S i H P R) {x : Data}
    (h : Stages.Output M H i.toZFSet P R ∅ x) :
    Recurrence.Single rule M ∅ i.toZFSet H x.code :=
  ⟨d.rule_iff.mpr h.2.2.2.1,fun _ hy q => h.result hy (d.rule_iff.mp q)⟩

theorem Layer.success (d : Layer M S i H P R) (b : Limit.Basis M)
    (real : ModelsLayer M) (old : ∀ j < i, Success M S j ∅ (S j)) :
    ∃ x, Stages.Output M H i.toZFSet P R ∅ x ∧
      Success M S i ∅ x ∧ RelativeHomogeneous M P R {∅} := by
  obtain ⟨C,a,w,p,r,cuts,code⟩ := real d old
  have cut : ∀ h ∈ C.cuts, Cut M S h := fun h hh => ((cuts h).mp hh).2
  have e : C.code d.top = ∅ := code d.top
  obtain ⟨x,h,k⟩ := w.step d.top_empty e cut b.dc b.supply old
  have hom := w.homogeneous (Frame.Levels.of_success cut old) d.top_empty
  rw [p,r,e] at hom
  rw [p,r] at h
  exact ⟨x,h,k,hom⟩

theorem build_one (b : Limit.Basis M) (cnt : (M : Set Z).Countable) (real : ModelsLayer M)
    (hi : i.toZFSet ∈ M) (old : ∀ j < i, Built M j) : Built M i := by
  have d := Layer.build (prior_of_built b cnt hi old) (table_of_built b hi old)
  obtain ⟨x,h,k,hom⟩ := d.success b real (fun _ hj => (old _ hj).success)
  have e := Recurrence.process_eq rule_code b.model b.model.empty (isOrdinal_toZFSet _) hi
    h.2.2.1 (d.record_unique h)
  have eq : series M i = x := by rw [series,e,unrecord_code]
  refine ⟨by rw [eq]; exact e,by rwa [eq],?_,?_⟩
  · rw [eq,h.1,h.2.1]
    exact d.ident
  · rwa [eq,h.1,h.2.1]

structure Run (M : Z) : Prop where
  basis : Limit.Basis M
  count : (M : Set Z).Countable
  real : ModelsLayer M

namespace Run
variable (r : Run M)
include r

theorem built (hi : i.toZFSet ∈ M) : Built M i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    exact build_one r.basis r.count r.real hi (fun j hj =>
      ih j hj (r.basis.model.trans _ hi (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)))

theorem older (hi : i.toZFSet ∈ M) : ∀ j < i, Built M j :=
  fun _ hj => r.built (r.basis.model.trans _ hi (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj))

theorem process : Limit.Family.Process rule M (series M) :=
  ⟨rule_code,r.basis.model,fun _ hi => (r.built hi).record⟩

theorem prior (hi : i.toZFSet ∈ M) : Prior M (series M) i :=
  prior_of_built r.basis r.count hi (r.older hi)

theorem layer (hi : i.toZFSet ∈ M) :
    Layer M (series M) i (graphOn i.toZFSet (Recurrence.process rule M ∅))
      (series M i).P (series M i).R :=
  ⟨r.prior hi,r.process.table hi,(r.built hi).law,
    (r.process.fields hi).1,(r.process.fields hi).2.1⟩

theorem realization {B : Ord → Prop} (hi : i.toZFSet ∈ M)
    (direct : ∀ j ≤ i, B j → Cut M (series M) j) :
    Limit.Realization M (series M i).P (series M i).R i B := by
  have d := r.layer hi
  have old := fun j hj => (r.older hi j hj).success
  obtain ⟨C,a,w,p,t,cuts,code⟩ := r.real d old
  have cut : ∀ h ∈ C.cuts, Cut M (series M) h := fun h hh => ((cuts h).mp hh).2
  have k : ∀ j ≤ d.frame.endPt, B j → j ∈ C.cuts :=
    fun j hj z => (cuts j).mpr ⟨hj,direct j hj z⟩
  have c := w.concrete d.top_empty (d.literal code) cut k old
  exact ⟨d.Point,inferInstance,d.frame,C,a,_,_,⟨c⟩,rfl,p,t⟩

theorem reflected (hi : i.toZFSet ∈ M) :
    Limit.Realization M (series M i).P (series M i).R i (Limit.Reflected M) :=
  r.realization hi (fun _ _ h => r.process.cut h)

end Run

end
end UniversalDet.Stages
