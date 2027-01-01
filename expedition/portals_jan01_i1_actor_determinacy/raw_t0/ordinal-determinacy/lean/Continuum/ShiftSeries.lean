import Continuum.ShiftStep

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Recurrence
variable {M H G F N V D x y z a b u I J K : Z}
    {i j k γ δ ε α β : Ord} {ι : Type}
local notation "ι₀" => i.toZFSet
local notation "ι₁" => j.toZFSet
open UniversalDet.Stages (Series Data Background Table Over over_iff)
variable {S : Series} {φ : Form (Fin 1)} {P R Y t : Z}

open UniversalDet.Limit
/- Strong induction on the mixed stage, adapting Long.CustomSeries. -/
def stages (φ : Form (Fin 1)) (M : Z) : Series :=
  fun i => Stages.unrecord (Recurrence.process (iteration φ) M ∅ i.toZFSet)

structure BuiltAt (φ : Form (Fin 1)) (M : Z) (i : UniversalDet.Ord) : Prop where
  coded : Recurrence.process (iteration φ) M ∅ i.toZFSet = (stages φ M i).code
  valid : Ready φ M (stages φ M) i ∅ (stages φ M i)
  law : Block.Identifies M (stages φ M) i (stages φ M i).P (stages φ M i).R
  hom : RelativeHomogeneous M (stages φ M i).P (stages φ M i).R {∅}

theorem earlier_stages (b : Basis M) (cnt : (M : Set Z).Countable)
    (a : α.toZFSet ∈ M) (old : ∀ j < α, BuiltAt φ M j) : Block.Prior M (stages φ M) α :=
  ⟨⟨b.model,cnt,a,fun _ l => (old _ l).valid.ctx,fun _ l => (old _ l).valid.terms⟩,
    fun _ l => (old _ l).law⟩

theorem stage_table (b : Basis M) (a : α.toZFSet ∈ M) (old : ∀ j < α, BuiltAt φ M j) :
    Table M (stages φ M) α (graphOn α.toZFSet (Recurrence.process (iteration φ) M ∅)) := by
  refine ⟨(Recurrence.graph (iteration_code φ) b.model b.model.empty (isOrdinal_toZFSet _) a).1,?_⟩
  intro j h y
  rw [pair_graphOn,and_iff_right (Ordinal.toZFSet_mem_toZFSet_iff.mpr h),(old _ h).coded]

theorem built_at (φ : Form (Fin 1)) (b : Basis M) (cnt : (M : Set Z).Countable)
    (a : α.toZFSet ∈ M) : BuiltAt φ M α := by
  induction α using WellFoundedLT.induction with
  | ind i ih =>
    have old (j) (lt : j < i) := ih j lt (b.model.trans _ a (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))
    have d := Block.Layer.build (earlier_stages b cnt a old) (stage_table b a old)
    obtain ⟨x,p,r,h,k,q⟩ := stage_step φ d b (fun _ l => (old _ l).valid)
    have eq := Recurrence.process_eq (iteration_code φ) b.model b.model.empty
      (isOrdinal_toZFSet _) a h.code_mem q
    have val : stages φ M i = x := by rw [stages,eq,Stages.unrecord_code]
    refine ⟨by rw [val]; exact eq,by rwa [val],?_,?_⟩
    · rw [val,p,r]
      exact d.ident
    rwa [val,p,r]


theorem first_bound (b : Basis M) (cnt : (M : Set Z).Countable)
    (s : Long.Specifies φ M γ.toZFSet) (l : Rows.Level M γ) : (stages φ M 0).γ = γ := by
  have a : (0 : Ord).toZFSet ∈ M := by rw [Ordinal.toZFSet_zero]; exact b.model.empty
  have v := (built_at φ b cnt a).valid
  obtain ⟨H,_,_,q⟩ := v.history
  exact Ordinal.toZFSet_injective ((Long.level_specified b.model s l v.ctx.row).mp
    ((select_zero b.model).mp q).1)

theorem setup (b : Basis M) (cnt : (M : Set Z).Countable) (h : ι₀ ∈ M) :
    Before φ M (stages φ M) i ∅ := fun _ lt =>
  (built_at φ b cnt (b.model.trans _ h (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))).valid

theorem layer (b : Basis M) (cnt : (M : Set Z).Countable) (h : ι₀ ∈ M) :
    Block.Layer M (stages φ M) i (graphOn ι₀ (Recurrence.process (iteration φ) M ∅))
      (stages φ M i).P (stages φ M i).R := by
  have v := built_at φ b cnt h
  have u (j) (lt : j < i) := built_at φ b cnt
    (b.model.trans _ h (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))
  exact ⟨earlier_stages b cnt h u,stage_table b h u,v.law,
    v.valid.ctx.base.order.conditions,v.valid.ctx.base.order.order⟩

end
end CanonicalContinuum.Flat.Shift
