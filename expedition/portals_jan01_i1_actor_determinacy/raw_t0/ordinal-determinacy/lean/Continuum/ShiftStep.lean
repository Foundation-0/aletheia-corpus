import Continuum.ShiftOutputs
import UniversalDet.IterationSeries

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Limit.Packing
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F N V D : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j k γ δ ε : Ord} {t : P}
variable {φ : Form (Fin 1)} {κ : Ord} {Y : Z}
variable (d : Staged a S H) (e : Levels C S)
    (top : ∀ i < T.endPt, T.read t i = ∅)

omit [Preorder P] in
theorem levels (cut : ∀ h ∈ C.cuts, Stages.Cut M S h)
    (u : Before φ M S T.endPt G) : Levels C S :=
  Levels.of_cuts cut (fun _ h => (u _ h).level)
    (fun _ _ l h b => u.le l h (.inr b)) (fun _ _ b l h => u.le l h (.inl b))

section
variable {A R : Z} {w : Block.Layer M S i H A R}
open UniversalDet.Limit

theorem stage_step (φ : Form (Fin 1)) (r : Block.Layer M S i H A R) (b : Basis M)
    (old : Before φ M S i ∅) :
    ∃ x : Stages.Data, x.P = A ∧ x.R = R ∧ Ready φ M S i ∅ x ∧
      RelativeHomogeneous M A R {∅} ∧ Recurrence.Single (iteration φ) M ∅ i.toZFSet H x.code := by
  have st := r.staged (fun _ h => (old _ h).top) (fun _ h => (old _ h).reservoir)
  have lv := levels (C := r.coding) (fun _ h => h.2) old
  have hh := st.homogeneous lv r.top_empty
  have h := st.complete lv r.top_empty b.supply b.dc (φ := φ) old
  obtain ⟨x,p,q,v,g⟩ := st.make r.top_empty h
  change x.R = r.alphabet.relation at q
  rw [r.rel_eq] at q
  have hom : RelativeHomogeneous M A r.alphabet.relation {∅} := hh
  rw [r.rel_eq] at hom
  have f (y : Z) (k : y ∈ M) :
      iteration φ M ∅ i.toZFSet H y ↔ y = x.code := by
    rw [iteration_iff r,← r.rel_eq]
    exact g y k
  refine ⟨x,p,q,v,hom,(f _ v.code_mem).mpr rfl,?_⟩
  exact fun _ a => (f _ a).mp
end

end
end CanonicalContinuum.Flat.Shift
