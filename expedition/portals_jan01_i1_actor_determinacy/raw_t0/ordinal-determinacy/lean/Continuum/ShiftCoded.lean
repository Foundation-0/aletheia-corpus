import Continuum.ShiftRead

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Limit
open UniversalDet.Limit.Family (carrier relation)
open CanonicalContinuum.Long (Restores)
variable {M V U G H X P R D F B : Z} {φ ψ : Form (Fin 1)}
variable {α β γ δ ε τ ρ κ i j k : Ord}
local notation "S₀" => stages φ M
local notation "W₀" => extension M G
variable (w : Restores (pres φ) U M G P R)
include w

theorem at_limit (l : i.toZFSet ∈ W₀) (t : IsSuccLimit i) :
    ∃ σ : Ord, σ.toZFSet ∈ world φ M G i ∧
      IsLUB (levelsOf φ M '' Set.Iio i) σ ∧
      Rows.AtLimit (world φ M G i) σ (levelsOf φ M i) ∧
      Arithmetic.ShortLists (world φ M G i) W₀ (levelsOf φ M i) := by
  have a := w.present.ordinals l
  have m := w.basis.model
  have v := built_at φ w.basis w.count a
  obtain ⟨H,c,q,g⟩ := v.valid.history
  have r := (select_limit m a t).mp g
  obtain ⟨σ,ub,hs⟩ := previous_sup (γ := fun j => (S₀ j).γ) m t.pos
    (Stages.univ_mem m q) (fun _ j => (q.bounds m j).2.1)
  have x := (Stages.step_limit c q t ub hs).mp r.1
  have d := (Rows.decision_iff v.valid.ctx.base v.valid.top v.hom (prefix_filter w a).1
    hs v.valid.ctx.row).mp x
  have k := (Rows.limit_iff (world_up w a v.valid.ctx.row)).mp d
  have f : levelsOf φ M i = (S₀ i).γ := by rw [levelsOf,fixed t]
  refine ⟨σ,world_up w a hs,?_,by rw [f]; exact k,by rw [f]; exact tail w a (limit_boundary t)⟩
  have u := setup (φ := φ) w.basis w.count a
  constructor
  · rintro _ ⟨j,h,rfl⟩
    have e : 3*j < 3*i := mul_lt_mul_of_pos_left h (pos_iff_ne_zero.mpr (NeZero.ne _))
    rw [fixed t] at e
    exact ub.1 ⟨3*j,e,rfl⟩
  intro z hz
  apply ub.2
  rintro _ ⟨j,s,rfl⟩
  obtain ⟨b,h,⟨k,rfl⟩,l'⟩ := later t s
  have le := u.le l' h (.inr ⟨k,rfl⟩)
  exact le.trans (hz ⟨k,(scale_le k).trans_lt h,rfl⟩)

theorem boundary : Arithmetic.Boundary M W₀ (levelsOf φ M) := by
  refine ⟨fun _ l => realized_block w l,?_⟩
  intro i l t
  obtain ⟨σ,h,b,k,s⟩ := at_limit w l t
  exact ⟨_,σ,h,b,k,s⟩

theorem coded : HOD W₀ = HOD M :=
  Arithmetic.coded w.prefixes (boundary w)

end
end CanonicalContinuum.Flat.Shift
