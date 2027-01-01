import Continuum.NarrowSize

namespace CanonicalContinuum.Star
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet
open CanonicalContinuum.Collapse
open CanonicalContinuum.Canonical (ContinuumTwo two_not_ch)
variable {S L C : Z} {φ ψ : Form (Fin 1)} {high : Bool}
local notation "W₁" => extension K H
local notation "W₀" => extension K G

theorem real_rank (m : ModelsZF M) (h : Ω₀ < ρ) (l : ρ < γ) : reals M ∈ rankIn M γ := by
  refine rankIn_iff.mpr ⟨reals_mem m,?_⟩
  have s : reals M ⊆ omegaZ.powerset := fun _ x => (mem_inter.mp x).1
  apply (rank_mono s).trans_lt
  rw [rank_powerset,omegaZ,Ordinal.rank_toZFSet]
  exact (Order.succ_le_iff.mpr h).trans_lt l

theorem narrow (p : Long.Pair91 false V U α β γ φ ψ K G P R H Q T) (n : ¬ CH V) :
    ContinuumTwo W₁ ∧ ¬ CH W₁ := by
  apply first_size (α := α) p.before p.longLists p.first p.second n
  have w := p.link.right
  have m := w.basis.model
  have z : (0 : Ord).toZFSet ∈ K := by rw [Ordinal.toZFSet_zero]; exact m.empty
  have o : ((0 : Ord)+1).toZFSet ∈ K := by rw [Ordinal.toZFSet_add_one]; exact m.adjoin z z
  have first := (Long.built_at ψ w.basis w.count z).valid
  have next := (Long.built_at ψ w.basis w.count o).valid
  have adv := next.advances_at first rfl
  have e : (Long.stages ψ K 0).γ = β := p.longBound
  have h := (p.first.above p.outer.1 p.outer.1.omega_mem).trans (p.second.above p.outer.1 p.first.mem)
  rw [← e]
  exact Long.first_column w (real_rank m (h.trans_eq e.symm) adv) (reals_nonempty m)

open CanonicalContinuum.Flat.Shift in
theorem mixed_narrow (p : Flat.Shift.Pair91 false V U α β γ φ ψ K G P R H Q T) (n : ¬ CH V) :
    ContinuumTwo W₁ ∧ ¬ CH W₁ := by
  apply first_size (α := α) p.before p.longLists p.first p.second n
  have w := p.link.right
  have m := w.basis.model
  have z : (0 : Ord).toZFSet ∈ K := by rw [Ordinal.toZFSet_zero]; exact m.empty
  have first := (built_at ψ w.basis w.count z).valid
  have k := (built_at ψ w.basis w.count (succ_mem m (scale_mem m z))).valid.middle.1
  rw [mul_zero] at k
  have step := (row_factor w z).2 (first.start zero_boundary)
  have adv := step.induction_step.ready.below.trans_eq k.symm
  have e : (stages ψ K 0).γ = β := p.longBound
  have h := (p.first.above p.outer.1 p.outer.1.omega_mem).trans (p.second.above p.outer.1 p.first.mem)
  rw [← e]
  exact first_column w (real_rank m (h.trans_eq e.symm) adv) (reals_nonempty m)

end
end CanonicalContinuum.Star
