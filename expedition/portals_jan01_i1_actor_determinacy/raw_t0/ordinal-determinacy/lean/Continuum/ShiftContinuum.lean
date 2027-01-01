import Continuum.ShiftCoded
import Continuum.LongConclusion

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
open UniversalDet.Limit.Packing UniversalDet.Companion UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Definition CanonicalContinuum.Collapse
open CanonicalContinuum.Long (listModel targetWidth Linked Comparison91)
variable {K Q T A C : Z} {high : Bool}
local notation "Ω₀" => Ordinal.omega0
local notation "W₁" => extension M H

/- Transfer the arguments Long.requested_levels and Long.column_ch to the tagged rows. -/
theorem requested_levels :
    ∃ f g h : Form (Fin 1),
      ∀ K V, Basis K → (K : Set Z).Countable →
        ∀ α β γ, Next V Ω₀ α → Next V α β → Next V β γ →
          (ListsFrom K V α → (stages f K 0).γ = α ∧ (stages g K 0).γ = β) ∧
          (ListsFrom K V β → (stages f K 0).γ = α ∧ (stages h K 0).γ = γ) := by
  obtain ⟨f,g,h,t⟩ := Long.selectors
  refine ⟨f,g,h,?_⟩
  intro K V k cnt α β γ a b c
  constructor
  · intro l
    obtain ⟨r,u,s,w⟩ := l.two_levels a b
    obtain ⟨δ,j⟩ := next_exists k.model s.mem
    obtain ⟨p,q,_⟩ := t K k.model _ _ _ r s j
    exact ⟨first_bound k cnt p u,first_bound k cnt q w⟩
  intro l
  obtain ⟨r,u,s,w⟩ := l.two_levels a c
  have i := ((l.successors a b c).2 (b.above l.outer.1 a.mem).le).1
  obtain ⟨p,_,q⟩ := t K k.model _ _ _ r i s
  exact ⟨first_bound k cnt p u,first_bound k cnt q w⟩

theorem retained (w : Restores (pres φ) U M G P R) (z : Ω₀ ≤ ρ)
    (r : ρ.toZFSet ∈ M) (small : ρ < (S₀ 0).γ) :
    ListsFrom M W₀ ρ := by
  have h : (0 : Ord).toZFSet ∈ M := by rw [Ordinal.toZFSet_zero]; exact w.basis.model.empty
  have b := (preserved w h zero_boundary small).1
  rw [empty_prefix w] at b
  exact ⟨w.basis.model,w.zfc,w.present.sub,r,z,b⟩

theorem column_ch (w : Restores (pres φ) U M G P R) (a : Next M Ω₀ α)
    (e : (S₀ 0).γ = α) : CH W₀ := by
  have m := w.basis.model
  have z : (0 : UniversalDet.Ord).toZFSet ∈ M := by rw [Ordinal.toZFSet_zero]; exact m.empty
  have first := (built_at φ w.basis w.count z).valid
  have k := (built_at φ w.basis w.count (succ_mem m (scale_mem m z))).valid.middle.1
  rw [mul_zero] at k
  have step := (row_factor w z).2 (first.start zero_boundary)
  have adv := step.induction_step.ready.below.trans_eq k.symm
  have big : Ω₀ < (S₀ 0).γ := e.symm ▸ a.above m m.omega_mem
  have high : (reals M).rank < (S₀ (0+1)).γ := by
    have h : reals M ⊆ omegaZ.powerset := fun _ x => (mem_inter.mp x).1
    apply (rank_mono h).trans_lt
    rw [rank_powerset,omegaZ,Ordinal.rank_toZFSet]
    exact (Order.succ_le_iff.mpr big).trans_lt adv
  obtain ⟨f,h,s⟩ := first_column w (rankIn_iff.mpr ⟨reals_mem m,high⟩) (reals_nonempty m)
  have q := retained w (ρ := Ω₀) le_rfl m.omega_mem big
  have n := (q.successor m.omega_mem le_rfl).mp a
  have l : reals W₀ = reals M := reals_eq m w.zfc.1 w.present.sub w.old
  apply ch_of_list w.zfc n
  rw [l,← e]
  exact ⟨f,h,isFunc_unique s.1,s.2⟩


theorem wide_split (h : Linked (pres φ) (pres ψ) U M G P R H Q T)
    (l : ListsFrom M V β) (a : Next V Ω₀ α) (b : Next V α β) (u : Next V β γ)
    (x : (stages φ M 0).γ = α) (y : (stages ψ M 0).γ = γ) :
    CH W₀ ∧ ListsFrom M W₁ β ∧
    (Canonical.ContinuumTwo V → Canonical.ContinuumTwo W₁ ∧ ¬ CH W₁) := by
  have e := (l.successor l.ground.omega_mem l.infinite).mpr a
  have q := retained h.right l.infinite l.width ((u.above l.outer.1 b.mem).trans_eq y.symm)
  exact ⟨column_ch h.left e x,q,fun c => ⟨Long.keep_two l q a b c,
    Canonical.two_not_ch h.right.zfc.1 (Long.keep_two l q a b c)⟩⟩

end
end CanonicalContinuum.Flat.Shift
