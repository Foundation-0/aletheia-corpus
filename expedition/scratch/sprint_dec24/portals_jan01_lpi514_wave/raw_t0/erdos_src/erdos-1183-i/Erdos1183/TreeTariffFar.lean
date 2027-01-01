import Erdos1183.TreeTariffRates
import Erdos1183.CleanRemoteSquare

/-! The complete distant-row field of the clock at a physical
trial. All remote steps are permitted. -/

namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal Terminal.Run Tree.Incoming
open scoped Classical BigOperators
noncomputable section

variable {H B τ C D L N n j r q i : ℕ} {F : Profile B} {A : Setup F} {P : World}
    {S U Y : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    {v u : RunRow}

theorem Trial.far (h : Trial A P S U N C n μ E X) (z : RowRoom A D C P.H P.B n) :
    Costs μ E (bill D (F.c+3) n) (allowance F n) (fun ω =>
      ∀ j, lg n/F.stop ≤ j → j*F.c ≤ lg n →
        Remote.ShortClaims P.kit (X ω) (n-1) B P.top (exacted (epoch P.B (idx n-C)))
          (back (idx n-2)) (idx n-2) A.k h.t.stop.recipe.F j h.t.stop.plan.loss A.C) := by
  have hh := z.len.trans (Far.lead_stop A n)
  have ht := z.slow.trans (Far.lead_stop A n)
  have hr := Far.loss h.t
  have hu : 2*h.t.stop.plan.loss ≤ lg n/F.stop := by omega
  refine Far.collect (A := A) (P := P) (C := C)
    ((show 2 ≤ 32 by decide).trans z.large) h.box.size h.subset
    (lt_of_lt_of_le (by decide) hh) hu ?_ ?_
  · intro v hv
    have hg := Far.row h z hv hr
    exact Far.single z.large (hv.short.trans (Nat.log_le_self 2 n)) _
      (h.remote_square z hv.1 hv.2.1 hv.short) hg.1 hg.2 (Far.deficit h z hv)
  intro v u hv hu'
  refine (h.remote_paired z hv.2.1 hv.2.2 hu'.short).raise ?_
  have hh := z.large
  have ht' : 2*(n+1) ≤ n^2 := by rw [sq]; nlinarith only [hh]
  exact ht'.trans (Nat.pow_le_pow_right (by omega) (by decide))

end
end Erdos1183.World

