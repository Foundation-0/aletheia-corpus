import Erdos1183.WorldInputs
import Erdos1183.WorldFloor
import Erdos1183.CleanGuardFinal
import Erdos1183.TreeProjectRates

/-! A single local cutoff for every finite interval, including
the comparison on repeated requests and the per-copy guard bill. -/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open scoped Classical
noncomputable section

variable {H B τ C L N U i n t : ℕ} {v : Kit H} {F : Profile B} {A : Setup F}

variable {C₀ D : ℕ}

structure Thresholds (A : Setup F) (v : Kit H) (τ C₀ L : ℕ) : Prop where
  cutoff : Setup.Cutoff A v τ C₀ L (fun n => 2^A.lower n)
  word : ∀ n ≥ L, Scan.WordRoom v τ A n
  labels : ∀ n ≥ L, Labels.Scale v τ F.R n
  guard : ∀ n ≥ L, Scan.GuardRoom B C₀ n
  vote : ∀ n ≥ L, VoteRoom τ C₀ n

theorem thresholds (ha : A.legal) (v : Kit H) (τ C₀ : ℕ) :
    ∀ᶠ L in atTop, Thresholds A v τ C₀ L := by
  have hh := Setup.cutoffs (e₀ := fun n => 2^A.lower n) ha v τ C₀ (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨a,hh'⟩ := eventually_atTop.mp ((Scan.word_room v τ A).and
    ((Labels.scales v τ F.positive.2.2.2.2.2.1).and
      ((Scan.guard_room B C₀).and (vote_room τ C₀))))
  filter_upwards [hh,eventually_ge_atTop a] with L hc h
  exact ⟨hc,fun _ hn => (hh' _ (h.trans hn)).1,fun _ hn => (hh' _ (h.trans hn)).2.1,
    fun _ hn => (hh' _ (h.trans hn)).2.2.1,fun _ hn => (hh' _ (h.trans hn)).2.2.2⟩

namespace Supply
variable (s : Supply H τ C N U)

theorem thresholds_at (hr : Thresholds A v τ C₀ L) :
    Thresholds A s.P.kit s.P.B C₀ L :=
  s.transfer (Q := fun _ w j => Thresholds A w j C₀ L) hr

theorem guards_at (hr : Thresholds A v τ C₀ L) (hc : 65 ≤ C) (ht : idx (N+1)+3 ≤ U) :
    A.Guards s.P (supportAt N) C₀ N L s.z.law s.word (Scan.guardBill s.z N L B C₀) :=
  Scan.guards s.z s.ready hc (original N) (ht.trans_lt s.last) hr.guard A

end Supply
end
end Erdos1183.World
