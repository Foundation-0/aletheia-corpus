import Erdos1183.TerminalInvoice
import Erdos1183.TerminalCrowdPrice
import Erdos1183.CleanSeedPrice

/-! All stochastic inputs outside the direct mixed row estimates
are accounted for by the seed price and the common-anchor price. -/

namespace Erdos1183.Terminal.Run
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
variable {K N C D i n c : ℕ} {F : Profile K} {A : Tree.Compare.Clock.Setup F}
variable {S U : Finset ℕ} {P : World} {b : Bool}

structure HighTop (P : World) (N : ℕ) : Prop where
  zero : P.shift = 0
  high : border (idx (N+1)+3) ≤ P.top
  roof : N < P.book.D (P.top-1)

theorem Envelope.field (h : Envelope P S U N C c n) (ht : HighTop P N)
    (hl : P.B < idx n-C) :
    Anchor.Field P S U n (idx n-C) (idx n+3) :=
  ⟨hl,(border_mono (Nat.add_le_add_right (lg_mono (lg_mono h.width)) _)).trans ht.high,
    ht.zero,h.localEdge⟩

theorem Envelope.inside (h : Envelope P S U N C c n) (ht : HighTop P N) :
    ∀ x ∈ U, x < P.book.D (P.top-1) :=
  fun _ hx => (Nat.le_of_lt_succ (mem_range.mp (h.within hx))).trans_lt ht.roof

def MixedPrice (A : Tree.Compare.Clock.Setup F) (P : World) (S : Finset ℕ)
    (N C D n : ℕ) :=
  ∀ {Ω : Type} [Fintype Ω] (μ : Law Ω) (E : Set Ω) (X : Ω → Finset ℕ) (U : Finset ℕ)
    (b : Bool), Envelope P S U N C (F.c+3) n →
    (∀ ω ∈ E, X ω ⊆ U) →
    (∀ ω ∈ E, Remote.Truncated P.book P.top (padAt n) (X ω)) →
    (∀ ω ∈ E, Bad A P S N C b .mixed (idx n-C) n (X ω)) →
    Samples μ E X U (Anchor.fair P (idx n-C)) (fullRead P (idx n-C))
      (epoch P.B (idx n-C)) (rowLimit n) →
    μ.P E ≤ 1/(n:ℝ)^D

theorem unit_price (ht : HighTop P N) (hc : 2*C ≤ idx n)
    (ha : AnchorRoom P.H P.B C D (F.c+3) n) (hs : SeedRoom A P.B D n)
    (hm : MixedPrice A P S N C D n) :
    UnitPrice A P S N C D n := by
  intro Ω _ ν B Y T w f i hi hT hx hu hb hp
  cases f with
  | mixed =>
    change i = idx n-C at hi
    subst i
    exact hm ν B Y T w hT hx hu hb
      (FixedMixed.samples ht.zero hT.localEdge.inside (by omega) hp)
  | anchor =>
    change idx n-C ≤ i ∧ i ≤ idx n+3 at hi
    exact anchor_price (N := N) ha (hT.field ht ha.late) hi.1 hi.2 hT.size hx hp
      (fun ω h => (hb ω h).1) (fun ω h => (hb ω h).2)
  | seed =>
    change i = seedEpoch P.B (idx n) at hi
    subst i
    exact seed_price (C := C) hs ht.zero hT.localEdge.inside hT.size hx hp hb

theorem eventually_unit (A : Tree.Compare.Clock.Setup F) (H τ C D : ℕ) :
    ∀ᶠ n in atTop, ∀ P : World, P.H = H → P.B = τ → ∀ N S,
      HighTop P N → MixedPrice A P S N C D n → UnitPrice A P S N C D n := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [hi.eventually (eventually_ge_atTop (2*C)),anchor_room H τ C D (F.c+3),
    seed_room A τ D] with n hc ha hs
  intro P hh hτ N S ht hm
  subst τ H
  exact unit_price ht hc ha hs hm

end
end Erdos1183.Terminal.Run
