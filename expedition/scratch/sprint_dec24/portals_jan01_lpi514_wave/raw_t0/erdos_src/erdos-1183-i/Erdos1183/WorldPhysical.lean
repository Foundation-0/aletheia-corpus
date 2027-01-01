import Erdos1183.WorldPaid
import Erdos1183.WorldConstants
import Erdos1183.TreeWorldGood
import Erdos1183.TerminalUnitPrice

/-! Select a rank word using all three terminal prices and the
common state. The remaining price can be expressed solely in
terms of a fixed finite support, independently of the state. -/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open scoped Classical
noncomputable section

variable {H B τ C L N U i n t : ℕ} {v : Kit H} {F : Profile B} {A : Setup F}

variable {C₀ D : ℕ}

open Terminal.Run

namespace Supply
variable (s : Supply H τ C N U)

theorem physical : HighTop s.P N := ⟨s.zero,s.high,s.roof⟩

theorem good (h : Thresholds A v τ C₀ L) (hc : 65 ≤ C) (ht : idx (N+1)+3 ≤ U)
    (hu : ∀ n ≥ L, n ≤ N+1 → UnitPrice A s.P (supportAt N) N C₀ (4*F.c+20) n) :
    GoodWord N (2*2) ((2:ℝ)^L+1) 64 :=
  (s.samples h.word hc).good_word (s.cutoff h.cutoff) (s.guards_at h hc ht) s.zero
    (Subset.refl _) (s.thresholds_at h).labels (s.inputs h.word hc).seed
    (s.colour_paid ht h) hu

end Supply

def LocalEstimate (A : Setup F) (C₀ : ℕ) :=
  ∀ H τ : ℕ, ∀ᶠ n in atTop, ∀ P : World, P.H = H → P.B = τ → ∀ N S,
    HighTop P N → n ≤ N+1 → MixedPrice A P S N C₀ (4*F.c+20) n

theorem certified_words_of_price (ha : A.legal) (hh : LocalEstimate A C₀) :
    ∃ L : ℕ, ∀ N : ℕ, GoodWord N (2*2) ((2:ℝ)^L+1) 64 := by
  obtain ⟨H,v⟩ := Growth.Design.kit.exists
  obtain ⟨τ,hs⟩ := (supplies v 65).exists
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((eventually_unit A H τ C₀ (4*F.c+20)).and (hh H τ))
  obtain ⟨L,hL,hl⟩ := ((thresholds ha v τ C₀).and (eventually_ge_atTop k)).exists
  refine ⟨L,?_⟩
  intro N
  obtain ⟨s⟩ := hs N (idx (N+1)+3)
  apply s.good hL le_rfl le_rfl
  intro n hn hw
  have h := hk n (hl.trans hn)
  intro Ω inst
  exact @h.1 s.P s.origin s.offset N (supportAt N) s.physical
    (fun {α} _ => @h.2 s.P s.origin s.offset N (supportAt N) s.physical hw α ‹Fintype α›) Ω inst

theorem linear_words_of_price (ha : A.legal) (hh : LocalEstimate A C₀) :
    LinearWords := by
  obtain ⟨L,h⟩ := certified_words_of_price ha hh
  exact Tree.linear_words (N₀ := 0) (K := (2:ℝ)^L+1) (H := 2*2) (C := 64)
    (by positivity) (by norm_num) (fun N _ => h N)

end
end Erdos1183.World
