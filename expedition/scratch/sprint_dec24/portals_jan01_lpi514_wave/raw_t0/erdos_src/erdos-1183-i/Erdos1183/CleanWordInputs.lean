import Erdos1183.CleanPlusFinal
import Erdos1183.CleanSiteFinal
import Erdos1183.CleanTinyFinal
import Erdos1183.WorldInspection
import Erdos1183.TreeAddressLegal

/-! A common finite-state interface for the fixed-site and
many-start estimates on every eligible address. All lower
thresholds are independent of the ambient length. -/

namespace Erdos1183.World.Scan
open Finset Filter Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {B H a i j r D R N L m n t C x τ : ℕ} {F : Profile B}
    {A : Setup F} {v : Kit H} {P : World} {S : Finset ℕ}

structure WordRoom (v : Kit H) (τ : ℕ) (A : Setup F) (n : ℕ) : Prop where
  localSite : SiteRoom τ B n
  firstSign : PlusRoom v τ A n
  small : Lid.Tiny.Room A.denomPeak τ n

theorem word_room (v : Kit H) (τ : ℕ) (A : Setup F) :
    ∀ᶠ n in atTop, WordRoom v τ A n := by
  filter_upwards [site_room τ B,plus_room v τ A,Lid.Tiny.ready A.denomPeak τ]
    with n hs hp ht
  exact ⟨hs,hp,ht⟩

def treeEnd (N : ℕ) := max (idx (N+1)) (endSites N)

structure WordInputs {Ω : Type} [Fintype Ω] (v : Kit H) (m τ N L : ℕ) (A : Setup F)
    (μ : Law Ω) (word : Ω → ℕ → Bool) : Prop extends SiteOffers v m τ B N L μ word where
  tail : DisjointTail μ word A.denomPeak N L
  many : F.Supplied (fun n => 2^A.lower n) N L μ word
  layout : ∀ n ≥ L, n ≤ N+1 → ∃ i, F.LayoutFits v.book m i (2^A.lower n) n
  sparse : ∀ r : Address, Address.Legal F N L r → ∀ b : Bool,
    Address.Supports μ r v.book m (seedExact τ (idx r.n)) (uAt r.n*lg r.n)
      (Address.arity F r.n) (fun ω => r.sites (word ω) b)

theorem word_inputs (z : P.State S C (t+1)) (h : P.Conditions C) (hc : 65 ≤ C)
    (hz : P.shift = 0) (hs : range (N+1) ⊆ S) (ht : border (idx (N+1)) ≤ P.top)
    (hu : treeEnd N < P.day (t+1)) (hr : ∀ n ≥ L, WordRoom v P.B A n)
    (hv : P.book = v.book) :
    WordInputs v P.top P.B N L A z.law (fun q => (z.read q).output P (P.day t)) := by
  obtain ⟨hi,he⟩ := max_lt_iff.mp hu
  have hq := offers z h.soft hz hs he (fun n hn => (hr n hn).localSite) hv
  have hp := fun n hn => (hr n hn).firstSign
  refine ⟨hq,Lid.Tiny.disjoint z h.ready hc A.denom_pos
    (fun n hn => (hr n hn).small) hs ht hi,supplied z h.soft hs ht hp hv,
    fun _ hn hh => layouts ht hp hn hh,?_⟩
  intro r hL b
  exact hq.seed.supports hL.enough hL.size hL.support
    (hr _ hL.enough).localSite.three b

end
end Erdos1183.World.Scan
