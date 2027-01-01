import Erdos1183.TreeVoteCarrier
import Erdos1183.TreeVoteFund
import Erdos1183.TerminalInvoice

/-! A single safe support for every outcome-dependent realization
of one history. Sitewise safety is deterministic under the law. -/

namespace Erdos1183.Tree.Compare.Clock.Labels
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Address
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} {B H L N C i j m n τ : ℕ} {r u : Address} {F : Profile B}
    {A : Setup F} {P : World} {S : Finset ℕ} {w : Ω → ℕ → Bool}
    {ω : Ω} {t : Tag} {s : List Name} {f : Flavor} {b : Bool}

def support (F : Profile B) (P : World) (S : Finset ℕ) (N C : ℕ) (d : History) :=
  (d.envelope F).filter fun y => y ∈ range (N+1) ∧
    Anchor.Collar P S {y} d.n (idx d.n-C) ∧
    Anchor.TierCollar P S {y} N (idx d.n-C)

theorem envelope (h : Legal F N L r) (hl : 2 ≤ L) :
    Envelope P S (support F P S N C r.history) N C (F.c+3) r.n := by
  refine ⟨fun _ hx => (mem_filter.mp hx).2.1,
    (card_filter_le ..).trans (h.envelope hl), h.size,?_,?_⟩
  · intro y hy
    exact (mem_filter.mp hy).2.2.1 _ (mem_singleton_self _)
  intro y hy
  exact (mem_filter.mp hy).2.2.2 _ (mem_singleton_self _)

theorem inside (h : Legal F N L r) (hp : Past F r) (hl : 2 ≤ L)
    (hs : P.shift = 0) (hS : range (N+(N+1)^4+1) ⊆ S)
    (hc : Collar.Safe P.book C N r) :
    r.region ⊆ support F P S N C r.history := by
  intro y hy
  obtain ⟨h₁,h₂⟩ := Collar.world h hl hs hS hc
  refine mem_filter.mpr ⟨hp.subset hy,h.support hy,?_,?_⟩
  · intro x hx
    obtain rfl := mem_singleton.mp hx
    exact h₁ _ hy
  intro x hx
  obtain rfl := mem_singleton.mp hx
  exact h₂ _ hy

theorem shaded (h : Legal F N L r) (w : ℕ → Bool) (b : Bool) :
    r.sites w b ⊆ colour w b 0 (N+1) := by
  intro x hx
  obtain ⟨ht,hb⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_image.mpr ⟨x,h.support ht,Nat.zero_add x⟩,hb⟩

theorem restricted (h : Remote.Truncated P.book P.top (padAt r.n) r.region)
    (w : ℕ → Bool) (b : Bool) :
    Remote.Truncated P.book P.top (padAt r.n) (r.sites w b) :=
  ⟨fun _ hx _ hy => h.same _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1⟩

theorem agree {Z Z' : Fin s.length → Address} {ω' : Ω}
    (h : Found A P S C N L w s ω (m,i,some f,b) Z)
    (h' : Found A P S C N L w s ω' (m,i,some f,b) Z') (j : Fin s.length) :
    (Z j).history = (Z' j).history := by
  have hh : Sum.inr ((Z j).history,(m,i,some f,b)) =
      (Sum.inr ((Z' j).history,(m,i,some f,b)) : Name) := (h.named j).trans (h'.named j).symm
  exact (Prod.mk.inj (Sum.inr.inj hh)).1

theorem same {Z Z' : Fin s.length → Address} {ω' : Ω}
    (h : Found A P S C N L w s ω (m,i,none,b) Z)
    (h' : Found A P S C N L w s ω' (m,i,none,b) Z') (j : Fin s.length) :
    Z j = Z' j := by
  have hh : Sum.inl (Z j,b) = (Sum.inl (Z' j,b) : Name) := (h.named j).trans (h'.named j).symm
  exact (Prod.mk.inj (Sum.inl.inj hh)).1

end
end Erdos1183.Tree.Compare.Clock.Labels
