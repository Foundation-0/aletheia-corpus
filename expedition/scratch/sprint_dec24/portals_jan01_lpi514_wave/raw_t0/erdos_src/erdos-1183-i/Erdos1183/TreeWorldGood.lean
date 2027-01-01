import Erdos1183.TreeVoteTerminal
import Erdos1183.TreeVoteJoint
import Erdos1183.TreeGuardTransfer

/-! All four classes of named leaves have paid for themselves.
This is the complete tree deduction for one finite physical word. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Address
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {B L N C : ℕ} {F : Profile B}
    {A : Setup F} {P : World} {S : Finset ℕ} {w : Ω → ℕ → Bool}
    {e₀ : ℕ → ℕ} {g : Ω → ℕ → ℕ → ℝ}

namespace Labels

theorem encoded (hp : P.shift = 0) (hS : range (N+(N+1)^4+1) ⊆ S)
    (hl : 2 ≤ L) (hy : F.floor (exponent B) ≤ L) (ht : idx (N+1) < P.top)
    (hs : ∀ n ≥ L, Scale P.kit P.B F.R n)
    (h₀ : Seeded P.kit P.top P.B N L μ w)
    (h₁ : Reports P S C N L μ w) (h₂ : ∀ n ≥ L, n ≤ N+1 → UnitPrice A P S N C (rate F) n) :
    ((votes A P S C N L w).system F).Encoded μ name (price F) := by
  intro s
  change μ.P (fail A P S C N L w s) ≤ _
  by_cases h : (fail A P S C N L w s).Nonempty
  · obtain ⟨⟨m,i,f,b⟩,Z,hz⟩ := choose_found h
    obtain ⟨ω,hω⟩ := h
    obtain ⟨j₀⟩ := (found hω).1
    cases f with
    | none => exact seed hp hy ht hs h₀ j₀ hω Z hz
    | some f => exact terminal hp hl hS h₁ h₂ j₀ hω Z hz
  rw [Set.not_nonempty_iff_eq_empty.mp h]
  simpa [Law.P,Law.E,Law.ind,Law.cut] using Words.weight_nn (price_nn F) s

theorem priced (hp : P.shift = 0) (hS : range (N+(N+1)^4+1) ⊆ S)
    (hl : 2 ≤ L) (hy : F.floor (exponent B) ≤ L) (ht : idx (N+1) < P.top)
    (hs : ∀ n ≥ L, Scale P.kit P.B F.R n)
    (h₀ : Seeded P.kit P.top P.B N L μ w)
    (h₁ : Reports P S C N L μ w) (h₂ : ∀ n ≥ L, n ≤ N+1 → UnitPrice A P S N C (rate F) n) :
    (votes A P S C N L w).Priced F N μ name (price F) (cheap F L) 2 :=
  ⟨funded hy hs,encoded hp hS hl hy ht hs h₀ h₁ h₂,
    fun x _ n _ _ => roots P.kit P N C P.B hy hs x n⟩

end Labels

theorem Setup.Samples.good_word (h : Setup.Samples A P.kit P.top P.B N L e₀ μ w)
    (hc : Setup.Cutoff A P.kit P.B C L e₀) (hg : Setup.Guards A P S C N L μ w g)
    (hp : P.shift = 0) (hS : range (N+(N+1)^4+1) ⊆ S)
    (hs : ∀ n ≥ L, Labels.Scale P.kit P.B F.R n)
    (h₀ : Seeded P.kit P.top P.B N L μ w) (h₁ : Labels.Reports P S C N L μ w)
    (h₂ : ∀ n ≥ L, n ≤ N+1 → UnitPrice A P S N C (4*F.c+20) n) :
    GoodWord N (2*2) ((2:ℝ)^L+1) 64 := by
  rw [show (64:ℝ) = 2*(8+8+4+2*(2+1)+4+1+1) by norm_num]
  exact h.guarded_good hc hg (by norm_num)
    (Labels.priced hp hS hc.min hc.raised h.top hs h₀ h₁ h₂)
    (Labels.projects A P S C N L w h.top hs) (Labels.passed hs)

open Asymptotics

theorem theta_of_physical {N₀ : ℕ} (L : ℕ)
    (h : ∀ N ≥ N₀, GoodWord N (2*2) ((2:ℝ)^L+1) 64) :
    (fun n : ℕ => (Erdos1183.f n : ℝ)) =Θ[atTop] erdos_1183.parts.i.answer :=
  theta_of_good (by norm_num) (by positivity) h

end
end Erdos1183.Tree.Compare.Clock
