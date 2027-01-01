import Erdos1183.WorldTrial
import Erdos1183.TerminalCapBill

/-! All long arithmetic progressions on a footprint. Each possible
step is charged to the first two sites, even when the ambient word
is much longer than the local scale. -/
namespace Erdos1183.World
open Finset Law Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Erdos1183.Tree Erdos1183.Tree.Compare.Clock Erdos1183.Tree.Dyadic
open Terminal.Run
open scoped Classical
noncomputable section

variable {H B τ C D L N n : ℕ} {F : Profile B} {A : Setup F} {P : World}
variable {S U : Finset ℕ} {Ω : Type} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}

open Terminal
variable {i a d e g l r j s V K : ℕ} {Y : Finset ℕ}

theorem pay_bits {b q : ℕ} (hq : q+1 ≤ b) :
    (2*(1/2:ℝ)^b)*2^q ≤ 1 := by
  rw [one_div,inv_pow,mul_comm (2:ℝ),mul_assoc,mul_comm 2 (2^q),← pow_succ,
    inv_mul_le_iff₀ (by positivity),mul_one]
  exact pow_le_pow_right₀ (by norm_num) hq

namespace Trial
variable (h : Trial A P S U N C n μ E X)
include h

theorem caps {q : ℕ} (hf : FairRange P.kit U P.top (idx n-C) s)
    (ha : back (idx n-C) ≤ idx n-C) (hs : 0 < s)
    (hl : (s+1)/2 ≤ rowLimit n) (hq : q+1 ≤ (s+1)/2) :
    Costs μ E q (U.card^2) (fun ω => ∀ d ≥ P.book.D (idx n-C), RowBound (X ω) d s) := by
  have hu := hf.caps ha hs h.subset (h.samples.pure hl) (by positivity)
  have hμ := μ.P_mono
    (A := {ω | ω ∈ E ∧ ¬∀ d ≥ P.book.D (idx n-C), RowBound (X ω) d s})
    (B := {ω | ω ∈ E ∧ ∃ d ≥ P.book.D (idx n-C), ¬RowBound (X ω) d s}) (by
      intro ω hw
      have hh := hw.2
      push Not at hh
      exact ⟨hw.1,hh⟩)
  refine (mul_le_mul_of_nonneg_right (hμ.trans hu) (by positivity : 0 ≤ (2:ℝ)^q)).trans ?_
  rw [mul_assoc,Nat.cast_pow]
  exact mul_le_of_le_one_right (by positivity) (pay_bits hq)

end Trial
end
end Erdos1183.World
