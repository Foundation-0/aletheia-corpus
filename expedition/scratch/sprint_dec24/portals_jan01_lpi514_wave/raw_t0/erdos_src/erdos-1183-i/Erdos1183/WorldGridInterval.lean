import Erdos1183.WorldCrowdBound
import Erdos1183.TerminalRowRoom

/-! The window for a grid of ordinary height lies inside the entire
interval of crowded-row tests. The lower edge survives division by a
grid stride. -/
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

variable {T : Recipe.Tuning}
variable (h : Trial A P S U N C n μ E X) (z : RowRoom A D C P.H P.B n)

namespace Trial
include z

theorem grid_margin (ht : T.Large n (uAt n) (wAt n) (A.lower n)) (hi : A.lower n ≤ i) :
    T.Q * (max (uAt n) T.V * P.book.D (idx n-C)) ≤ 2^i := by
  have hw : uAt n ≤ 2^wAt n :=
    ((Nat.le_self_pow (by decide : (64:ℕ) ≠ 0) _).trans ht.slow).trans Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul (ht.Q.trans hw)
    (Nat.mul_le_mul_right _ ((max_le le_rfl ht.V).trans hw))).trans ?_
  exact (z.start P.kit).trans (Nat.pow_le_pow_right (by decide) hi)

theorem grid_interval (ht : T.Large n (uAt n) (wAt n) (A.lower n))
    (hv : (T.atSize n (uAt n) (wAt n) (A.lower n)).Valid)
    (hi : i ∈ (T.atSize n (uAt n) (wAt n) (A.lower n)).bands)
    (hd : ((T.atSize n (uAt n) (wAt n) (A.lower n)).plan i).Allowed d)
    (hg : g ≤ max (uAt n) T.V) (he : g*e = d) :
    P.book.D (idx n-C) ≤ e ∧ e ≤ n^2 := by
  have h₀ := hd.1
  have h₁ : 2^i ≤ T.Q*d := hd.2.1
  have h₂ : d < 2*2^i := hd.2.2
  have h₃ : 0 < g := Nat.pos_of_ne_zero (by intro hg;rw [hg,zero_mul] at he;omega)
  have hv' := hv.extent hi
  change T.B*lg n*(2*2^i) ≤ n^2 at hv'
  have hl : 0 < lg n := lt_of_lt_of_le (by decide : 0 < lg 32) (lg_mono z.large)
  have hm := grid_margin z ht (mem_filter.mp hi).2
  have hh := Nat.le_of_mul_le_mul_left (hm.trans h₁) T.pos
  constructor
  · exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ hg).trans (hh.trans he.ge)) h₃
  have hu : 0 < T.B*lg n := Nat.mul_pos T.capRatio hl
  exact ((Nat.le_mul_of_pos_left _ h₃).trans he.le).trans
    (h₂.le.trans ((Nat.le_mul_of_pos_left _ hu).trans hv'))

end Trial
end
end Erdos1183.World
