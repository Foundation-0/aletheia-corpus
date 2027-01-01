import Erdos1183.CleanRowSeed
import Erdos1183.TerminalFlavor
import Erdos1183.TreeGridPanel

/-! The seed price covers both grid scales simultaneously and
the cost of the three named sites of each candidate rectangle. -/

namespace Erdos1183.Terminal.Run
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree.Compare.Clock Recipe.Tuning
open scoped Classical
noncomputable section

variable {D R n i j C a b c K s J t τ : ℕ}

open Erdos1183.Tree.Dyadic
variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} {E : Set Ω} {X : Ω → Finset ℕ}
    {B : ℕ} {F : Profile B} {A : Erdos1183.Tree.Compare.Clock.Setup F} {P : World} {S U : Finset ℕ}

def seedFactor (τ R n : ℕ) : ℝ :=
  Real.exp (-(finalRate (budget (seedEpoch τ (idx n))) (seedEpoch τ (idx n))/8) *
    gridQuota (lg n/R/128) (uAt n))

structure SeedSide (τ D R n : ℕ) : Prop where
  size : 2^32*(uAt n+1)^9 ≤ lg n/R/128
  fee : seedFactor τ R n * 2^(rowExponent D n) ≤ 1

theorem seed_side (τ D R : ℕ) (hr : 0 < R) :
    ∀ᶠ n in atTop, SeedSide τ D R n := by
  filter_upwards [row_seed τ D R hr,lg_large.eventually (eventually_gt_atTop 0),
    row_index.eventually (parameter_low (2^32*2^9*128*R) 9)] with n h hg hu
  refine ⟨?_,h⟩
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
  apply (Nat.le_div_iff_mul_le hr).mpr
  have hp : 1 ≤ uAt n := Nat.pow_pos (by decide)
  calc
    _ ≤ 2^32*(2*uAt n)^9*128*R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    _ = 2^32*2^9*128*R*(uAt n)^9 := by rw [mul_pow]; ring
    _ ≤ _ := hu.trans (lg_lo hg)

def seedAllowance (F : Profile B) (D : ℕ) := (F.c+3)*3+(D+1)

structure SeedRoom (A : Erdos1183.Tree.Compare.Clock.Setup F) (τ D n : ℕ) : Prop where
  large : 2 ≤ n
  reach : Reach (seedExact τ (idx n)) (gridReach (idx n))
  light : SeedSide τ (seedAllowance F D) A.light.A n
  heavy : SeedSide τ (seedAllowance F D) A.heavy.A n

theorem seed_room (A : Erdos1183.Tree.Compare.Clock.Setup F) (τ D : ℕ) : ∀ᶠ n in atTop, SeedRoom A τ D n := by
  filter_upwards [eventually_ge_atTop 2,row_index.eventually (seed_reach τ),
    seed_side τ (seedAllowance F D) _ A.light.threshold,
    seed_side τ (seedAllowance F D) _ A.heavy.threshold] with n hn hv hl hh
  exact ⟨hn,hv,hl,hh⟩

theorem SeedSide.paid (h : SeedSide τ (seedAllowance F D) R n) (hu : U.card ≤ n^(F.c+3)) :
    (U.card:ℝ)^3*seedFactor τ R n*n^(D+1) ≤ 1 := by
  have hv : (U.card:ℝ) ≤ n^(F.c+3) := by exact_mod_cast hu
  have hp : 0 ≤ seedFactor τ R n := (Real.exp_pos _).le
  have ht : Bits (n^(seedAllowance F D)) (rowExponent (seedAllowance F D) n) := by
    unfold rowExponent
    rw [mul_comm]
    exact (show Bits n (lg n+1) from (lg_hi _).le).pow_le (Nat.le_add_right _ _)
  calc
    _ ≤ ((n:ℝ)^(F.c+3))^3*seedFactor τ R n*n^(D+1) := by gcongr
    _ = seedFactor τ R n*n^(seedAllowance F D) := by
      rw [← pow_mul,seedAllowance,pow_add (n:ℝ) ((F.c+3)*3) (D+1)]
      ring
    _ ≤ seedFactor τ R n*2^(rowExponent (seedAllowance F D) n) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast ht.le) hp
    _ ≤ _ := h.fee

end
end Erdos1183.Terminal.Run
