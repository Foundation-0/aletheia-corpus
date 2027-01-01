import Erdos1183.TreeWordRisk
import Erdos1183.TreeFee

/-! Add the two large-step row tests to the single-copy defect bill.
Both colours use the same physical key geometry and two thresholds,
but each probability estimate is for one prescribed colour. -/

namespace Erdos1183.Tree.Dyadic.Profile
open Finset Defect Word
open scoped Classical BigOperators

variable {Ω Θ : Type} [Fintype Ω] [Fintype Θ]
    {B k N x n L : ℕ} {F : Profile B} {e₀ : ℕ → ℕ}
    {μ : Law Ω} {ν : Law Θ} {law : Θ → Law Ω}
    {word : Θ → Ω → ℕ → Bool} {w : Ω → ℕ → Bool}

def floor (F : Profile B) (k : ℕ) := 2^(max F.lower ((k+8)*F.c*F.c))

theorem above (h : F.floor k ≤ n) : F.Large n ∧ (k+4+4)*F.c*F.c ≤ Nat.log 2 n := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (Nat.le_log_of_pow_le (by decide) h)
  exact ⟨⟨lt_of_lt_of_le (by unfold floor;positivity) h,h₁⟩,h₂⟩

def Fails (F : Profile B) (e₀ : ℕ → ℕ) (N L : ℕ)
    (w : Ω → ℕ → Bool) (b : Bool) (x n : ℕ) :=
  {ω | L ≤ n ∧ x+n ≤ N+1 ∧ F.NoTiny n (e₀ n) (colour (w ω) b x n) ∧
    ¬ F.Tests n (colour (w ω) b x n)}

def Supplied (F : Profile B) (e₀ : ℕ → ℕ) (N L : ℕ)
    (μ : Law Ω) (w : Ω → ℕ → Bool) : Prop :=
  ∀ n, L ≤ n → ∀ x, x+n ≤ N+1 → ∀ b,
    (∃ (U : Layout) (H r e : ℕ) (τ : ℤ),
    F.LayoutFits U H r (e₀ n) n ∧
    Many.Exposure μ (U.shifted H e τ) (interval x n) (fun ω => colour (w ω) b x n)) ∨
    (∃ (U : Layout) (H a i D : ℕ) (τ : ℤ),
      Geometry F (fun y : ℕ => U.plus H a i (τ+y)) (interval x n) n (e₀ n) D ∧
      Many.Exposure μ (fun y : ℕ => U.plus H a i (τ+y)) (interval x n)
        (fun ω => colour (w ω) b x n))

theorem Supplied.risk (h : F.Supplied e₀ N L μ w) (hB : 0 < B) (hL : F.floor k ≤ L)
    (b : Bool) (x n : ℕ) :
    μ.P (F.Fails e₀ N L w b x n) * n^(k+4) ≤ 2 := by
  by_cases hw : L ≤ n ∧ x+n ≤ N+1
  · obtain ⟨hn,hk⟩ := above (hL.trans hw.1)
    rcases h n hw.1 x hw.2 b with ⟨U,H,r,e,τ,hf,he⟩|⟨U,H,a,i,D,τ,hf,he⟩
    · refine le_trans ?_ (hf.risk hn hB hk e τ x b he)
      exact mul_le_mul_of_nonneg_right (μ.P_mono (fun _ hh => hh.2.2)) (by positivity)
    refine le_trans ?_ (risk_both hn hB hf (fun _ => colour_sub _ _ _ _) he hk)
    exact mul_le_mul_of_nonneg_right (μ.P_mono (fun _ hh => hh.2.2)) (by positivity)
  · have hempty : F.Fails e₀ N L w b x n = ∅ :=
      Set.eq_empty_of_forall_notMem (fun _ hh => hw ⟨hh.1,hh.2.1⟩)
    simp [hempty,Law.P,Law.E,Law.ind,Law.cut]

noncomputable def extra (F : Profile B) (e₀ : ℕ → ℕ) (N L k : ℕ)
    (w : Ω → ℕ → Bool) (ω : Ω) (x n : ℕ) :=
  penalty n k (F.Fails e₀ N L w false x n) ω +
    penalty n k (F.Fails e₀ N L w true x n) ω

omit [Fintype Ω] in
theorem extra_nn (F : Profile B) (e₀ : ℕ → ℕ) (N L k : ℕ)
    (w : Ω → ℕ → Bool) (ω : Ω) (x n : ℕ) :
    0 ≤ F.extra e₀ N L k w ω x n :=
  add_nonneg (penalty_nn _ _ _ _) (penalty_nn _ _ _ _)

theorem row_budget (h : ∀ θ, F.Supplied e₀ N L (law θ) (word θ))
    (hB : 0 < B) (hL : F.floor k ≤ L) :
    Budget ν law (fun θ => F.extra e₀ N L k (word θ)) N 8 := by
  have hh (b : Bool) : Budget ν law
      (fun θ ω x n => penalty n k (F.Fails e₀ N L (word θ) b x n) ω) N (2*2) :=
    Budget.penalties (fun θ x _ n _ _ => (h θ).risk hB hL b x n)
  rw [show (8:ℝ) = 2*2+2*2 by norm_num]
  exact (hh false).plus (hh true)

end Erdos1183.Tree.Dyadic.Profile

