import Erdos1183.TreeChoose
import Mathlib.Tactic.FieldSimp

/-! Deterministic and average costs of single-copy defects. A finite
charge is indexed by its starting site and positive interval length.
A prescribed site may pay for a polynomial number of possible ideals. -/

namespace Erdos1183.Tree.Defect
open Finset
open scoped Classical BigOperators

variable {Ω Θ α : Type*} [Fintype Ω] [Fintype Θ]
    [PartialOrder α] [Fintype α] [DecidableEq α]
    {N x n j k : ℕ} {C : ℝ} {μ : Law Ω}
    {w : ℕ → Bool} {color : Bool} {P : Node α} {wt : α → ℕ}
    {f : ℕ → ℕ → ℝ} {V : Finset α}

noncomputable def bill (N : ℕ) (f : ℕ → ℕ → ℝ) (x : ℕ) :=
  ∑ j ∈ range (N+1), f x (j+1)

theorem nonneg (hf : ∀ x n, 0 ≤ f x n) (N x : ℕ) :
    0 ≤ bill N f x := sum_nonneg fun _ _ => hf _ _

theorem here (hf : ∀ x n, 0 ≤ f x n) (hx : 0 < n) (hn : n ≤ N+1) :
    f x n ≤ bill N f x := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  exact single_le_sum (f := fun j => f x (j+1)) (fun _ _ => hf _ _)
    (mem_range.mpr (by omega))

theorem paid (hf : ∀ x n, 0 ≤ f x n) (hp : P.Feasible wt w color N)
    (hv : V ∈ traces P.carry)
    (h : (P.copies:ℝ)^2 * P.score ≤ f (P.start wt V) (P.length wt)) :
    (P.score:ℝ) ≤ P.cost wt (bill N f) := by
  have hn : P.length wt ≤ N+1 := by
    have := hp.fits
    unfold Node.length
    omega
  have hp' : 0 < (P.copies:ℝ) := Nat.cast_pos.mpr P.copies_pos
  have he := potential_site (P.start wt) (nonneg hf N) hv
    (show 0 ≤ weight wt P.active from Nat.zero_le _)
  rw [Nat.add_zero] at he
  exact le_of_mul_le_mul_left ((h.trans (here hf (Nat.zero_lt_succ _) hn)).trans he)
    (pow_pos hp' 2)

theorem telescopes (C : ℝ) (N : ℕ) :
    (∑ j ∈ range N, C / ((((j+1:ℕ):ℝ)) * ((j+2:ℕ):ℝ))) =
      C - C / ((N+1:ℕ):ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    field_simp
    ring

theorem total (hC : 0 ≤ C) {q : ℕ → ℝ}
    (h : ∀ n, 0 < n → n ≤ N+1 → q n * ((n:ℝ)*(n+1:ℕ)) ≤ C) :
    (∑ j ∈ range (N+1), q (j+1)) ≤ C := by
  refine le_trans ?_ ((telescopes C (N+1)).le.trans
    (sub_le_self _ (div_nonneg hC (Nat.cast_nonneg _))))
  apply sum_le_sum
  intro j hj
  rw [le_div_iff₀ (by positivity)]
  exact h _ (Nat.zero_lt_succ _) (mem_range.mp hj)

variable {ν : Law Θ} {law : Θ → Law Ω} {charge : Θ → Ω → ℕ → ℕ → ℝ}

def Budget (ν : Law Θ) (law : Θ → Law Ω) (charge : Θ → Ω → ℕ → ℕ → ℝ)
    (N : ℕ) (C : ℝ) : Prop :=
  ∀ x ≤ N, ∀ n, 0 < n → n ≤ N+1 →
    ν.E (fun θ => (law θ).E (fun ω => charge θ ω x n)) * ((n:ℝ)*(n+1:ℕ)) ≤ C

theorem Budget.site (h : Budget ν law charge N C) (hC : 0 ≤ C) (hx : x ≤ N) :
    ν.E (fun θ => (law θ).E (fun ω => bill N (charge θ ω) x)) ≤ C := by
  have hsum (θ : Θ) :
      (law θ).E (fun ω => bill N (charge θ ω) x) =
        ∑ j ∈ range (N+1), (law θ).E (fun ω => charge θ ω x (j+1)) :=
    (law θ).E_sum _ (fun j ω => charge θ ω x (j+1))
  simp_rw [hsum]
  rw [ν.E_sum _ (fun j θ => (law θ).E (fun ω => charge θ ω x (j+1)))]
  exact total hC (h x hx)

theorem Budget.mean (h : Budget ν law charge N C) (hC : 0 ≤ C) :
    ν.E (fun θ => (law θ).E (defectSum N (fun ω => bill N (charge θ ω)))) ≤
      C * (N+1:ℕ) := by
  have hsum (θ : Θ) :
      (law θ).E (defectSum N (fun ω => bill N (charge θ ω))) =
        ∑ x ∈ range (N+1), (law θ).E (fun ω => bill N (charge θ ω) x) :=
    (law θ).E_sum _ (fun x ω => bill N (charge θ ω) x)
  simp_rw [hsum]
  rw [ν.E_sum _ (fun x θ => (law θ).E (fun ω => bill N (charge θ ω) x))]
  exact (sum_le_sum (s := range (N+1)) (g := fun _ => C)
    (fun _ hx => h.site hC (Nat.lt_succ_iff.mp (mem_range.mp hx)))).trans (by simp [mul_comm])

end Erdos1183.Tree.Defect

