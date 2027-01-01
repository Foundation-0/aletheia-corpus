import Erdos1183.TreeFunding

/-! Combine the root and propagation prices for a concrete catalogue
and transfer a local certification statement to a single good word. -/

namespace Erdos1183.Tree.Catalogue
open Finset Address Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {β κ Ω ι Θ : Type*} [Fintype Ω] [Fintype Θ]
    {B N k : ℕ} {F : Profile B} {R H K D : ℝ}
    {ν : Law Θ} {law : Θ → Law Ω} {cat : Θ → Catalogue β κ Ω ι}
    {price : Θ → β → ℝ} {quick : Θ → Address → Finset β}
    {localFee : Θ → Ω → ℕ → ℕ → ℝ}
    {word : Θ → Ω → ℕ → Bool}

structure Backed (F : Profile B) (law : Θ → Law Ω) (cat : Θ → Catalogue β κ Ω ι)
    (price : Θ → β → ℝ) (quick : Θ → Address → Finset β)
    (N k : ℕ) (R : ℝ) : Prop where
  small : k+4 ≤ F.c
  funded : ∀ θ, (cat θ).Funded F (price θ) (quick θ)
  lists : ∀ θ, ((cat θ).system F).Supported (law θ) (price θ)
  roots : ∀ θ x, x ≤ N → ∀ n, 0 < n → n ≤ N+1 →
    (∑ b ∈ (cat θ).tests (root x n), price θ b) * n^(k+4) ≤ R

noncomputable def extra (cat : Θ → Catalogue β κ Ω ι) (F : Profile B) (N k : ℕ)
    (θ : Θ) := Defect.rootCharge ((cat θ).system F) (N+1) k root

theorem Backed.budget (h : Backed F law cat price quick N k R) :
    Defect.Budget ν law (extra cat F N k) N (2*(R+1)) := by
  refine Defect.root_budget h.lists (fun θ => (h.funded θ).costs) ?_
  intro θ x hx n hn hN
  rw [add_mul]
  exact add_le_add (h.roots θ x hx n hn hN) (root_bill _ _ _ h.small)

noncomputable def pay (cat : Θ → Catalogue β κ Ω ι) (F : Profile B) (N k : ℕ)
    (localFee : Θ → Ω → ℕ → ℕ → ℝ) (θ : Θ) (ω : Ω) (x n : ℕ) :=
  localFee θ ω x n + extra cat F N k θ ω x n

theorem Backed.select (h : Backed F law cat price quick N k R)
    (hR : 0 ≤ R) (hH : 0 ≤ H) (hK : 1 ≤ K) (hD : 0 ≤ D)
    (hf : ∀ θ ω x n, 0 ≤ localFee θ ω x n)
    (hc : Defect.Budget ν law localFee N D)
    (hi : ∀ θ, 0 < ν.mass θ → ∀ ω, 0 < (law θ).mass ω →
      Defect.Ready ((cat θ).system F) (N+1) k root N ω (word θ ω)
        (Defect.bill N (pay cat F N k localFee θ ω)) H K) :
    GoodWord N H K (2*(D+2*(R+1)+1)) := by
  have hn : ∀ θ ω x n, 0 ≤ pay cat F N k localFee θ ω x n :=
    fun _ _ _ _ => add_nonneg (hf _ _ _ _) (Defect.root_nn _ _ _ _ _ _ _)
  refine (hc.plus h.budget).word (word := word) (by positivity) hn ?_
  intro θ hθ ω hω
  exact (hi θ hθ ω hω).certified (hn θ ω) hH hK
    (fun x n => le_add_of_nonneg_left (hf θ ω x n))

end Erdos1183.Tree.Catalogue


