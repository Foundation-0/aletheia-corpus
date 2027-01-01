import Erdos1183.TreeFee

/-! Charge a failing fixed root address at its own base and length.
There can be N different translates of a short root, so a global
probability bound for all addresses is unnecessary here. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]
    {N k : ℕ} {C H K : ℝ} {w : ℕ → Bool} {f : ℕ → ℝ}

namespace RootCertificate

variable {α : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {P : Node α} {wt : α → ℕ}

noncomputable def single (wt : α → ℕ) (hp : P.Separated) : Network wt Unit where
  state := fun _ => P
  stop := fun _ => True
  r := fun _ => 0
  low := fun _ => le_rfl
  high := fun _ => by norm_num
  sep := fun _ => hp
  expand := fun _ hv => False.elim (hv trivial)
  fits := fun _ hv => False.elim (hv trivial)
  meets := fun _ hv => False.elim (hv trivial)
  grows := fun _ hv => False.elim (hv trivial)

noncomputable def stop (hp : P.Separated) (hH : 0 ≤ H)
    (hc : (P.score:ℝ) ≤ K * ((P.length wt:ℝ) + P.cost wt f)) :
    RootCertificate P wt f H K where
  V := Unit
  finite := inferInstance
  graph := single wt hp
  root := ()
  first := rfl
  cross := fun _ => 0
  paid := ⟨fun _ _ => hc.trans (le_of_eq (zero_add _).symm),fun _ hv => False.elim (hv trivial)⟩
  budget := by
    intro D _ _
    simpa [Flow.total] using mul_nonneg hH ((single wt hp).n_nn ())

end RootCertificate

namespace Defect

variable {V β κ : Type*} {S : Words.System V β κ Ω} {d : ℕ}
    {ν : Law Θ} {law : Θ → Law Ω} {root : ℕ → ℕ → V}

noncomputable def rootCharge (S : Words.System V β κ Ω) (d k : ℕ) (root : ℕ → ℕ → V)
    (ω : Ω) (x n : ℕ) :=
  penalty n k {ω | S.fails d (root x n) ω} ω

omit [Fintype Ω] in
theorem root_nn (S : Words.System V β κ Ω) (d k : ℕ) (root : ℕ → ℕ → V)
    (ω : Ω) (x n : ℕ) : 0 ≤ rootCharge S d k root ω x n :=
  penalty_nn _ _ _ _

theorem root_budget {sys : Θ → Words.System V β κ Ω}
    {price : Θ → β → ℝ} {branch : Θ → V → ℝ}
    (hs : ∀ θ, (sys θ).Supported (law θ) (price θ))
    (hb : ∀ θ, (sys θ).toMenu.Costs (price θ) (branch θ))
    (hr : ∀ θ x, x ≤ N → ∀ n, 0 < n → n ≤ N+1 →
      ((∑ b ∈ (sys θ).primitive (root x n), price θ b) + branch θ (root x n)) * n^(k+4) ≤ C) :
    Budget ν law (fun θ => rootCharge (sys θ) d k root) N (2*C) := by
  apply Budget.penalties
  intro θ x hx n hn hN
  exact (mul_le_mul_of_nonneg_right ((hs θ).failure_bound (hb θ) d (root x n))
    (by positivity)).trans (hr θ x hx n hn hN)

def Ready (S : Words.System V β κ Ω) (d k : ℕ) (root : ℕ → ℕ → V)
    (N : ℕ) (ω : Ω) (w : ℕ → Bool) (f : ℕ → ℝ) (H K : ℝ) : Prop :=
  ∀ (α : Type) [PartialOrder α] [Fintype α] [DecidableEq α]
    (wt : α → ℕ) (x : ℕ) (b : Bool),
    (∀ y, 0 < wt y) → (Node.root α x).Feasible wt w b N →
    let P := Node.root α x
    (P.score:ℝ) ≤ K * ((P.length wt:ℝ) + P.cost wt f) ∨
      (P.score ≤ P.length wt ^ k ∧
       (¬ S.fails d (root x (P.length wt)) ω → Nonempty (RootCertificate P wt f H K)))

omit [Fintype Ω] in
theorem Ready.certified {ω : Ω} {fee : ℕ → ℕ → ℝ}
    (h : Ready S d k root N ω w (bill N fee) H K)
    (hf : ∀ x n, 0 ≤ fee x n) (hH : 0 ≤ H) (hK : 1 ≤ K)
    (hp : ∀ x n, rootCharge S d k root ω x n ≤ fee x n) :
    Certified N w (bill N fee) H K := by
  intro α _ _ _ wt x b hw hfit
  let P := Node.root α x
  have hs := Node.root_separated α x
  rcases h α wt x b hw hfit with h | ⟨hsize,hpass⟩
  · exact ⟨RootCertificate.stop hs hH h⟩
  by_cases he : S.fails d (root x (P.length wt)) ω
  · have hv : P.copies ≤ P.length wt := by
      show (traces (∅ : Finset α)).card ≤ _
      rw [Node.traces_nil,card_singleton]
      exact Nat.succ_pos _
    have hi : ∅ ∈ traces P.carry := trace_empty _
    have hb := penalty_pays hv hsize (k := k)
      (A := {u | S.fails d (root x (P.length wt)) u}) (ω := ω) he
    have h₀ : P.start wt ∅ = x := by simp [Node.start,P,Node.root,weight]
    have hp' := hp x (P.length wt)
    have hc := paid hf hfit hi (by rw [h₀];exact hb.trans hp')
    refine ⟨RootCertificate.stop hs hH (hc.trans ?_)⟩
    have hn := P.cost_nn wt (nonneg hf N)
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_left (add_nonneg (Nat.cast_nonneg _) hn) hK)
  · exact hpass he

theorem Budget.word {f : Θ → Ω → ℕ → ℕ → ℝ} {word : Θ → Ω → ℕ → Bool}
    (h : Budget ν law f N C) (hC : 0 ≤ C) (hf : ∀ θ ω x n, 0 ≤ f θ ω x n)
    (hc : ∀ θ, 0 < ν.mass θ → ∀ ω, 0 < (law θ).mass ω →
      Certified N (word θ ω) (bill N (f θ ω)) H K) : GoodWord N H K (2*(C+1)) := by
  refine GoodWord.of_phases ν law (word := word) (cost := fun θ ω => bill N (f θ ω))
    (fail := fun _ => ∅) hC (fun θ ω => nonneg (hf θ ω) N) (h.mean hC) ?_
    (fun θ ht ω hw _ => hc θ ht ω hw)
  intro θ _
  simp [Law.P,Law.E,Law.ind,Law.cut]

end Defect
end Erdos1183.Tree

