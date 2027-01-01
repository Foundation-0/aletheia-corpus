import Erdos1183.CleanWitness

/-!
A literal comparison consumes a single seed query, the selected
coordinates in reached columns, and the pruning costs of those
columns. Its particular query and underlying source can depend on
the whole list. No price for conditioning on the entire seed enters.
-/
namespace Erdos1183.Near.Schedule.Machine
open Finset Law
open scoped Classical
noncomputable section

variable {ι α β γ τ Ξ Y : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype α]
  [∀ t h, Fintype (κ t h)] [DecidableEq γ]
  {M : Machine α τ κ U} {μ : Law (Store α κ U)} {g : Slot} {k : κ g.1 g.2}
  {π : α → β} {c : ℝ} {q : List τ → τ → Price} {h : List τ}
  {ν ρ : Law α} {P : List Slot}

def emptyBank (κ : ℕ → ℕ → Type*) [∀ t h, Fintype (κ t h)]
    (U : Finset Slot) (ν : Law α) : Law (Store α κ U) :=
  transport ν (fun a => (a,fun _ _ => false))

structure Exposure (M : Machine α τ κ U) (ν : Law α) (P : List Slot)
    (μ : Law (Store α κ U)) (g : Slot) (k : κ g.1 g.2) (c : ℝ)
    (q : List τ → τ → Price) (h : List τ)
    (β γ Ξ Y ι : Type*) [Fintype Ξ] [Fintype Y] [Fintype ι]
    [DecidableEq ι] [DecidableEq γ] where
  source : Source α Ξ Y ι
  obs : α → β
  keys : Keys β κ
  count : Slot → ℕ
  seen : ∀ a ∈ P, ∀ x, (keys (obs x) a).card ≤ count a
  charge : ℝ
  cheap : charge + (P.map (M.payment count)).sum ≤ c
  prior : Dominates ν source.law Set.univ obs (Real.exp charge)
  authenticate : Witness M μ (project obs keys P) g k q h source γ

theorem emptyBank.observed (b : Keys β κ)
    (hd : Dominates ν ρ Set.univ π c) :
    Dominates (emptyBank κ U ν) (M.independent ρ) Set.univ (project π b []) c := by
  intro f hr hn
  let F : α → ℝ := fun a => f (a,fun _ _ => false)
  have he : Sees π F := fun _ _ h => hr _ _ (project_empty h)
  have h := hd F he (fun _ => hn _)
  rw [cut_univ] at h
  rw [cut_univ,emptyBank,transport_E,independent,E_step]
  refine h.trans_eq ?_
  congr 1
  apply ρ.E_congr
  intro a
  rw [← (product M.rowLaw).E_const (F a)]
  apply (product M.rowLaw).E_congr
  intro x
  exact hr _ _ (project_empty rfl)

variable [Fintype τ]

theorem Exposure.upper
    (e : Exposure M ν P μ g k c q h β γ Ξ Y ι)
    (tr : M.Trace (emptyBank κ U ν) P μ)
    (hu : ∀ a ∈ P, ∑ z, M.fee a z ≤ 1/2) :
    μ.E (replicas (M.rate g).2 (fun j x => (M.test g j x).atKey k) h) ≤
      Real.exp c * ledger (listPrice q) h := by
  have hh := tr.upper (project_closure e.seen)
    (emptyBank.observed (M := M) e.keys e.prior) (Real.exp_pos _).le hu
  rw [M.reference_fixed _ tr.scheduled,mul_comm,← Real.exp_add] at hh
  exact e.authenticate.upper (hh.bound (Real.exp_le_exp.mpr e.cheap)) (Real.exp_pos _).le

end
end Erdos1183.Near.Schedule.Machine
