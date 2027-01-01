import Erdos1183.CleanEpochRow

/-!
A complete finite epoch, from the admitted seed law and current-key
moment budgets to one common corrected law on all tables. The trace
allows further queries and additional epochs to use its output.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Plan (α τ : Type*) (κ : ℕ → ℕ → Type*) where
  start : ℕ
  count : ℕ
  R : ℕ → ℝ
  rows : τ → Row α κ
  cost : Slot → ℝ
  fee : ∀ g : Slot, κ g.1 g.2 → ℝ

namespace Plan

variable {α τ : Type*} {κ : ℕ → ℕ → Type*} (p : Plan α τ κ)

def slots := program p.start p.count

def table := p.slots.toFinset

abbrev Space := Store α κ p.table

def code := machine p.table p.start p.R p.rows p.cost p.fee

def Valid := ∀ j, (p.rows j).Valid p.start p.count p.R

variable [Fintype α] [Fintype τ] [∀ t h, Fintype (κ t h)]

def costs :=
  ∀ g ∈ p.slots,
    0 < p.cost g ∧ p.cost g ≤ 1/2 ∧
    (∀ j, p.cost g * (p.rows j).length ≤ 1/2) ∧ ∑ k, p.fee g k < 1

def initial (ν : Law α) : Law p.Space :=
  transport ν (fun x => (x,fun _ _ => false))

def entered (ν : Law α) :=
  ∀ x, 0 < ν.mass x → ∀ j, (p.rows j).entry p.start p.R x

def budgets (ν : Law α) :=
  ∀ P g S, p.slots = P ++ g::S →
    ∀ μ, p.code.Trace (p.initial ν) P μ → p.code.cap μ g

def corrected (ν : Law α) (μ : Law p.Space) :=
  p.code.Trace (p.initial ν) p.slots μ ∧
  ∀ x, 0 < μ.mass x → 0 < ν.mass x.1 ∧
    ∀ j, (p.rows j).margin p.start p.count p.R x

variable {p} {ν : Law α}

theorem prepare (hv : p.Valid) (hc : p.costs) (hb : p.budgets ν) :
    p.code.Ready (p.initial ν) p.slots := by
  intro P g S he
  have hg : g ∈ p.slots := by simp [he]
  obtain ⟨hd,hs,hl,hf⟩ := hc g hg
  refine ⟨List.mem_toFinset.mpr hg,⟨hd,hs,?_,hf⟩,hb P g S he⟩
  intro x j
  change 0 < ((p.rows j).task p.start p.R g x).length ∧
    p.cost g * ((p.rows j).task p.start p.R g x).length ≤ 1/2
  rw [Row.task_length]
  exact ⟨(hv j).length,hl j⟩

theorem execute (hv : p.Valid) (hc : p.costs) (hz : p.entered ν) (hb : p.budgets ν) :
    ∃ μ, p.corrected ν μ := by
  obtain ⟨μ,ht,hpass⟩ := (prepare hv hc hb).all_pass (program_order _ _)
  refine ⟨μ,ht,?_⟩
  intro x hx
  obtain ⟨⟨y,hy,he⟩,hs⟩ := hpass x hx
  have hp : 0 < ν.mass x.1 := by
    obtain ⟨a,ha,rfl⟩ := transport_preimage hy
    rw [← he]
    exact ha
  exact ⟨hp,fun j => (hv j).passed (hz x.1 hp j) (fun g hg => hs g hg j)⟩

theorem simultaneous (hv : p.Valid) (hc : p.costs) (hz : p.entered ν) (hb : p.budgets ν) :
    ∃ x : p.Space, 0 < ν.mass x.1 ∧
      ∀ j, (p.rows j).margin p.start p.count p.R x := by
  obtain ⟨μ,_,hs⟩ := execute hv hc hz hb
  obtain ⟨x,hx⟩ := supported μ
  exact ⟨x,hs x hx⟩

end Plan
end
end Erdos1183.Near.Schedule
