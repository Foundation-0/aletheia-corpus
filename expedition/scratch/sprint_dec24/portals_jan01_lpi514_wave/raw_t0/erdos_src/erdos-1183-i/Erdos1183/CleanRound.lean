import Erdos1183.CleanProgress
import Erdos1183.CleanTrim

/-!
A complete scheduled round of the near construction. The candidate
rows can have different original epochs, activation heights, and
lengths. Each gate charges just one representative of identical
tests. The resulting law supports the next round and future queries.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Round (α τ : Type*) (κ : ℕ → ℕ → Type*) where
  start : ℕ
  count : ℕ
  rates : ℕ → ℝ
  row : τ → Track α κ
  cost : Slot → ℝ
  fee : ∀ g : Slot, κ g.1 g.2 → ℝ

namespace Round

variable {α τ : Type*} {κ : ℕ → ℕ → Type*} (r : Round α τ κ)

def slots := program r.start r.count
def table := r.slots.toFinset
abbrev Space := Store α κ r.table

def raw : Machine α τ κ r.table where
  test g j := (r.row j).trial r.start r.rates g
  rate := drawRate r.start r.rates
  cost := r.cost
  fee := r.fee
  stable _ _ h j := (r.row j).stable h

def fit := ∀ j, (r.row j).Fit r.start r.count r.rates

variable [Fintype α] [Fintype τ] [∀ t h, Fintype (κ t h)]

def limits := ∀ g ∈ r.slots,
  0 < r.cost g ∧ r.cost g ≤ 1/2 ∧
  (∀ j, r.cost g * (r.row j).length ≤ 1/2) ∧ ∑ k, r.fee g k ≤ 1/2

def code (ν : Law α) := r.raw.trim {a | 0 < ν.mass a}

def initial (ν : Law α) := Machine.emptyBank κ r.table ν

def admitted (ν : Law α) :=
  ∀ a, 0 < ν.mass a → ∀ j, (r.row j).carried r.start r.rates a

def reached (ν : Law α) (P : List Slot) (μ : Law r.Space) :=
  (r.code ν).Trace (r.initial ν) P μ

def done (ν : Law α) (μ : Law r.Space) :=
  r.reached ν r.slots μ ∧
  ∀ x, 0 < μ.mass x → 0 < ν.mass x.1 ∧ ∀ j,
    (r.row j).held r.start r.rates (r.start+r.count) x ∧
    (r.row j).marginAt r.start r.rates (r.start+r.count) x

variable {r} {ν : Law α} {μ : Law r.Space} {g : Slot} {P : List Slot} {x : r.Space}

omit [Fintype α] [Fintype τ] in
theorem limits.valid (h : r.limits) (hf : r.fit) (hg : g ∈ r.slots) : r.raw.ok g := by
  obtain ⟨hp,hu,hb,hc⟩ := h g hg
  refine ⟨hp,hu,?_,hc.trans_lt (by norm_num)⟩
  intro x j
  change 0 < ((r.row j).trial r.start r.rates g x).length ∧
    r.cost g * ((r.row j).trial r.start r.rates g x).length ≤ 1/2
  rw [Track.length_eq]
  exact ⟨(hf j).length,hb j⟩

theorem reached.tests (hr : r.reached ν P μ) (ho : P.Pairwise Before) (hx : 0 < μ.mass x) :
    0 < ν.mass x.1 ∧ ∀ g ∈ P, r.raw.safe g x := by
  obtain ⟨⟨y,hy,he⟩,hs⟩ := Machine.Trace.passed hr ho hx
  have hm : 0 < ν.mass x.1 := by
    obtain ⟨a,ha,rfl⟩ := transport_preimage hy
    rw [← he]
    exact ha
  exact ⟨hm,fun g hg => Machine.trim_safe hm (hs _ hg)⟩

theorem reached.finish (hr : r.reached ν r.slots μ)
    (hf : r.fit) (ha : r.admitted ν) : r.done ν μ := by
  refine ⟨hr,?_⟩
  intro x hx
  obtain ⟨hm,hs⟩ := hr.tests (program_order _ _) hx
  refine ⟨hm,?_⟩
  intro j
  have hh := (hf j).progress (x := x) rfl (Nat.le_add_right _ _) le_rfl
    (hf j).reaches (ha _ hm j) (fun g hg _ => hs _ hg j)
  exact ⟨hh,(hf j).margin hh⟩

variable {M F γ β Ξ Y ι δ B : Type*} [DecidableEq M] [DecidableEq F] [DecidableEq γ]
  [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]

theorem execute (hf : r.fit) (hl : r.limits) (ha : r.admitted ν)
    (hc : (r.code ν).checked ν r.slots M F γ β Ξ Y ι δ B) :
    ∃ μ, r.done ν μ := by
  have he := hc.funded.ready (fun g hg => (hl g hg).2.2.2)
    (fun g hg => ⟨List.mem_toFinset.mpr hg,Machine.trim_ok (hl.valid hf hg) _⟩)
  obtain ⟨μ,ht⟩ := he.execute
  exact ⟨μ,reached.finish ht hf ha⟩

theorem done.upper {P : α → β} {w : Keys β κ} {ρ : Law α} {c : ℝ} {v : Slot → ℕ}
    (h : r.done ν μ) (hl : r.limits)
    (hd : Dominates ν ρ Set.univ P c) (hc : 0 ≤ c)
    (hv : ∀ g ∈ r.slots, ∀ a, (w (P a) g).card ≤ v g) :
    Dominates μ ((r.code ν).independent ρ) Set.univ (project P w r.slots)
      (Real.exp (r.slots.map ((r.code ν).payment v)).sum * c) := by
  have ht := Machine.Trace.upper h.1 (project_closure hv)
    (Machine.emptyBank.observed (M := r.code ν) w hd) hc
    (fun g hg => (hl g hg).2.2.2)
  rwa [(r.code ν).reference_fixed ρ (Machine.Trace.scheduled h.1)] at ht

end Round
end
end Erdos1183.Near.Schedule
