import Erdos1183.TreeVoteRegion

/-! Simultaneous terminal price for fixed histories, including
the realization-dependent addresses of the disjoint witnesses. -/

namespace Erdos1183.Tree.Compare.Clock.Labels
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Address
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {B H L N C i j m n τ : ℕ} {F : Profile B}
    {A : Setup F} {P : World} {S : Finset ℕ} {w : Ω → ℕ → Bool}
    {ω : Ω} {s : List Name} {f : Flavor} {b : Bool}

def Reports (P : World) (S : Finset ℕ) (C N L : ℕ) (μ : Law Ω) (w : Ω → ℕ → Bool) :=
  ∀ n ≥ L, n ≤ N+1 → ∀ b f i, ValidFlavor P C f i n →
    Paid μ Set.univ (fun ω => colour (w ω) b 0 (N+1)) P S i f

theorem terminal (hp : P.shift = 0) (hl : 2 ≤ L) (hS : range (N+(N+1)^4+1) ⊆ S)
    (hs : Reports P S C N L μ w) (hq : ∀ n ≥ L, n ≤ N+1 → UnitPrice A P S N C (rate F) n)
    (j₀ : Fin s.length) (hω : ω ∈ fail A P S C N L w s)
    (Z : Ω → Fin s.length → Address)
    (hz : ∀ a ∈ fail A P S C N L w s, Found A P S C N L w s a (m,i,some f,b) (Z a)) :
    μ.P (fail A P S C N L w s) ≤ Words.weight (price F) s := by
  let E := fail A P S C N L w s
  let r := Z ω
  let n := fun j => (r j).n
  let U := fun j => support F P S N C (r j).history
  let Y := fun j a => (Z a j).sites (w a) b
  have hr := hz _ hω
  have he (a) (ha : a ∈ E) (j) : (Z a j).history = (r j).history := agree (hz a ha) hr j
  have hn (a) (ha : a ∈ E) (j) : (Z a j).n = n j := congrArg History.n (he a ha j)
  have hv (j) : ValidFlavor P C f i (n j) := (hr.selected j).2.2.1.2
  have hLegal (j) : Legal F N L (r j) := (hr.selected j).1
  have hpaid := hs _ (hLegal j₀).enough (hLegal j₀).size b f i (hv j₀)
  have hcost : Words.weight (price F) s = ∏ j, 1/((n j:ℕ):ℝ)^rate F := by
    rw [Words.weight,← Fin.prod_univ_fun_getElem]
    refine prod_congr rfl ?_
    intro j _
    change price F (s.get j) = _
    rw [← hr.named j]
    rfl
  rw [hcost]

  refine hpaid.joint (n := n) (Y := Y) (U := U) (b := b)
    (fun j => hq _ (hLegal j).enough (hLegal j).size) hv
    (fun j => envelope (hLegal j) hl) (Set.subset_univ E) ?_ ?_ ?_ ?_ ?_
  · intro a ha j
    have h := (hz _ ha).selected j
    unfold U
    rw [← he a ha j]
    exact (filter_subset ..).trans (inside h.1 h.2.1 hl hp hS h.2.2.2.1)
  · intro a ha j
    exact shaded ((hz _ ha).selected j).1 _ _
  · intro a ha j
    rw [← hn a ha j]
    exact restricted ((hz _ ha).selected j).2.2.2.2.1 _ _
  · intro a ha j
    rw [← hn a ha j]
    exact ((hz _ ha).selected j).2.2.2.2.2
  intro a ha j k hjk x hx y hy
  exact (hz a ha).distinct j k hjk _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1

end
end Erdos1183.Tree.Compare.Clock.Labels
