import Erdos1183.CleanPosterior
import Erdos1183.CleanFunding

/-!
The simultaneous schedule runs whenever every key has a finite
cover by paid subclasses and every full comparison list has a
posterior reading and authenticated witnesses. This criterion
contains no moment inequality on a reached history.
-/
namespace Erdos1183.Near.Schedule.Machine
open Finset Law
open scoped Classical
noncomputable section

variable {ι α β γ τ Ξ Y δ : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι] [Fintype α]
  [∀ t h, Fintype (κ t h)] [DecidableEq γ]
  {M : Machine α τ κ U} {μ : Law (Store α κ U)} {g : Slot} {k : κ g.1 g.2}
  {ν : Law α} {P L : List Slot}

structure Grant (M : Machine α τ κ U) (ν : Law α) (P : List Slot)
    (μ : Law (Store α κ U)) (g : Slot) (k : κ g.1 g.2)
    (β γ Ξ Y ι δ : Type*) [Fintype Ξ] [Fintype Y] [Fintype ι]
    [DecidableEq ι] [DecidableEq γ] where
  q : List τ → τ → Price
  order : ℕ
  net : ℝ
  cost : ℝ
  funded : Funding order net cost (M.cost g/4) (M.fee g k)
  extensions : ∀ l : List τ, l.length < order →
    ∃ (A : Finset δ) (T : δ → Finset τ) (f : δ → ℝ),
      (∀ j, q l j = .zero ∨ ∃ a ∈ A, j ∈ T a) ∧
      (∀ a ∈ A, Paid (q l) (T a) (f a)) ∧ ∑ a ∈ A, Real.exp (-(f a)) ≤ Real.exp (-net)
  full : ∀ h : List τ, h.length = order →
    Nonempty (Exposure M ν P μ g k cost q h β γ Ξ Y ι)

variable [Fintype τ]

theorem Grant.budget (d : Grant M ν P μ g k β γ Ξ Y ι δ)
    (tr : M.Trace (emptyBank κ U ν) P μ)
    (hu : ∀ a ∈ P, ∑ z, M.fee a z ≤ 1/2) :
    Budget μ (M.rate g).2 (fun j x => (M.test g j x).atKey k)
      (M.cost g/4) (M.fee g k) := by
  refine ⟨d.order,Real.exp d.cost,Real.exp (-d.net),listPrice d.q,
    (Real.exp_pos _).le,(Real.exp_pos _).le,d.funded.paid,
    fun l j => (d.q l j).upper_nn,?_,?_⟩
  · intro l hl
    obtain ⟨A,T,f,hc,hp,ha⟩ := d.extensions l hl
    exact (Paid.cover hc hp).trans ha
  · intro h hh
    obtain ⟨e⟩ := d.full h hh
    exact e.upper tr hu

def funded (M : Machine α τ κ U) (ν : Law α) (L : List Slot)
    (β γ Ξ Y ι δ : Type*) [Fintype Ξ] [Fintype Y] [Fintype ι]
    [DecidableEq ι] [DecidableEq γ] :=
  ∀ P g S, L = P ++ g::S →
    ∀ μ, M.Trace (emptyBank κ U ν) P μ →
      ∀ k, Nonempty (Grant M ν P μ g k β γ Ξ Y ι δ)

theorem funded.caps (h : M.funded ν L β γ Ξ Y ι δ)
    (hu : ∀ g ∈ L, ∑ z, M.fee g z ≤ 1/2)
    {S : List Slot} (he : L = P ++ g::S)
    (tr : M.Trace (emptyBank κ U ν) P μ) : M.cap μ g := by
  intro k
  obtain ⟨d⟩ := h P g S he μ tr k
  exact d.budget tr (fun a ha => hu a (he ▸ List.mem_append_left _ ha))

theorem funded.ready (h : M.funded ν L β γ Ξ Y ι δ)
    (hu : ∀ g ∈ L, ∑ z, M.fee g z ≤ 1/2)
    (hr : ∀ g ∈ L, g ∈ U ∧ M.ok g) : M.Ready (emptyBank κ U ν) L := by
  intro P g S he
  have hg := hr g (by simp [he])
  exact ⟨hg.1,hg.2,fun _ tr => h.caps hu he tr⟩

end
end Erdos1183.Near.Schedule.Machine
