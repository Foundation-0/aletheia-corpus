import Erdos1183.CleanZBook
import Erdos1183.CleanZBox

/-!
The complete finite opening pass. The output law has both the
shortage property for every new row and the simultaneous witness
bounds. Its support stays inside all first-conditioned remote laws.
-/
namespace Erdos1183.Near.Opening
open Finset Law Schedule Schedule.Levy Remote Erdos1183.Growth.Time
open scoped Classical
noncomputable section

variable {Ω W M ι τ δ B β Ξ Y A σ K : Type*} {κ : ι → Type*} {J n : ℕ}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [Fintype Ω]
    [Fintype W] [DecidableEq W] [DecidableEq M]
    {v : Grid Ω τ W M ι κ J} {μ : Law Ω}
    {r : σ → Restriction K} [DecidableEq K]
    {q : ∀ x, Pins (v.stage x).law (witnessRate J) K} {ρ : Law (Ω × (∀ i, κ i))}

def Gate.scope (a : Gate Ω W M ι κ J) := univ.biUnion a.q

namespace Grid

structure Links (v : Grid Ω τ W M ι κ J) where
  block : ι → Finset W
  short : ∀ j, (v.gate j).height ≤ 2*J
  pos : ∀ j, (v.gate j).scope.Nonempty
  size : ∀ j, (v.gate j).scope.card ≤ (J+1)*(v.gate j).size
  inc : ∀ j, ∀ i ∈ (v.gate j).scope, ∃ w, v.active w j ∧ w ∈ block i
  width : ∀ i, (block i).card ≤ 2^(2^(J/16)+1)

variable [Fintype τ]

def Result (v : Grid Ω τ W M ι κ J) (μ : Law Ω)
    (q : ∀ x, Pins (v.stage x).law (witnessRate J) K)
    (r : σ → Restriction K) (ρ : Law (Ω × (∀ i, κ i))) :=
  Stage.Result μ (fun x => (v.stage x).blend ((q x).stage r))
    (Stage.survived μ v.stage v.hits (threshold J)) (charge J) (1-charge J) ρ

omit [DecidableEq M] in
theorem Result.support (h : v.Result μ q r ρ) {x : Ω} {y : ∀ i, κ i}
    (hx : 0 < ρ.mass (x,y)) :
    0 < μ.mass x ∧ 0 < (product (v.law x)).mass y ∧
      (∀ j, (v.gate j).bound ≤ ((v.gate j).mask y).card ∨
        (v.gate j).loss < (errors ((v.gate j).word x) ((v.gate j).target x) \
          (v.gate j).mask y).card) ∧
      (∀ j, (r j).keeps ((q x).bit y)) := by
  obtain ⟨hu,_,hv,hs⟩ := h.1 _ _ hx
  exact ⟨hu,hv,fun j => ((v.gate j).row x).passes trivial (hs (.inl j)),
    fun j => not_not.mp (hs (.inr j))⟩

variable [Fintype Ξ] [Fintype Y] [Fintype A] [DecidableEq A]
    [DecidableEq τ] [Fintype σ] [DecidableEq σ]

theorem execute (a : Ready J) (l : v.Links) (hm : v.marginals μ)
    (book : ∀ w, v.Book w δ B)
    (report : ∀ w, ∀ h : List τ, h.length = moment J → v.present w h →
      Nonempty (v.Report μ h (seed J) β Ξ Y A))
    (q : ∀ x, Pins (v.stage x).law (witnessRate J) K)
    (w : Witnesses r J n) (total : ∑ _ : W, prune J ≤ charge J) :
    ∃ ρ, v.Result μ q r ρ := by
  have hs := a.ordinary.tiny
  have sz (j : τ) : charge J*((v.gate j).scope.card:ℝ) ≤ 1/2 := by
    have hv : (v.gate j).size ≤ 4*2^(v.gate j).height := by
      exact_mod_cast (v.gate j).scale.length_hi
    exact a.brief (l.short j) ((l.size j).trans (Nat.mul_le_mul_left _ hv))
  obtain ⟨ρ,hr⟩ := solve (block := fun _ => l.block) hm
    (fun k => (book k).check a (report k)) q w hs
    (fun _ _ j => ⟨l.pos j,sz j⟩) (fun _ _ => l.inc)
    (fun _ _ i => a.narrow (l.width i)) (total.trans_lt (by linarith only [hs]))
  refine ⟨ρ,hr.1,?_⟩
  intro n f hf hl
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left total _) (ρ.E_nn hf)).trans
    (hr.2 _ _ hf hl)

end Grid
end
end Erdos1183.Near.Opening
