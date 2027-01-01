import Erdos1183.TerminalGiantTicket

/-! Convert overlap into a payment for measured event sizes.
The projection error is explicit. No support signs enter this
calculation. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical

theorem multiple_sum {δ γ : Type*} [DecidableEq γ]
    (S : Finset δ) (Y : δ → Finset γ) {B : ℕ}
    (hb : ∀ z ∈ S.biUnion Y, (S.filter fun s => z ∈ Y s).card ≤ B) :
    ∑ s ∈ S, (Y s).card ≤ (S.biUnion Y).card*B := by
  let R := S.biUnion Y
  have he (s) (hs : s ∈ S) : (Y s).card = ∑ z ∈ R, if z ∈ Y s then 1 else (0:ℕ) := by
    rw [← sum_filter]
    have hh : R.filter (· ∈ Y s) = Y s := Subset.antisymm
      (fun _ h => (mem_filter.mp h).2) (fun _ h => mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨s,hs,h⟩,h⟩)
    simp [hh]
  rw [sum_congr rfl he,sum_comm,show (S.biUnion Y).card*B = ∑ _z ∈ R, B by simp [R]]
  refine sum_le_sum ?_
  intro z hz
  rw [← sum_filter]
  simpa using hb z hz

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {J : Tree.Extension α} {wt : α → ℕ} {cw : β → ℕ} {σ : Scope}
variable {a z s ε b k : ℕ} {S : Finset ℕ} {Y : ℕ → Finset ℕ} {fee : ℕ → ℕ}

def Lit (σ : Scope) (J : Tree.Extension α) (wt : α → ℕ) (cw : β → ℕ)
    (a ε s z : ℕ) :=
  ∃ u v, Band J wt σ.H σ.M s u v ∧ σ.L ≤ weight wt (light J u v) ∧
    ObservedAt (clock α β) (combined wt cw) σ.T σ.h σ.p u v a z ε

omit [DecidableEq β] in
theorem Lit.shift (h : Lit σ J wt cw a ε s z) (hz : z ≤ b+k) (hb : b ≤ z+k) :
    Lit σ J wt cw a (ε+k) s b := by
  obtain ⟨u,v,hh,hl,I,hi,h₁,h₂⟩ := h
  exact ⟨u,v,hh,hl,I,hi,by omega,by omega⟩

theorem lit_total (hb : Suitable σ wt β)
    (hs : ∀ s ∈ S, ∀ z ∈ Y s, Lit σ J wt cw a ε s z)
    (hc : ∀ s ∈ S, fee s ≤ k*(Y s).card) :
    ∑ s ∈ S, fee s ≤ (k*σ.spread ε) * (S.biUnion Y).card := by
  have hh : ∀ z ∈ S.biUnion Y, (S.filter fun s => z ∈ Y s).card ≤ σ.spread ε :=
    fun z _ => overlap_at (J := J) (wt := wt) (cw := cw) (a := a) (z := z) (h := σ.h)
      hb.clock σ.scale σ.light σ.width σ.little
      (fun s h => hs s (mem_filter.mp h).1 z (mem_filter.mp h).2)
  have h1 := sum_le_sum hc
  rw [← mul_sum] at h1
  exact h1.trans ((Nat.mul_le_mul_left k (multiple_sum S Y hh)).trans (le_of_eq (by ring)))

end Erdos1183.Terminal.Giant
