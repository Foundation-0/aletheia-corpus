import Erdos1183.TerminalTwinChoice

/-! Summation for one projected sum pair. The local estimate
counts the true first sites. The crossing estimate counts positions
in the active interval before the incoming weight is added. -/

namespace Erdos1183.Terminal.Giant.Twin
open Finset Run
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {i : ι}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ}
variable {J : Tree.Extension α} {σ : Scope}
variable {s P a d k Z x z w : ℕ} {S : Finset ℕ} {fee : ℕ → ℕ} {T : Twin σ cw P}

theorem area (hb : Suitable σ wt β) (hq : 0 < σ.q)
    (hl : Local U d σ.q σ.E σ.N Z i)
    (hs : ∀ s ∈ S, Measured σ J wt cw T U a d s i k (fee s)) :
    (∑ s ∈ S, fee s) * Z ≤ (k*σ.spread σ.H)*(σ.N+σ.E+1) := by
  choose! Y hcost hh using fun s h => (hs s h).1
  have htotal := lit_total hb
    (fun s h z hz => ((hh s h z hz).choose_spec.choose_spec).lit) hcost
  have hsum : ∀ z ∈ S.biUnion Y, ∃ s x w, Shared σ J wt cw T U a d s i x z w := by
    intro z hz
    obtain ⟨s,h,hz⟩ := mem_biUnion.mp hz
    exact ⟨s,hh s h z hz⟩
  have hd : 0 < T.delta := by unfold delta; have := T.apart; omega
  refine (Nat.mul_le_mul_right Z htotal).trans ?_
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  refine hl T.delta T.delta _ hd le_rfl (Nat.le_mul_of_pos_left _ hq)
    ((min_le_right _ _).trans (by omega)) _ ?_ ?_
  · intro x hx y hy
    obtain ⟨_,_,_,hx⟩ := hsum x hx
    obtain ⟨_,_,_,hy⟩ := hsum y hy
    have h₁ := hx.near₁.2
    have h₂ := hy.near₁.1
    have h₃ := hx.inside.2
    have h₄ := hy.inside.1
    have := hb.len
    omega
  · intro x hx
    obtain ⟨_,_,_,h⟩ := hsum x hx
    exact ⟨_,h.signal,close h.near₁ h.near₂⟩

def Hit (σ : Scope) (wt : α → ℕ) (cw : β → ℕ)
    {P : ℕ} (T : Twin σ cw P) (U : Angle.Frame ι M key)
    (a d : ℕ) (i : ι) (x : ℕ) :=
  (a ≤ x ∧ x ≤ a+weight wt univ) ∧ ∃ z w, Signal U d i z w ∧
    (x+T.lo ≤ z ∧ z ≤ x+T.lo+σ.E) ∧ (x+T.hi ≤ w ∧ w ≤ x+T.hi+σ.E)

theorem transfer (hb : Suitable σ wt β)
    (hs : ∀ s ∈ S, Measured σ J wt cw T U a d s i k (fee s)) :
    ∃ Y : Finset ℕ, ∑ s ∈ S, fee s ≤ k*σ.spread (σ.H+σ.E)*Y.card ∧
      ∀ x ∈ Y, Hit σ wt cw T U a d i x := by
  choose! Y hcost hh using fun s h => (hs s h).2
  let f := fun x : ℕ => x+T.lo
  have hi : Function.Injective f := fun _ _ h => Nat.add_right_cancel h
  let V := fun s => (Y s).image f
  have hv : ∀ s ∈ S, ∀ z ∈ V s, Lit σ J wt cw a (σ.H+σ.E) s z := by
    intro s h z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨z,w,h⟩ := hh s h x hx
    exact h.lit.shift h.near₁.2 (h.near₁.1.trans (Nat.le_add_right _ _))
  have hc : ∀ s ∈ S, fee s ≤ k*(V s).card := by
    intro s h
    unfold V
    rw [card_image_of_injective _ hi]
    exact hcost _ h
  refine ⟨S.biUnion Y,?_,?_⟩
  · apply (lit_total hb hv hc).trans
    have hsub : S.biUnion V ⊆ (S.biUnion Y).image f := by
      intro x hx
      obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (mem_biUnion.mpr ⟨s,hs,hz⟩)
    exact Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_image_le)
  · intro x hx
    obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
    obtain ⟨z,w,h⟩ := hh s hs x hx
    exact ⟨h.inside,z,w,h.signal,h.near₁,h.near₂⟩

end
end Erdos1183.Terminal.Giant.Twin
