import Erdos1183.TerminalSetupBounds

/-! Each bin is either paid by its free-light term and the fixed
error, or by a positive-density angular occurrence. The normal
case covers incoming-target bins as well. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {σ : Scope} {R : Plan} {S D : Finset ℕ}
variable {v : RunRow} {E : Finset (Finset (α ⊕ β))} {W : Finset (Finset α)}
variable {a s u t P : ℕ} {J : Tree.Extension α} {T : Twin σ cw P}

def LocalBin (σ : Scope) (J : Tree.Extension α) (wt : α → ℕ) (cw : β → ℕ)
    (U : Angle.Frame ι M key) (a d k s c : ℕ) :=
  ∃ Y : Finset ℕ, c ≤ k*Y.card ∧ ∀ z ∈ Y, Visible σ J wt cw U a d s z

def TwinBin (σ : Scope) (J : Tree.Extension α) (wt : α → ℕ) (cw : β → ℕ)
    {P : ℕ} (T : Twin σ cw P) (U : Angle.Frame ι M key) (a d k s c : ℕ) :=
  ∃ i, Twin.Measured σ J wt cw T U a d s i k c

abbrev Prepared (R : Plan) (σ : Scope) (J : Tree.Extension α) (wt : α → ℕ) (cw : β → ℕ)
    (S : Finset ℕ) (E : Finset (Finset (α ⊕ β))) (D : Finset ℕ) (u t : ℕ) (v : RunRow) :=
  Setup R σ (combined wt cw) S E (largeBlock α β u t)
    (liftBlock (rim J u t) β) (liftBlock (light J u t) β) D v

theorem Setup.normal (h : Prepared R σ J wt cw S E D u t v)
    (hs : Band J wt σ.H σ.M s u t)
    (hb : Suitable σ wt β) (hg : R.Good σ U)
    (ht : R.Tests σ S key) (hi : R.Inputs σ (combined wt cw) S)
    (hw : ∀ I, IsIdeal I → a+weight (combined wt cw) I ∈ S) :
    E.card ≤ R.err + 3*R.base*weight wt (light J u t) ∨
      LocalBin σ J wt cw U a R.d (R.charge σ) s E.card := by
  have he := lift_weight wt cw (light J u t)
  rcases le_total (weight wt (light J u t)) σ.L with hn | hn
  · exact Or.inl ((h.small hg (he.le.trans hn)).trans (Nat.le_add_right _ _))
  have hn' := hn.trans he.ge
  by_cases hsep : Separated (inducedWeight (combined wt cw) (largeBlock α β u t))
      (stepSet D R.Q) (R.r v.gaps)
  · have hf := hg.fit _ h.main.2
    have hmax : ∀ e, stepSet D R.Q e → v.gaps*e ≤ σ.T := by
      intro e he'
      exact (Nat.mul_le_mul_right _ h.main.2.2).trans ((Nat.le_add_right _ _).trans
        (hg.allowed _ (h.allowed _ he')).2.2)
    obtain ⟨p⟩ := select hsep hf.majority (fun _ hh => hh.pos) h.cap hmax
    have hj := h.joint ht hn'
    rw [he] at hj
    have hl : ∀ e, stepSet D R.Q e → Legal (combined wt cw) σ.T σ.h σ.p e :=
      fun _ he => hg.legal hi (h.allowed _ he)
    have hh := p.choice hb hs hn (fun x => hi.pos (Sum.inl x)) hl h.cap hw
      hg.density.exception hj (h.budget hg) (hg.reach.trans (Nat.mul_le_mul_left _ hn))
      hf.union h.rank h.starts
    rcases hh with hh | ⟨Y,hY,hvis⟩
    · rw [← he] at hh
      exact Or.inl ((h.saved hg hn' hh).trans (Nat.le_add_right _ _))
    · rw [← he] at hY
      exact Or.inr ⟨Y,h.charge hn' hY,hvis⟩
  · left
    rw [← he]
    exact h.ordinary hg ht hi hn' hw hsep

theorem Setup.twins (h : Prepared R σ J wt cw S (withCarry W β) D u t v)
    (hs : Band J wt σ.H σ.M s u t)
    (hb : Suitable σ wt β) (hg : R.Good σ U)
    (ht : R.Tests σ S key) (hi : R.Inputs σ (combined wt cw) S)
    (hw : ∀ I, IsIdeal I → a+weight (combined wt cw) I ∈ S)
    (hp : P*2^(boundaryCost σ.g σ.p) ≤ 2^(boundaryCost σ.g R.p)) :
    (withCarry W β).card ≤ R.err + 3*R.base*weight wt (light J u t) ∨
      TwinBin σ J wt cw T U a R.d (R.charge σ) s (withCarry W β).card := by
  have he := lift_weight wt cw (light J u t)
  rcases le_total (weight wt (light J u t)) σ.L with hn | hn
  · exact Or.inl ((h.small hg (he.le.trans hn)).trans (Nat.le_add_right _ _))
  have hn' := hn.trans he.ge
  have hf := hg.fit _ h.main.2
  rcases T.common h.data h.boundary hp with hh | ⟨I,_,⟨V,hV,hp⟩,⟨W',hW,hq⟩⟩
  · left
    rw [withCarry_card]
    have hl := h.large hn'
    rw [he] at hl
    have hu := Nat.mul_le_mul_left 2 hl
    rw [Nat.mul_assoc 3]
    omega
  have hl : ∀ e, stepSet D R.Q e → Legal (combined wt cw) σ.T σ.h σ.p e :=
    fun _ he => hg.legal hi (h.allowed _ he)
  have hr : R.r v.gaps ≤ R.s v.gaps :=
    (Nat.le_add_right _ _).trans hf.tight
  obtain ⟨p⟩ := sided hp hl hr hV
  obtain ⟨q⟩ := sided hq hl hr hW
  have hj := h.joint ht hn'
  rw [he] at hj
  have hh := Twin.choice (T := T) p q hb hs hn (fun x => hi.pos (Sum.inl x))
    (fun _ he => he.pos) hl h.cap hw hg.density.exception hj (h.budget hg)
    (hg.reach.trans (Nat.mul_le_mul_left _ hn)) hf.union h.rank h.starts
  rcases hh with hh | ⟨i,⟨Y,hY,hvis⟩,⟨Z,hZ,hobs⟩⟩
  · rw [← he] at hh
    exact Or.inl ((h.saved hg hn' hh).trans (Nat.le_add_right _ _))
  rw [← he] at hY hZ
  exact Or.inr ⟨i,⟨Y,h.charge hn' hY,hvis⟩,Z,h.charge hn' hZ,hobs⟩

end
end Erdos1183.Terminal.Run
