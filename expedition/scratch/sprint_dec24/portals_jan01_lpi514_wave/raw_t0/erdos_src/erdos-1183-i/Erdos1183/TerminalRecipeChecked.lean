import Erdos1183.TerminalRecipeSource
import Erdos1183.TerminalBandRestrict
import Erdos1183.TreeReverse

/-! All incoming blocks use the same tests. The full weight of the
incoming poset need not fit the concentration radius. That bound
is used only after restricting to an approved interval. -/

namespace Erdos1183.Terminal.Run.Recipe.Valid
open Finset Giant Tree.Incoming
open scoped Classical
noncomputable section

variable {P : Recipe} {i : ℕ}
variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {a A d r : ℕ} {S : Finset ℕ}
variable (H : P.Valid)
include H

theorem permitted (G : P.Geometry U) (hi : i ∈ P.bands)
    (D : BandInputs (P.plan i) (H.scope hi) H.cuts i (2*P.b) wt cw U S a A)
    {W : Finset (Finset β)} {ok : ℕ → Prop} (Z : Block cw W ok (2*P.b))
    (hr : weight Z.incoming univ ≤ P.F^6*P.N) :
    Permitted H.cuts wt Z.incoming (2*P.b) P.allowance i (P.loss i) (2*(P.N/P.F^6)) :=
  fun J V => H.source G hi (D.restrict Z.valid) hr J V

theorem checked (hn : P.N = weight wt univ+1) (hd : d ≤ P.Q*P.N)
    (hr : r ≤ P.F^6*P.N)
    (hs : ∀ e, 0 < e → e ≤ d → ∀ b, row b e (2*P.b) ⊆ S → 2^P.lower ≤ e)
    (hp : ∀ i ∈ P.bands, ∀ (W : Finset (Finset β)) (ok : ℕ → Prop)
      (Z : Block cw W ok (2*P.b)), weight Z.incoming univ ≤ P.F^6*P.N →
      Permitted H.cuts wt Z.incoming (2*P.b) P.allowance i (P.loss i) (2*(P.N/P.F^6))) :
    Checked wt cw a (2*P.b) d r P.coefficient S := by
  intro W ok Z _ hz _
  refine ⟨H.cuts,P.loss,fun _ => 2*(P.N/P.F^6),P.allowance,?_,?_,?_⟩
  · exact fun e he hu b hb => H.include_band (hs e he hu b hb) (hu.trans hd)
  · exact fun i hi => hp i hi W ok Z (hz.trans hr)
  · have hl : weight wt univ ≤ P.N := hn.symm ▸ Nat.le_succ _
    have h₁ := (H.all hl).trans (Nat.div_le_self _ _)
    refine (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl))).trans ?_
    rw [← hn]
    change P.N + (P.gap+1)*(P.allowance*P.N) ≤ _
    unfold coefficient
    exact le_of_eq (by ring)

end
end Erdos1183.Terminal.Run.Recipe.Valid
