import Erdos1183.TerminalRecipeBill
import Erdos1183.TerminalRunIncoming

/-! The remaining one-band work is expressed directly on the word
and the ambient poset. The denominator parameters, costs, and
thresholds can be used once for the whole node. -/

namespace Erdos1183.Terminal.Run.Recipe
open Finset Giant
open scoped Classical
noncomputable section

variable {P : Recipe} {i : ℕ}
variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {a A : ℕ} {S : Finset ℕ}

def allowance (P : Recipe) := 2*(3*P.base)
def coefficient (P : Recipe) := (P.gap+1)*P.allowance+1

namespace Valid
variable (H : P.Valid)
include H

theorem positive : 0 < P.b := by
  have := H.small
  have h := (Nat.mul_pos H.pos H.pos).trans_le H.height
  omega

theorem inputs (G : P.Geometry U) (hi : i ∈ P.bands)
    (hc : Tree.Cap α A) (hq : 2*A+1+Fintype.card β ≤ P.q)
    (hn : weight wt univ ≤ P.N)
    (hs : ∀ I, IsIdeal I → a+weight (combined wt cw) I ∈ S)
    (ht : (P.plan i).Tests (H.scope hi) S key)
    (hd : (P.plan i).Inputs (H.scope hi) (combined wt cw) S) :
    BandInputs (P.plan i) (H.scope hi) H.cuts i (2*P.b) wt cw U S a A :=
  ⟨H.link hi,H.good G hi,(H.suitable hi hc hq hn).1,ht,hd,hs,hc,(H.suitable hi hc hq hn).2⟩

theorem source (G : P.Geometry U) (hi : i ∈ P.bands)
    (D : BandInputs (P.plan i) (H.scope hi) H.cuts i (2*P.b) wt cw U S a A)
    (hr : weight cw univ ≤ P.F^6*P.N) (J : Tree.Extension α) (W : Finset (Finset β)) :
    H.cuts.incomingBill J wt (sourceBands W cw (2*P.b)) P.allowance (P.loss i) i ≤
      2*(P.N/P.F^6) := by
  have hk : 3*(P.plan i).base ≤ P.allowance :=
    Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  have hl : (P.plan i).err ≤ P.loss i := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  exact (D.source_bill hk hl (H.size_bound G hr) J (Nat.mul_pos (by decide) H.positive)
    hi W).trans ((H.bill hi G.slots).trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem include_band {d : ℕ} (hd : 2^P.lower ≤ d) (hu : d ≤ P.Q*P.N) :
    Nat.log 2 d ∈ H.cuts.bands := by
  have hp : 0 < d := (Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le hd
  exact H.mem_bands.mpr
    ⟨Nat.le_log_of_pow_le (by decide) hd,(Nat.pow_log_le_self 2 hp.ne').trans hu⟩

theorem incoming (J : Tree.Extension α) (wt : α → ℕ) (W : Finset (Finset β))
    (hn : weight wt univ ≤ P.N)
    (hc : ∀ I ∈ W, ∃ d, 2^P.lower ≤ d ∧ d ≤ P.Q*P.N ∧ Rich cw d (2*P.b) I)
    (hp : ∀ i ∈ P.bands, H.cuts.incomingBill J wt (sourceBands W cw (2*P.b))
      P.allowance (P.loss i) i ≤ 2*(P.N/P.F^6)) :
    W.card*(ideals α).card ≤ P.coefficient*P.N := by
  have hc' : ∀ I ∈ W, ∃ d, 0 < d ∧ Rich cw d (2*P.b) I ∧ Nat.log 2 d ∈ H.cuts.bands := by
    intro I hI
    obtain ⟨d,hl,hu,hr⟩ := hc _ hI
    exact ⟨d,(Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le hl,hr,H.include_band hl hu⟩
  have he := incoming_of_bands J wt P.loss (fun _ => 2*(P.N/P.F^6)) hc' hp
  have h₁ := (H.all hn).trans (Nat.div_le_self _ _)
  refine he.trans ((Nat.add_le_add h₁ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn))).trans ?_)
  change P.N + (P.gap+1)*(P.allowance*P.N) ≤ _
  unfold coefficient
  exact le_of_eq (by ring)

end Valid
end
end Erdos1183.Terminal.Run.Recipe
