import Erdos1183.TerminalRecipeSource

/-! The explicit measured crossing and the active site inequality. -/

namespace Erdos1183.Terminal.Run.Recipe
open Finset Giant
open scoped Classical
noncomputable section

variable {P : Recipe} {i A n : ℕ}
variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {tax : ι → ℝ}
variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {S : Finset ℕ} {Q : Tree.Node α}

def Crossing (P : Recipe) (Q : Tree.Node α) (wt : α → ℕ)
    (U : Angle.Frame ι M key) (tax : ι → ℝ) : Prop :=
  ∀ l c, Q.length wt < Threshold.cutoff (U.data l) →
    Q.Measured wt (c:ℕ) ((P.F^50:ℕ):ℝ)
        (Echo Q wt (Tree.Sweep.Match (U.data l) (P.F^3) (Threshold.cutoff (U.data l)))) →
    (c:ℝ) ≤ tax l

namespace Valid
variable (H : P.Valid)
include H

theorem active_cost (G : P.Geometry U) (hi : i ∈ P.bands)
    (D : BandInputs (P.plan i) (H.scope hi) H.cuts i (2*P.b)
      (Q.subwt wt) (Q.carrywt wt) U S Q.base A)
    (hn : P.N = Q.length wt) (ht : ∀ l, 0 ≤ tax l)
    (hc : P.Crossing Q wt U tax) (J : Tree.Extension ↥Q.active) (L : Finset Tree.Tile) :
    (H.cuts.activeBill J (Q.subwt wt) L (2*P.b) Q.copies P.allowance (P.loss i) i : ℝ) ≤
      ((2*(P.N/P.F^6):ℕ):ℝ) + ∑ l, tax l := by
  have hpay : Crosses Q wt U P.mass
      ((P.plan i).charge (H.scope hi) * (H.scope hi).spread (P.heavy i+(H.scope hi).E))
      (P.F^3) tax := by
    intro l c h hn
    exact hc l c h (hn.mono (by exact_mod_cast H.relay hi))
  refine (D.active_real hn le_rfl le_rfl (H.span G hi) H.mass_lower H.mass_pay
    (H.potential hi) ht hpay J L).trans ?_
  exact add_le_add (by exact_mod_cast Nat.mul_le_mul_left 2 (H.bill hi G.slots)) le_rfl

theorem node_rate : ((P.N/P.F^2:ℕ):ℝ) ≤ Tree.Rate.error P.N * P.N := by
  have hs : Tree.Rate.scale P.N ≤ P.F^2 := by
    apply le_trans _ (Nat.le_self_pow (by decide) P.F)
    have hl : Nat.log 2 P.N+1 ≤ P.F :=
      (Nat.succ_le_succ (Nat.log_mono_right (Nat.le_mul_of_pos_left _ H.pos))).trans H.log
    exact max_le H.twice ((Nat.sqrt_le_self _).trans ((Nat.le_succ _).trans hl))
  rw [Tree.Rate.error,div_mul_eq_mul_div,one_mul,le_div_iff₀ (Tree.Rate.scale_pos _)]
  exact_mod_cast (Nat.mul_le_mul_left _ hs).trans (Nat.div_mul_le_self P.N (P.F^2))

theorem real_budget {B cross : ℝ} {x : ℕ → ℝ} (hn : n ≤ P.N)
    (hb : 1 ≤ B) (hx : (∑ i ∈ H.cuts.bands, x i) ≤ cross) :
    (∑ i ∈ H.cuts.bands, (((2*(P.N/P.F^6):ℕ):ℝ) + x i)) + H.cuts.errors n P.loss ≤
      cross + B * (Tree.Rate.error P.N * P.N) := by
  have h₁ : ((∑ _ ∈ H.cuts.bands, 2*(P.N/P.F^6):ℕ):ℝ) +
      H.cuts.errors n P.loss ≤ Tree.Rate.error P.N * P.N :=
    le_trans (by exact_mod_cast H.all hn) H.node_rate
  rw [Nat.cast_sum] at h₁
  rw [sum_add_distrib,add_comm _ (∑ i ∈ _, x i),add_assoc]
  exact add_le_add hx (h₁.trans (le_mul_of_one_le_left
    (mul_nonneg (Tree.Rate.low _) (Nat.cast_nonneg _)) hb))


theorem at_site (s : Tree.Dyadic.Site Q wt)
    (fail : ℕ → Tree.Tile → Prop) (cover : ℕ → ℕ → Tree.Tile → Prop)
    (x : ℕ → ℝ) {cross : ℝ}
    (hn : P.N = Q.length wt) (hc : 2*P.b = s.win.hcut)
    (hs : ∀ d, 0 < d → 2*P.b*d ≤ weight (Q.subwt wt) univ →
      ∀ a, row a d (2*P.b) ⊆ s.sites → 2^P.lower ≤ d)
    (hb : ∀ o ∈ s.proposed.origins, ∀ l < s.q.a/4,
      Blocked ↥Q.active ((s.step fail cover).covered o l) s.win.hcut)
    (hp : ∀ i ∈ P.bands, ∀ L,
      (H.cuts.activeBill s.J (Q.subwt wt) L (2*P.b) Q.copies P.allowance (P.loss i) i : ℝ) ≤
        ((2*(P.N/P.F^6):ℕ):ℝ)+x i)
    (hx : (∑ i ∈ P.bands, x i) ≤ cross) :
    s.High fail cover P.coefficient cross := by
  have hlen : weight (Q.subwt wt) univ ≤ P.N := by rw [hn,Q.subwt_full,Tree.Node.length]; omega
  have hpos : 0 < 2*P.b := Nat.mul_pos (by decide) H.positive
  have hmem : H.cuts.Spans s.sites (weight (Q.subwt wt) univ) (2*P.b) := by
    intro d hd hu a ha
    exact H.include_band (hs d hd hu a ha)
      ((Nat.le_mul_of_pos_left d hpos).trans (hu.trans (hlen.trans (Nat.le_mul_of_pos_left _ H.pos))))
  refine high_of_bands s fail cover P.loss (fun i => ((2*(P.N/P.F^6):ℕ):ℝ)+x i)
    (C := H.cuts) (k := P.allowance) ?_ (hc ▸ hpos) hb ?_ ?_ ?_
  · rw [← hc]
    exact hmem.includes s.hit
  · rw [← hc]
    exact hp
  · have hh : 1 ≤ (P.coefficient:ℝ) := by
      exact_mod_cast (Nat.le_add_left 1 ((P.gap+1)*P.allowance))
    have hv := H.real_budget hlen hh (x := x) hx
    rw [← hn]
    exact hv
  · change ((P.allowance*(P.gap+1):ℕ):ℝ) ≤ _
    rw [mul_comm]
    exact_mod_cast Nat.le_succ _

end Valid
end
end Erdos1183.Terminal.Run.Recipe
