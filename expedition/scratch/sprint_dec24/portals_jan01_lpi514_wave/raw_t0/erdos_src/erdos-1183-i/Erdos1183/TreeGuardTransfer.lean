import Erdos1183.TreeGuards
import Erdos1183.TerminalFlavorUse

/-! Per-copy charge for a failed absolute guard. This is accounted
in addition to the already summed quotient collars. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Growth Growth.Design Word Address Defect Terminal.Run
open Erdos1183.Tree.Dyadic Filter
open scoped Classical BigOperators
noncomputable section

variable {β γ κ Ω ι : Type} [Fintype Ω] {H B L N C m τ : ℕ}
  {v : Kit H} {F : Profile B} {A : Setup F} {e₀ : ℕ → ℕ}
  {μ : Law Ω} {w : Ω → ℕ → Bool} {cat : Catalogue β κ Ω ι}
  {q : β → γ} {p : γ → ℝ} {cheap : Address → Finset γ} {R : ℝ}
  {P : World} {S : Finset ℕ} {g : Ω → ℕ → ℕ → ℝ}

theorem Samples.guarded_good (h : Samples A P.kit P.top P.B N L e₀ μ w)
    (hc : Cutoff A P.kit P.B C L e₀) (hg : Guards A P S C N L μ w g)
    (hR : 0 ≤ R) (hc' : cat.Priced F N μ q p cheap R)
    (hp : cat.Projection F N L) (ha : Passed A P S C N L μ w cat) :
    GoodWord N (2*2) ((2:ℝ)^L+1) (2*(8+8+4+2*(R+1)+4+1+1)) := by
  let fees := fun ω x n => A.costs P.kit e₀ N L w cat ω x n + g ω x n
  have hf : ∀ ω x n, 0 ≤ fees ω x n :=
    fun _ _ _ => add_nonneg (A.costs_nn ..) (hg.nn ..)
  have hm : Fixed μ fees N (8+8+4+2*(R+1)+4) :=
    Budget.plus (h.priced hc' hc) hg.cost
  refine Fixed.select (word := w) hm (by positivity) hf (Collar.bill_nn P.kit C N L B)
    (Collar.price P.kit C N L B hc.min hc.ample) ?_
  intro ω hω
  let fee := joined fees (Collar.bill P.kit C N L B) ω
  have hn : ∀ x n, 0 ≤ fee x n := joined_nn hf (Collar.bill_nn P.kit C N L B) ω
  have hi (x n : ℕ) : A.combined P.kit e₀ N L C w cat ω x n ≤ fee x n :=
    add_le_add_left (le_add_of_nonneg_right (hg.nn ω x n)) _
  have hj : F.Charged e₀ N L (w ω) (A.charge N L w ω) := charged hc.clock hc.start
  have hv : F.Covers e₀ N L (w ω) fee := hj.covers (A.charge_nn N L w ω)
    (fun x n => (A.combined_local ..).trans (hi x n))

  have hready : Ready A P.kit P.top P.B cat e₀ N L ω (w ω) fee := by
    refine ⟨hc.room,h.top,h.roof,fun n hn => (hc.clock _ hn).toScales,?_⟩
    intro r b hr hu hp' ht
    have h₁ (x n : ℕ) : Collar.bill P.kit C N L B x n ≤ fee x n :=
      le_add_of_nonneg_left (hf ..)
    have h₂ (x n : ℕ) : A.charge N L w ω x n ≤ fee x n :=
      (le_add_of_nonneg_right (F.extra_nn ..)).trans ((A.combined_local ..).trans (hi x n))
    have h₃ (x n : ℕ) : Rect.Firm.bill P.kit N L B w ω x n ≤ fee x n :=
      le_trans ((le_add_of_nonneg_left (add_nonneg (A.charge_nn ..) (F.extra_nn ..))).trans
        ((le_add_of_nonneg_right (root_nn ..)).trans (le_add_of_nonneg_right (Collar.bill_nn ..))))
        (hi x n)
    have h₄ (x n : ℕ) : g ω x n ≤ fee x n :=
      (le_add_of_nonneg_left (A.costs_nn ..)).trans (le_add_of_nonneg_right (Collar.bill_nn ..))
    have hguard := hg.guarded ω hω r hr.legal (hr.smaller h₄).cheap b
    have hsafe := Collar.safe hr hc.min (hc.ample _ hr.enough) h₁
    have hb := brief hc.clock hr h₂
    obtain ⟨hs,hm⟩ := ha _ hω r hr.legal hu hsafe hp' ht b hguard
    have ho := hc.clock _ hr.enough
    exact ⟨⟨ho,hr.start,Rect.Firm.padded hr h₃,hs,hb⟩,
      (lines_of_pass hguard (TinyFree.actual ho.toScales hb) hm).actual⟩
  have h₁ := hready.contract (K := (2:ℝ)^L)
  have h₂ := (h₁.handles hp hv hn hc.raised le_rfl).ready
  refine h₂.certified hn (by norm_num) (le_add_of_nonneg_left (by positivity)) ?_
  intro x n
  exact le_trans ((le_add_of_nonneg_left (A.local_nn ..)).trans
    (le_add_of_nonneg_right (Collar.bill_nn ..))) (hi x n)

end
end Erdos1183.Tree.Compare.Clock.Setup
