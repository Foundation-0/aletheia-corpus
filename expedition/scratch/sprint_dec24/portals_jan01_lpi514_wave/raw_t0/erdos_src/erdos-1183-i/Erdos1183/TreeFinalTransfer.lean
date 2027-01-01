import Erdos1183.TreeStation

/-! Transfer complete primitive tests to the original scalar bound
with all constants fixed before choosing the ambient window. -/

namespace Erdos1183.Tree.Compare.Clock.Setup
open Finset Growth Growth.Design Word Address Defect
open Erdos1183.Tree.Dyadic Filter
open scoped Classical BigOperators
noncomputable section

variable {β γ κ Ω ι : Type} [Fintype Ω] {H B L N C m τ : ℕ}
  {v : Kit H} {F : Profile B} {A : Setup F} {e₀ : ℕ → ℕ}
  {μ : Law Ω} {w : Ω → ℕ → Bool} {cat : Catalogue β κ Ω ι}
  {q : β → γ} {p : γ → ℝ} {cheap : Address → Finset γ} {R : ℝ}

def combined (A : Setup F) (v : Kit H) (e₀ : ℕ → ℕ) (N L C : ℕ)
    (w : Ω → ℕ → Bool) (cat : Catalogue β κ Ω ι) :=
  joined (A.costs v e₀ N L w cat) (Collar.bill v C N L B)

omit [Fintype Ω] in
theorem combined_nn (A : Setup F) (v : Kit H) (e₀ : ℕ → ℕ) (N L C : ℕ)
    (w : Ω → ℕ → Bool) (cat : Catalogue β κ Ω ι) :
    ∀ ω x n, 0 ≤ A.combined v e₀ N L C w cat ω x n :=
  joined_nn (A.costs_nn v e₀ N L w cat) (Collar.bill_nn v C N L B)

omit [Fintype Ω] in
theorem combined_local (A : Setup F) (v : Kit H) (e₀ : ℕ → ℕ) (N L C : ℕ)
    (w : Ω → ℕ → Bool) (cat : Catalogue β κ Ω ι) (ω : Ω) (x n : ℕ) :
    A.charge N L w ω x n + F.extra e₀ N L (exponent B) w ω x n ≤
    A.combined v e₀ N L C w cat ω x n :=
  (le_add_of_nonneg_right (Rect.Firm.bill_nn ..)).trans
    ((le_add_of_nonneg_right (root_nn ..)).trans (le_add_of_nonneg_right (Collar.bill_nn ..)))

theorem Samples.ready (h : Samples A v m τ N L e₀ μ w) (hc : Cutoff A v τ C L e₀)
    (ha : Assessed A v m τ N L C μ w cat) (ω : Ω) (hω : 0 < μ.mass ω) :
    Ready A v m τ cat e₀ N L ω (w ω) (A.combined v e₀ N L C w cat ω) := by
  refine ⟨hc.room,h.top,h.roof,fun n hn => (hc.clock _ hn).toScales,?_⟩
  intro r b hr hu hv ht
  have h₁ (x n : ℕ) : Collar.bill v C N L B x n ≤ A.combined v e₀ N L C w cat ω x n :=
    le_add_of_nonneg_left (A.costs_nn ..)
  have h₂ (x n : ℕ) : A.charge N L w ω x n ≤ A.combined v e₀ N L C w cat ω x n :=
    (le_add_of_nonneg_right (F.extra_nn ..)).trans (A.combined_local ..)
  have h₃ (x n : ℕ) :
      Rect.Firm.bill v N L B w ω x n ≤ A.combined v e₀ N L C w cat ω x n :=
    (le_add_of_nonneg_left (add_nonneg (A.charge_nn ..) (F.extra_nn ..))).trans
      ((le_add_of_nonneg_right (root_nn ..)).trans (le_add_of_nonneg_right (Collar.bill_nn ..)))
  have hsafe := Collar.safe hr hc.min (hc.ample _ hr.enough) h₁
  have hb := brief hc.clock hr h₂
  obtain ⟨hs,hm⟩ := ha _ hω r hr.legal hu hsafe hv ht b hb
  exact ⟨⟨hc.clock _ hr.enough,hr.start,Rect.Firm.padded hr h₃,hs,hb⟩,hm⟩

theorem Samples.good (h : Samples A v m τ N L e₀ μ w) (hc : Cutoff A v τ C L e₀)
    (hR : 0 ≤ R) (hc' : cat.Priced F N μ q p cheap R)
    (hp : cat.Projection F N L) (ha : Assessed A v m τ N L C μ w cat) :
    GoodWord N (2*2) ((2:ℝ)^L+1) (2*(8+8+4+2*(R+1)+1+1)) := by
  refine Fixed.select (word := w) (h.priced hc' hc) (by positivity)
    (A.costs_nn v e₀ N L w cat) (Collar.bill_nn v C N L B)
    (Collar.price v C N L B hc.min hc.ample) ?_
  intro ω hω
  let fee := A.combined v e₀ N L C w cat ω
  have hn : ∀ x n, 0 ≤ fee x n := A.combined_nn v e₀ N L C w cat ω
  have hj : F.Charged e₀ N L (w ω) (A.charge N L w ω) := charged hc.clock hc.start
  have hv : F.Covers e₀ N L (w ω) fee :=
    hj.covers (A.charge_nn N L w ω) (A.combined_local v e₀ N L C w cat ω)
  have h₁ := (h.ready hc ha ω hω).contract (K := (2:ℝ)^L)
  have h₂ := (h₁.handles hp hv hn hc.raised le_rfl).ready
  refine h₂.certified hn (by norm_num) (le_add_of_nonneg_left (by positivity)) ?_
  intro x n
  exact (le_add_of_nonneg_left (A.local_nn ..)).trans (le_add_of_nonneg_right (Collar.bill_nn ..))

open Asymptotics

theorem complete {N₀ : ℕ} (L : ℕ) (R : ℝ)
    (h : ∀ N ≥ N₀, GoodWord N (2*2) ((2:ℝ)^L+1) (2*(8+8+4+2*(R+1)+1+1))) :
    (fun n : ℕ => (Erdos1183.f n : ℝ)) =Θ[atTop] erdos_1183.parts.i.answer :=
  theta_of_good (by norm_num) (by positivity) h

end
end Erdos1183.Tree.Compare.Clock.Setup

