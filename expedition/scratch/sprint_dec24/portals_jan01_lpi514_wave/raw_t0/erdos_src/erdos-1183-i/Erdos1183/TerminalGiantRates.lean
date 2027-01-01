import Erdos1183.TerminalRelay
import Erdos1183.GiantCrossing

/-! Per-scale angular billing. The same crossing threshold is used
for the normal-size carry and the two separated projected sums. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {i : ι}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ}
variable {J : Tree.Extension α} {σ : Scope}
variable {P a d k h Z : ℕ} {S : Finset ℕ} {fee : ℕ → ℕ} {T : Twin σ cw P}

structure Rates (U : Angle.Frame ι M key) (σ : Scope) (d Z : ℕ) : Prop where
  pos : 0 < Z
  room : 128*(Z:ℤ) ≤ M
  active : (σ.q:ℤ) ≤ M
  many : 0 < σ.q
  angular : 2*(σ.E:ℤ) ≤ 3*M^2*d

def Scope.areaBill (σ : Scope) (k count Z : ℕ) :=
  (k*σ.spread σ.H)*(count*(σ.area*σ.N))/Z

def Scope.twinBill (σ : Scope) (k count Z : ℕ) :=
  count * ((k*σ.spread σ.H)*(σ.N+σ.E+1)/Z)

def Scope.bill (σ : Scope) (k count Z : ℕ) :=
  max (σ.areaBill k count Z) (σ.twinBill k count Z)

def Paid (wt : α → ℕ) (cw : β → ℕ) (U : Angle.Frame ι M key)
    (a N P B h : ℕ) (i : ι) (tax : ℕ) :=
  ∀ c, N < Threshold.cutoff (U.data i) →
    Relay wt cw a P B c (Tree.Sweep.Match (U.data i) h (Threshold.cutoff (U.data i))) →
    c ≤ tax

theorem Rates.exception (H : Rates U σ d Z) :
    (σ.E:ℤ) ≤ 3*M^2*d := by
  have := H.angular
  omega

theorem Rates.normal (H : Rates U σ d Z) (hb : Suitable σ wt β)
    (hr : ((σ.N+weight cw univ:ℕ):ℤ) ≤ M*σ.N)
    (hf : ∀ s ∈ S, ∃ Y : Finset ℕ, fee s ≤ k*Y.card ∧
       ∀ z ∈ Y, Visible σ J wt cw U a d s z) :
    ∑ s ∈ S, fee s ≤ σ.bill k (Fintype.card ι) Z := by
  have h := local_total hb
    (show σ.N+weight cw univ ≤ σ.N+weight cw univ from le_rfl)
    (fun i => dichotomy U i H.pos H.room H.active H.angular hr) hf
  exact ((Nat.le_div_iff_mul_le H.pos).mpr h).trans (le_max_left _ _)

theorem Rates.twins (H : Rates U σ d Z) (hb : Suitable σ wt β)
    (he : σ.E ≤ h*d) (hd : d ≤ σ.N)
    (hf : ∀ s ∈ S, ∃ i, Twin.Measured σ J wt cw T U a d s i k (fee s))
    {tax : ι → ℕ}
    (hp : ∀ i, Paid wt cw U a σ.N P (k*σ.spread (σ.H+σ.E)) h i (tax i)) :
    ∑ s ∈ S, fee s ≤ σ.bill k (Fintype.card ι) Z + ∑ i, tax i := by
  rcases S.eq_empty_or_nonempty with hs | ⟨s,hs⟩
  · rw [hs,sum_empty]
    exact Nat.zero_le _
  have : Nonempty ι := ⟨(hf s hs).choose⟩
  choose! f hm using hf
  let B := (k*σ.spread σ.H)*(σ.N+σ.E+1)/Z
  have hsum : ∀ i ∈ (univ : Finset ι), (∑ s ∈ S.filter (fun s => f s = i), fee s) ≤
      B+tax i := by
    intro i _
    have hh : ∀ s ∈ S.filter (fun s => f s = i), Twin.Measured σ J wt cw T U a d s i k (fee s) := by
      intro s hs
      obtain ⟨hmem,heq⟩ := mem_filter.mp hs
      rw [← heq]
      exact hm _ hmem
    rcases le_or_gt (Threshold.cutoff (U.data i)) σ.N with hl | hl
    · exact ((Nat.le_div_iff_mul_le H.pos).mpr (Twin.area hb H.many
        (local_of_cutoff H.pos H.room H.active H.angular hl) hh)).trans (Nat.le_add_right _ _)
    · exact (hp i _ hl (Twin.relay hb he (hd.trans hl.le) hh)).trans (Nat.le_add_left _ _)
  have htot := sum_le_sum hsum
  rw [sum_fiberwise_of_maps_to (s := S) (t := univ) (g := f) (fun _ _ => mem_univ _) fee,
    sum_add_distrib,sum_const,card_univ,Nat.nsmul_eq_mul] at htot
  exact htot.trans (Nat.add_le_add_right (le_max_right _ _) _)

end
end Erdos1183.Terminal.Giant
