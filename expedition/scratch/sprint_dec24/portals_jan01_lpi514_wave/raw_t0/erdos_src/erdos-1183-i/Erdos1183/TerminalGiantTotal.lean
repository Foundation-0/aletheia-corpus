import Erdos1183.TerminalGiantMarks

/-! Summation over all labels at one dyadic step, assuming the
incoming span fits the local geometric cutoff. -/

namespace Erdos1183.Terminal.Giant
open Finset Run
open scoped Classical

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key} {i : ι}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {J : Tree.Extension α} {wt : α → ℕ} {cw : β → ℕ} {σ : Scope}
variable {a d s z R Z k : ℕ} {S : Finset ℕ} {fee : ℕ → ℕ}

theorem Ticket.fits (e : Ticket σ J wt cw) (hb : Suitable σ wt β)
    (hr : σ.N + weight cw univ ≤ R) (a : ℕ) :
    e.second a ≤ e.first a + R := by
  have hsub : e.R ⊆ (univ : Finset α).disjSum (univ : Finset β) := by
    rintro (x|y) _
    · exact inl_mem_disjSum.mpr (mem_univ _)
    · exact inr_mem_disjSum.mpr (mem_univ _)
  have hi := weight_mono (combined wt cw) hsub
  rw [weight_combined] at hi
  have := hb.len
  unfold second first
  omega

def Visible (σ : Scope) (J : Tree.Extension α) (wt : α → ℕ) (cw : β → ℕ)
    (U : Angle.Frame ι M key) (a d s z : ℕ) :=
  Lit σ J wt cw a σ.H s z ∧
    ∃ (i : ι) (e : Ticket σ J wt cw), e.first a = z ∧ Signal U d i z (e.second a)

theorem local_total (hb : Suitable σ wt β)
    (hr : σ.N + weight cw univ ≤ R)
    (hl : ∀ i, Local U d σ.q σ.E σ.N Z i ∨ Beyond U d R i)
    (hf : ∀ s ∈ S, ∃ Y : Finset ℕ, fee s ≤ k*Y.card ∧
       ∀ z ∈ Y, Visible σ J wt cw U a d s z) :
    (∑ s ∈ S, fee s) * Z ≤ (k*σ.spread σ.H)*(Fintype.card ι * (σ.area*σ.N)) := by
  choose! Y hc hs using hf
  have hh := lit_total hb (fun s h z hz => (hs s h z hz).1) hc
  refine (Nat.mul_le_mul_right Z hh).trans ?_
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  let A := S.biUnion Y
  have he : ∀ z ∈ A, ∃ i : ι,
      Local U d σ.q σ.E σ.N Z i ∧
      ∃ e : Ticket σ J wt cw, e.first a = z ∧ Signal U d i z (e.second a) := by
    intro z hz
    obtain ⟨s,hss,hz⟩ := mem_biUnion.mp hz
    obtain ⟨i,e,rfl,h⟩ := (hs _ hss z hz).2
    exact ⟨i,(hl i).resolve_right (fun H => (H _ _ h).not_ge (e.fits hb hr _)),e,rfl,h⟩
  rcases A.eq_empty_or_nonempty with ha | ⟨z,hz⟩
  · change A.card*Z ≤ _
    rw [ha,card_empty,zero_mul]
    exact Nat.zero_le _
  have : Nonempty ι := ⟨(he _ hz).choose⟩
  choose! f hg ht using he
  refine partition_price f (card_le_univ _) ?_
  intro B hB hn h
  obtain ⟨y,hy⟩ := hn
  refine local_area (cw := cw) (J := J) (a := a) hb (hg _ (hB hy)) ?_
  intro x hx
  rw [h y hy x hx]
  exact ht x (hB hx)

end Erdos1183.Terminal.Giant
