import Erdos1183.TerminalStretch
/-! A long column leaves insufficient space for refining a
cheap group in a different congruence class. -/
namespace Erdos1183.Terminal
open Finset Tree
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {wt : α → ℕ} {S : Finset ℕ}
variable {d Q T A M N a e R : ℕ} {B U C V G H X Y I : Finset α}

theorem Anchor.no_cheap (h : Anchor wt S B U a e R) (hv : Valid B U)
    (hc : Caps S d Q A) (hs : Step d Q e) (hq : 0 < Q) (ht : Q*T ≤ R)
    (hr : 0 < R) (hh : H ⊆ U \ B) (hf : Flat wt e H) (hl : A < 2*H.card)
    (hy : Y ⊆ U \ B) (ha : Anti Y) (hp : Apart H Y)
    (hw : ∀ y ∈ Y, d ∣ Q*wt y ∧ ¬e ∣ wt y ∧ wt y ≤ T*e) :
    Y.card < Q*Q := by
  by_contra! hlarge
  obtain ⟨u,hu,W,hW,hsize,hwt⟩ := equal_group hq
    (fun x hx => hs.weight (hw x hx).1) hlarge
  have h₀ := hv.free hf.anti hh
  have h₁ := h.column hh hf (q := 1) (by simp) hr
  rw [Nat.mul_one] at h₁
  have hi := hp.symm.stays hy
  have h₂ := h₁.refined (hW.trans hi) hs.pos hq (hs.weight (hw u hu).1) hsize hwt
    (fun x hx => (hw x (hW hx)).2.2) (ht.trans (Nat.le_add_left _ _))
  have hm := h₂.cap (h₀.free (ha.sub hW) (hW.trans hi)) (hc (hs.refine (hw u hu).1))
  have hg : 2 ≤ e/Nat.gcd e (wt u) := by
    have he := Nat.div_mul_cancel (Nat.gcd_dvd_left e (wt u))
    have hn : ¬ e ∣ wt u := (hw u hu).2.1
    have hd := Nat.gcd_dvd_right e (wt u)
    have := hs.pos
    by_contra! hn'
    have hx' (z : ℕ) (hz : z < 2) : z = 0 ∨ z = 1 := by omega
    rcases hx' _ hn' with hx|hx
    · rw [hx,zero_mul] at he
      omega
    rw [hx,one_mul] at he
    exact hn (he ▸ hd)
  rw [Nat.mul_comm] at hl
  exact hl.not_ge ((Nat.mul_le_mul (by omega : H.card ≤ H.card+R-Q*T) hg).trans hm)

end Erdos1183.Terminal
