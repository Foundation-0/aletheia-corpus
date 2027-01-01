import Erdos1183.TreeFirmPrice

/-! A sharp padded square bound lifts the early horizontal count
to the stage needed by the terminal packet. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Terminal Terminal.Run Growth Growth.Design Word Remote
open scoped Classical BigOperators
noncomputable section

variable {α β κ Ω ι : Type} [PartialOrder α] [DecidableEq α] [Fintype α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {H d B e n m k L Q τ J K z r t : ℕ} {v : Kit H} {A : Address} {S : Finset ℕ}

theorem larger (h : RectangleFree S k) (he : k ≤ K) : RectangleFree S K := by
  intro a U V hu hv hs
  obtain ⟨X,hx,hX⟩ := exists_subset_card_eq ((Nat.succ_le_succ he).trans hu.ge)
  obtain ⟨Y,hy,hY⟩ := exists_subset_card_eq ((Nat.succ_le_succ he).trans hv.ge)
  exact h a X Y hX hY fun x hu y hv => hs x (hx hu) y (hy hv)

theorem firm_le (d : ℕ) : Rect.firm d ≤ pad d := by
  rw [Rect.firm,Rect.side,pad,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem padded_of_firm (h : A.Padded S z (Rect.firm d)) :
    A.Padded S z (pad d) := fun _ ht => larger (h _ ht) (firm_le _)

theorem label_cost (hr : Remote.limit B n ≤ d) (hu : z ≤ lg n) :
    z*lg n*Rect.firm d ≤ pad d := by
  unfold Remote.limit at hr
  have h₀ : 8*d ≤ d^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  have h₁ : Bits (lg n) (lg (lg n)+1) := (lg_hi _).le
  have h₂ := ((h₁.sub hu).mul h₁).mul ((Bits.refl (d^2/4)).pow 3)
  exact h₂.mono (by omega)

theorem stronger (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : fees (global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hc : R.F.c ≤ d) (hr : limit R.B (s.P.length R.wt) ≤ rank d)
    (hs : rank d+1 ≤ d) (hk : (pad d)^12 < s.P.length R.wt)
    (hl : 0 < z) (hu : z ≤ lg (s.P.length R.wt))
    (ha : Padded s.P R.wt (v.book.D d) (Rect.firm d))
    (hf : Few v.book m e s.P R.wt (z*lg (s.P.length R.wt))) (t : ℕ) :
    Few v.book m t s.P R.wt (pad d) := by
  have hn : (Rect.firm d)^12 < s.P.length R.wt :=
    (Nat.pow_le_pow_left (firm_le d) _).trans_lt hk
  have hb : 0 < z*lg (s.P.length R.wt)*Rect.firm d :=
    Nat.mul_pos (Nat.mul_pos hl (hl.trans_le hu)) (Nat.pow_pos (Nat.pow_pos (by decide)))
  have hx := shift_bound hg hp hz hc hr hn hb ha hf
  obtain ⟨j,hj,_⟩ := hf
  exact ⟨j,hj,card_image_le.trans (hx.trans (label_cost (hr.trans (by omega)) hu))⟩

end
end Erdos1183.Tree.Compare.Clock

