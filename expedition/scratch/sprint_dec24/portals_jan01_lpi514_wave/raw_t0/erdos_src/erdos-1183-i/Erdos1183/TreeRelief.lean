import Erdos1183.TreeAuction

/-! One package of numerical bounds per physical slot. Test an actual
match only on the observed panel. The far test avoids all shape and
high-batch assumptions. -/

namespace Erdos1183.Tree.Remote
open Finset Segment Erdos1183.Angle Terminal Terminal.Giant Incoming Slot Word
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ} {M : ℤ} {V : Channel M}
    {Q h b k Y d r C F L e : ℕ} {U : Layout} {T : Shelf U L e}

structure PanelData (V : Channel M) (Y : ℕ) where
  H : ℕ
  A : ℕ
  G : ℕ
  Z : ℕ
  a : ℝ
  f : Focus V Y H (A+1)
  rate : RateCard f G Z a

abbrev Menu (T : Shelf U L e) :=
  ∀ i : ↥(U.hidden L e), PanelData (T.channel i) (T.Y i.val)

variable {S : Menu T}

def Clear (S : Menu T) (P : Node α) (wt : α → ℕ) (Q : ℕ) :=
  ∀ i, ¬Tender P wt Q (S i).G (S i).a (S i).f

structure Distant (S : Menu T) (P : Node α) (wt : α → ℕ) : Prop where
  fits : ∀ i : ↥(U.hidden L e), i.val ∉ T.near → P.length wt ≤ (T.channel i).D
  copies : ∀ i : ↥(U.hidden L e), i.val ∉ T.near → P.copies ≤ (S i).G
  invoice : ∀ i : ↥(U.hidden L e), i.val ∉ T.near → P.score * (P.copies:ℝ) ≤ (S i).a*P.length wt

structure LocalBill (S : Menu T) (P : Node α) (wt : α → ℕ) (Q h k r C F : ℕ) : Prop where
  shifts : ∀ i : ↥(U.hidden L e), i.val ∈ T.near → (P.shifts wt).card ≤ (S i).G
  fits : ∀ i : ↥(U.hidden L e), i.val ∈ T.near → Room P k Q h (S i).H ((S i).A+1)
  invoice : ∀ i : ↥(U.hidden L e), i.val ∈ T.near → (token C F r (T.loss i.val+1):ℝ) ≤ (S i).a

theorem Clear.distant (hc : Clear S P wt Q) (hd : Distant S P wt)
    (hw : ∀ x, 0 < wt x)
    (hf : P.places wt ⊆ P.footprint wt) : noFar P wt (T.slots (P.length wt)) := by
  rintro x hx y hy ⟨i,hi,hj,ha⟩
  let u : ↥(U.hidden L e) := ⟨i,hj⟩
  have ho : Outer P wt (T.channel u) := ⟨x,hf hx,y,hf hy,ha⟩
  exact hc u (ho.tender hw (hd.copies u hi) (hd.fits u hi) (hd.invoice u hi))

theorem token_mono {d' : ℕ} (C F r : ℕ) (h : d ≤ d') : token C F r d ≤ token C F r d' :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Dyadic.two_mono (Nat.add_le_add_left h _)))

theorem Clear.reject (hc : Clear S P wt Q) (hl : LocalBill S P wt Q h k r C F)
    (hw : ∀ x, 0 < wt x) (hb : 0 < b) (hp : P.copies ≤ 2^(k+1))
    (i : ↥(U.hidden L e)) (hi : i.val ∈ T.near)
    (ht : Nonempty (Connection P wt Q h b (k-r) k (T.channel i) (T.Y i.val)))
    (hd : d ≤ T.loss i.val+1) (he : price P wt C F r d) : False := by
  obtain ⟨s⟩ := ht
  exact hc i (s.tender hw (hl.shifts i hi) hb (hl.fits i hi) hp he
    ((Nat.cast_le.mpr (token_mono C F r hd)).trans (hl.invoice i hi)))



theorem Clear.cleared (hc : Clear S P wt Q) (hl : LocalBill S P wt Q h k r C F)
    (hw : ∀ x, 0 < wt x) (hb : 0 < b) (hp : P.copies ≤ 2^(k+1))
    (hf : noFar P wt (T.slots (P.length wt))) :
    Cleared P wt Q h b k r C F (T.slots (P.length wt)) := by
  refine ⟨hf,?_,?_⟩
  · rintro v hv j hj d ⟨i,ht,hd,x,hx,y,hy,_,hi,hs⟩ he
    by_cases hn : i ∈ T.near
    · change T.cutoff i ≤ v.step at ht
      rw [T.cutoff_eq hi] at ht
      exact hc.reject hl hw hb hp ⟨i,hi⟩ hn (connection hv hj hx hy hs ht)
        (Nat.le.step hd) he
    exact hf _ (hv.support hj hx) _ (hv.support hj hy) ⟨i,hn,hi,hs.toAlias⟩
  · rintro v w hv he j hj ⟨i,hi,x,hx,y,hy,z,hz,t,ht,hn,hm,_,_,⟨ha,hs⟩,_,hs'⟩
    exact hc.reject hl hw hb hp ⟨i,ha⟩ hi (connected hv hj hx hy hz ht hn hm hs hs')
      (Nat.succ_pos _ ) he

end
end Erdos1183.Tree.Remote


