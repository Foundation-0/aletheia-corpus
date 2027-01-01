import Erdos1183.TerminalShortCap
import Erdos1183.TerminalShortSingle

/-! A direct band test for both orientations of RUN. All active and
carried factors use the original word sites. The explicit filtering
price does not involve the slot palettes. -/

namespace Erdos1183.Terminal.Run.Recipe
open Finset Growth Growth.Design Word _root_.Erdos1183.Tree Tree.Dyadic
open scoped Classical
noncomputable section

variable {P : Recipe} {i h m c e a l k C A K V G D E j r d : ℕ}
    {v : Kit h} {S : Finset ℕ} {t : RunRow}
variable {α β κ Ω ι : Type} [PartialOrder α] [Fintype α] [DecidableEq α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {L Q : ℕ} {T : Node α} {wt : α → ℕ}
    {w : ℕ → Bool} {b : Bool} {N : ℕ}

theorem Valid.before (H : P.Valid) (hi : i ∈ P.bands)
    (ht : (P.plan i).Main t) : P.limit i ≤ t.step ∧ P.limit i ≤ P.N := by
  have hb : P.Q*P.limit i ≤ 2^i :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))).trans
      (Nat.mul_div_le _ _)
  exact ⟨Nat.le_of_mul_le_mul_left (hb.trans ht.1.2.1) H.pos,
    Nat.le_of_mul_le_mul_left (hb.trans (H.high hi)) H.pos⟩

theorem Valid.short_plan (H : P.Valid) (hi : i ∈ P.bands)
    (hm : Reach e (P.F^200)) (hx : T.places wt ⊆ S)
    (hs : ShortTests v.book S m a l k C (P.plan i) (H.scope hi))
    (hb : P.GridBudget K V G D E j)
    (ht : P.GridTests i K V (v.book.W m e) S)
    (hw : ∀ x, 0 < wt x) (hf : T.Feasible wt w b N)
    (hc : CubeFree (colour w b T.base (T.length wt)) j)
    (hu : (T.shifts wt).card ≤ 2^E)
    (hd : Remote.Padded T wt d r) (hr : r ≤ 2^P.g) (hn : P.N ≤ d) :
    (P.plan i).Inputs (H.scope hi) (combined (T.subwt wt) (T.carrywt wt)) (T.places wt) := by
  have hp := combined_pos (T.subwt_pos hw) (T.carrywt_pos hw)
  refine ⟨hp,H.directions hb hm ht hx hw hf hc hu,?_⟩
  intro Y t ht' hM hY
  obtain ⟨f⟩ := hs t ht' _ hM
  have he := hb.entropy hw hf hc hu
  have hl : P.f ≤ t.gaps := by
    have := H.flat
    have hx : 2*P.b ≤ t.gaps := ht'.2.1
    omega
  obtain ⟨hv,hv'⟩ := H.before hi ht'
  have hcap := H.short_cap hb hm (ht.thin _ ht'.1) hx (he.induced Y) hp hY hd hr hl
    (lt_of_lt_of_le hM hv) (hM.le.trans (hv'.trans hn))
  exact ⟨hcap,f.count hx hY hp hcap⟩

theorem Valid.short_inputs (H : P.Valid) (hi : i ∈ P.bands)
    (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : Remote.fees (Remote.global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hn : P.N = s.P.length R.wt) (hf : R.F.c ≤ c)
    (hr : Remote.limit R.B P.N ≤ rank c) (hc : h ≤ c) (he : e ≤ c)
    (hu : rank c+1 ≤ P.F) (hm : Reach e (P.F^200))
    (hA : Cap ↥s.P.active A) (hq : 2*A+1+Fintype.card ↥s.P.carry ≤ P.q)
    (hx : s.P.places R.wt ⊆ S)
    (ht : (P.plan i).FullTests (H.scope hi) S (v.book.W m e))
    (hs : ShortTests v.book S m a l k C (P.plan i) (H.scope hi))
    (hb : P.GridBudget K V G D E j)
    (hgrid : P.GridTests i K V (v.book.W m e) S)
    (hcu : CubeFree (colour R.word R.color s.P.base (s.P.length R.wt)) j)
    (hshift : (s.P.shifts R.wt).card ≤ 2^E)
    (hpad : Remote.Padded s.P R.wt (v.book.D c) r) (hsize : r ≤ 2^P.g) :
    BandInputs (P.plan i) (H.scope hi) H.cuts i (2*P.b)
      (s.P.subwt R.wt) (s.P.carrywt R.wt) (H.ready v m c hm).frame
      (s.P.places R.wt) s.P.base A := by
  have hl : weight (s.P.subwt R.wt) univ ≤ P.N := by
    rw [hn,s.P.subwt_full,Node.length]; omega
  have ht' := H.pending hi hg hp hz hn hf hr hc he hm ht hx
  have hw := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) P.N).trans (place_bound v H.node hc hr)
  exact H.inputs (H.frame v m hu hm) hi hA hq hl (s.P.combined R.wt) ht'
    (H.short_plan hi hm hx hs hb hgrid R.pos hp.reached.feasible hcu hshift hpad hsize hw)

end
end Erdos1183.Terminal.Run.Recipe
