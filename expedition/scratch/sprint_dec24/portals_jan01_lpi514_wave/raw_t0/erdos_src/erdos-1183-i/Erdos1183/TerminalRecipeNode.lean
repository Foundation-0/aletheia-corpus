import Erdos1183.TerminalRecipeTop
import Erdos1183.TerminalRecipeFibre
import Erdos1183.TerminalRecipeSite
import Erdos1183.TerminalRecipeTiny

/-! A single input package on actual places at a pending node,
shared by both orientations of RUN. -/

namespace Erdos1183.Terminal.Run
open Finset _root_.Erdos1183.Tree Tree.Dyadic Growth Growth.Design Word
open scoped Classical
noncomputable section

theorem sum_width {α β : Type*} [PartialOrder α] [PartialOrder β] {w u : ℕ}
    (ha : WidthLE α w) (hb : WidthLE β u) :
    WidthLE (α ⊕ β) (w+u) := by
  intro X h
  have hl : Anti X.toLeft := fun _ _ hx hy hxy => Sum.inl.inj
    (h (mem_toLeft.mp hx) (mem_toLeft.mp hy) (Sum.inl_le_inl_iff.mpr hxy))
  have hr : Anti X.toRight := fun _ _ hx hy hxy => Sum.inr.inj
    (h (mem_toRight.mp hx) (mem_toRight.mp hy) (Sum.inr_le_inr_iff.mpr hxy))
  exact card_toLeft_add_card_toRight.ge.trans (Nat.add_le_add (ha _ hl) (hb _ hr))

theorem carry_width {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {Q : Node α} {n : ℕ} (h : Q.copies ≤ n) : WidthLE ↥Q.carry (Nat.log 2 n) := by
  intro X hx
  have ha : Anti (Tree.extend X) := by
    intro x y he hf hxy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    exact congrArg Subtype.val (hx hu hv hxy)
  apply Nat.le_log_of_pow_le (by decide)
  rw [← Terminal.extend_card]
  exact ((Profile.Live.anti_small ha).trans (trace_card_mono (Tree.extend_sub _))).trans h

namespace Recipe
variable {P : Recipe} {i h m c e a l w k C A : ℕ} {v : Kit h} {S : Finset ℕ}
variable {α β κ Ω ι : Type} [PartialOrder α] [Fintype α] [DecidableEq α]
    {R : Board α β κ Ω ι} {s : Tree.Stage α} {e₀ : ℕ → ℕ} {f : ℕ → ℕ → ℝ}
    {L Q : ℕ}

theorem Valid.node_inputs (H : P.Valid) (hi : i ∈ P.bands)
    (hg : R.Gate e₀ L f) (hp : R.Pending e₀ L s)
    (hz : Remote.fees (Remote.global v m R.F.c) R.wt Q s ≤ R.cross s)
    (hn : P.N = s.P.length R.wt) (hf : R.F.c ≤ c)
    (hr : Remote.limit R.B P.N ≤ rank c) (hc : h ≤ c) (he : e ≤ c)
    (hu : rank c+1 ≤ P.F) (hm : Reach e (P.F^200))
    (hA : Cap ↥s.P.active A) (hq : 2*A+1+Fintype.card ↥s.P.carry ≤ P.q)
    (hw : WidthLE ↥s.P.active w)
    (hx : s.P.places R.wt ⊆ S)
    (ht : (P.plan i).FullTests (H.scope hi) S (v.book.W m e))
    (hs : SingleTests v.book S m e a l (w+Nat.log 2 P.N) k C (P.plan i) (H.scope hi))
    (ha : ∀ d, (P.plan i).Allowed d → AntichainBound
      (combined (s.P.subwt R.wt) (s.P.carrywt R.wt)) d P.Q P.h P.f P.p) :
    BandInputs (P.plan i) (H.scope hi) H.cuts i (2*P.b)
      (s.P.subwt R.wt) (s.P.carrywt R.wt) (H.ready v m c hm).frame
      (s.P.places R.wt) s.P.base A := by
  have hl : weight (s.P.subwt R.wt) univ ≤ P.N := by
    rw [hn,s.P.subwt_full,Node.length]; omega
  have ht' := H.pending hi hg hp hz hn hf hr hc he hm ht hx
  have hc' : s.P.copies ≤ P.N := hp.reached.few.trans hn.ge
  have hw' := sum_width hw (carry_width hc')
  have hpos := combined_pos (s.P.subwt_pos R.pos) (s.P.carrywt_pos R.pos)
  exact H.inputs (H.frame v m hu hm) hi hA hq hl (s.P.combined R.wt) ht'
    (hs.inputs hx hpos hw' ha)

end Recipe
end
end Erdos1183.Terminal.Run
