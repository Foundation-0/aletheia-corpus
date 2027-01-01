import Erdos1183.TreeCentre

/-! Choose a maximal projected row on a genuine clock patch.
The actual clock baseline ensures that the centre observed for
every temporal position is available at the very same time label. -/

namespace Erdos1183.Tree.Compare
open Finset Terminal Terminal.Giant Terminal.Run
open scoped Classical BigOperators
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Erdos1183.Angle.Frame ι M key}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {J : Extension α}
    {u v t s j k d e a z x n : ℕ} {Y : Finset α}
    {σ : Scope} {K G : Finset β} {S D : Finset ℕ}
    {E : Finset (Finset (α ⊕ β))} {p : RunRow} {R : Plan}

def Centred (J : Extension α) (wt : α → ℕ) (cw : β → ℕ) (u v a : ℕ) (p : RunRow) :=
  ∀ j ≤ p.gaps, ∃ x K, Centre J wt cw u v x ∧ IsIdeal K ∧
    p.base+j*p.step = a+weight cw K+x

theorem Centred.all (h : Centred J wt cw u v a p)
    (hs : ∀ I, IsIdeal I → a+weight (combined wt cw) I ∈ S) :
    AllStarts S (combined wt cw) (liftBlock (light J u v) β) p := by
  intro Z hz y hy
  obtain ⟨j,hj,rfl⟩ := RunRow.mem_sites.mp hy
  obtain ⟨x,K,hx,hK,he⟩ := h _ hj
  obtain ⟨I,hi,hh,_⟩ := hx _ hz
  have hu := hs _ (disj_ideal hi hK)
  rw [weight_combined,hh] at hu
  convert hu using 1
  omega

theorem centre_row (J : Extension α) (hu : u ≤ v) (hv : v ≤ Fintype.card α)
    (hh : row z d k ⊆ idealWeights
      (inducedWeight (combined wt cw) (largeBlock α β u v))) (a : ℕ) :
    Centred J wt cw u v a ⟨offset J wt cw u v a+z,d,k⟩ := by
  intro j hj
  obtain ⟨I,hi,he⟩ := mem_idealWeights.mp (hh (mem_row.mpr ⟨j,hj,rfl⟩))
  obtain ⟨x,K,hx,hK,h⟩ := centre_of_patch (wt := wt) (cw := cw) J hu hv hi
  refine ⟨x,K,hx,hK,?_⟩
  dsimp only [offset]
  omega

theorem focal (hg : R.Good σ U) (ht : R.Tests σ S key)
    (hi : R.Inputs σ (combined wt cw) S)
    (hs : ∀ I, IsIdeal I → a+weight (combined wt cw) I ∈ S)
    (hb : Giant.Band J wt σ.H σ.M s u v)
    (hf : Run.Frame (combined wt cw) E (largeBlock α β u v) (liftBlock (rim J u v) β)
      (liftBlock (light J u v) β) D σ.H R.d (2*R.b) σ.g) :
    ∃ p, Prepared R σ J wt cw S E D u v p ∧ Centred J wt cw u v a p := by
  obtain ⟨t,d,A,hp,hc⟩ := hf.primary R.Q
  let p : RunRow := ⟨offset J wt cw u v a+t,d,A⟩
  have ha : ∀ e, stepSet D R.Q e → R.Allowed e := fun _ => hg.steps hf.range
  have had := ha _ hp.step
  have hh : Centred J wt cw u v a p :=
    centre_row J hb.ordered hb.bound hp.support a
  have hstart := hh.all hs
  have hrow := hstart ∅ (Tree.trace_empty _)
  rw [show weight (combined wt cw) ∅ = 0 by simp [weight]] at hrow
  have he : A ≤ R.cap := ht.cap d had hrow
  have hmain : R.Main p := ⟨had,hc,he⟩
  have hfit := (hg.fit A ⟨hc,he⟩).scale
  have hop : ∀ e ∈ D, AntichainBound (combined wt cw) e R.Q R.h R.b σ.p := by
    intro e hD
    have he := (Nat.zero_le _).trans_lt (hf.low.trans_le (hf.range _ hD).1)
    have h := hi.anti e (ha e ⟨e,hD,Step.initial he _⟩)
    exact fun G hG hsize => h G hG (hg.high.trans hsize)
  have hop' : ∀ e ∈ D, AntichainBound (combined wt cw) e R.Q R.h R.b R.p :=
    fun e hD G hG hsize W hw hwa hdis => (hop e hD G hG hsize W hw hwa hdis).trans hg.slack
  have hdis : ∀ e ∈ D, liftBlock (rim J u v) β ⊆ incompatible (combined wt cw) e R.Q R.h :=
    fun e hD => tiny_incompatible hi.pos hg.positive fun _ hx =>
      (Nat.mul_le_mul_left _ (hf.tiny _ hx)).trans_lt (hg.below.trans_le (hf.range e hD).1)
  have hy : weight (combined wt cw) (liftBlock (light J u v) β) < σ.M := by
    rw [lift_weight]
    exact hb.toStable.light_weight σ.width
  obtain ⟨hK,hcnt⟩ := hi.single _ p hmain hy hstart
  exact ⟨p,⟨hmain,ha,hp.cap,hf,hf.data hfit hi.pos hg.below hp hop',
    hf.peaks.boundary hfit.bits hf.heavy_size hf.bound_size hf.disjoint hop hdis,
    hstart,hK,hy,hcnt⟩,hh⟩

end
end Erdos1183.Tree.Compare
