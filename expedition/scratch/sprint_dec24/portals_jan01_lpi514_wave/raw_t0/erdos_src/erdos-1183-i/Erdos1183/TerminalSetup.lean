import Erdos1183.TerminalPlan
import Erdos1183.TerminalJointShort

/-! Choose an exact primary, obtain the projection and boundary
estimates, and transfer the full-height tests to the angular key. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

variable {ι γ δ : Type*} [Fintype ι] {key : ℤ → γ} {key' : ℤ → δ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {wt : α → ℕ} {σ : Scope} {R : Plan} {S D : Finset ℕ}
variable {v : RunRow} {F B Y : Finset α} {E : Finset (Finset α)}
variable {a n : ℕ}

theorem Plan.Tests.transfer (h : R.Tests σ S key) (hs : Span S n) (he : Respects n key key') :
    R.Tests σ S key' where
  cap := h.cap
  joint := by
    intro v hv m h₁ h₂ p q hp hq h₃ h₄ h₅ h₆ h₇
    exact he.joint hs (h.joint v hv m h₁ h₂ p q hp hq h₃ h₄ h₅ h₆ h₇)
  overlap := fun v hv m h₁ h₂ b f hf => he.overlap hs (h.overlap v hv m h₁ h₂ b f hf)

structure Setup (R : Plan) (σ : Scope) (wt : α → ℕ) (S : Finset ℕ)
    (E : Finset (Finset α)) (F B Y : Finset α) (D : Finset ℕ) (v : RunRow) : Prop where
  main : R.Main v
  allowed : ∀ e, stepSet D R.Q e → R.Allowed e
  cap : ∀ e, stepSet D R.Q e → RowBound (idealWeights (inducedWeight wt F)) e v.gaps
  frame : Frame wt E F B Y D σ.H R.d (2*R.b) σ.g
  data : RunData wt E F B Y (stepSet D R.Q) (R.s v.gaps) v.gaps σ.g
    (boundaryCost σ.g R.p) (runCost R.Q σ.g R.t R.p)
  boundary : (traces E B).card ≤ 2^(boundaryCost σ.g σ.p)
  starts : AllStarts S wt Y v
  rank : LightCap wt Y R.rank
  span : weight wt Y < σ.M
  count : (Tree.traces Y).card*2^v.gaps ≤ R.base*max (weight wt Y) σ.L

theorem Frame.setup (hf : Frame wt E F B Y D σ.H R.d (2*R.b) σ.g)
    (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S)
    (hg : R.Good σ U) (ht : R.Tests σ S key) (hi : R.Inputs σ wt S)
    (hy : weight wt Y < σ.M) :
    ∃ v, Setup R σ wt S E F B Y D v := by
  obtain ⟨t,d,A,hp,hc⟩ := hf.primary R.Q
  let v := inducedRow wt F Y a t d A
  have ha : ∀ e, stepSet D R.Q e → R.Allowed e := fun _ => hg.steps hf.range
  have had := ha _ hp.step
  have hstart : AllStarts S wt Y v := hf.starts hs hp
  have hrow := hstart ∅ (Tree.trace_empty _)
  rw [show weight wt ∅ = 0 by simp [weight]] at hrow
  have he : A ≤ R.cap := ht.cap d had hrow
  have hmain : R.Main v := ⟨had,hc,he⟩
  have hfit := (hg.fit A ⟨hc,he⟩).scale
  have hop : ∀ e ∈ D, AntichainBound wt e R.Q R.h R.b σ.p := by
    intro e hD
    have he := (Nat.zero_le _).trans_lt (hf.low.trans_le (hf.range _ hD).1)
    have h := hi.anti e (ha e ⟨e,hD,Step.initial he _⟩)
    exact fun G hG hsize => h G hG (hg.high.trans hsize)
  have hop' : ∀ e ∈ D, AntichainBound wt e R.Q R.h R.b R.p :=
    fun e hD G hG hsize W hw hwa hdis => (hop e hD G hG hsize W hw hwa hdis).trans hg.slack
  have hdis : ∀ e ∈ D, B ⊆ incompatible wt e R.Q R.h :=
    fun e hD => tiny_incompatible hi.pos hg.positive fun _ hx =>
      (Nat.mul_le_mul_left _ (hf.tiny _ hx)).trans_lt (hg.below.trans_le (hf.range _ hD).1)
  obtain ⟨hK,hcnt⟩ := hi.single Y v hmain hy hstart
  exact ⟨v,hmain,ha,hp.cap,hf,hf.data hfit hi.pos hg.below hp hop',
    hf.peaks.boundary hfit.bits hf.heavy_size hf.bound_size hf.disjoint hop hdis,
    hstart,hK,hy,hcnt⟩

end
end Erdos1183.Terminal.Run
