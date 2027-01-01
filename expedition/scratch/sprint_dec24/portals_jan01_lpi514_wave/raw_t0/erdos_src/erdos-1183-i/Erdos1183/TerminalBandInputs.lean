import Erdos1183.TerminalPlanBins
import Erdos1183.TerminalExternalCharge
import Erdos1183.TerminalRunCharge

/-! Connect a one-band plan to the explicit clock windows. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

variable {ι γ : Type*} [Fintype ι] {key : ℤ → γ} {M : ℤ}
variable {U : Angle.Frame ι M key}
variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {σ : Scope} {R : Plan} {S D : Finset ℕ}
variable {v : RunRow} {E : Finset (Finset (α ⊕ β))} {W : Finset (Finset α)}
variable {a s u t h i j A e : ℕ} {J : Tree.Extension α} {C : Cuts} {L : Finset Tree.Tile}

structure Link (R : Plan) (σ : Scope) (C : Cuts) (i h : ℕ) : Prop where
  tiny : C.H i = σ.H
  width : C.M i = σ.M
  step : 2^i = R.d
  count : h = 2*R.b
  ratio : R.ratio ≤ 2^C.gap

structure BandInputs (R : Plan) (σ : Scope) (C : Cuts) (i h : ℕ)
    (wt : α → ℕ) (cw : β → ℕ) (U : Angle.Frame ι M key) (S : Finset ℕ) (a A : ℕ) : Prop where
  link : Link R σ C i h
  valid : R.Good σ U
  small : Suitable σ wt β
  tests : R.Tests σ S key
  data : R.Inputs σ (combined wt cw) S
  support : ∀ I, IsIdeal I → a+weight (combined wt cw) I ∈ S
  cap : Tree.Cap α A
  room : (2*A+1+Fintype.card β)*2 < 2^σ.g

theorem Link.large (hL : Link R σ C i h) (hj : i+C.gap < j) (he : 2^j ≤ e) :
    R.ratio*R.d ≤ e := by
  rw [← hL.step,Nat.mul_comm]
  refine (Nat.mul_le_mul_left _ hL.ratio).trans ?_
  rw [← Nat.pow_add]
  exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj.le).trans he

namespace BandInputs
variable (H : BandInputs R σ C i h wt cw U S a A)
include H

theorem setup (hs : Stable J wt (C.H i) (C.M i) u t)
    (hf : Frame (combined wt cw) E (largeBlock α β u t) (liftBlock (rim J u t) β)
      (liftBlock (light J u t) β) D (C.H i) (2^i) h σ.g) :
    ∃ v, Prepared R σ J wt cw S E D u t v := by
  rw [H.link.tiny,H.link.step,H.link.count] at hf
  rw [H.link.width] at hs
  exact hf.setup H.support H.valid H.tests H.data
    (by rw [lift_weight]; exact hs.light_weight σ.width)

theorem active (hp : Piece J wt L (C.H i) (C.M i) (2^i) h (C.targets J wt L h (i,s)) u t) :
    Band J wt σ.H σ.M s u t ∧
    ∃ v, Prepared R σ J wt cw S (withCarry (C.targets J wt L h (i,s)) β)
      (relevant wt (body α u t) (2^i)) u t v := by
  refine ⟨?_,H.setup hp.stable (hp.frame cw H.cap H.room)⟩
  rw [← H.link.tiny,← H.link.width]
  refine ⟨hp.stable,?_⟩
  obtain ⟨I,hi,rfl⟩ := hp.upper
  exact (mem_filter.mp hi).2.2

theorem incoming {V : Finset (Finset β)} (hh : 0 < h) (hl : C.H i < 2^i)
    (hn : V.Nonempty) (hv : ∀ K ∈ V, High cw (2^i) h K)
    (hb : Batch J wt (C.H i) (C.M i) s u t) :
    Band J wt σ.H σ.M s u t ∧
    ∃ v, Prepared R σ J wt cw S (bundle (allAt J wt (C.H i) (C.M i) s) V)
      (relevant cw univ (2^i)) u t v := by
  refine ⟨?_,H.setup hb.toStable (hb.frame hh hl hn hv H.cap H.room)⟩
  rw [← H.link.tiny,← H.link.width]
  exact ⟨hb.toStable,hb.label⟩

theorem second (hf : Prepared R σ J wt cw S E D u t v)
    (hj : i+C.gap < j) (he : 2^j ≤ e)
    {b : ℕ} (hs : AllStarts S (combined wt cw) (liftBlock (light J u t) β) ⟨b,e,h⟩) :
    E.card ≤ R.err := by
  rw [H.link.count] at hs
  rcases le_total σ.L (weight (combined wt cw) (liftBlock (light J u t) β)) with hn | hn
  · exact hf.overlap H.valid H.tests hn (H.link.large hj he) hs
  · exact hf.small H.valid hn

theorem at_larger (hp : Piece J wt L (C.H i) (C.M i) (2^i) h (C.targets J wt L h (i,s)) u t)
    (hl : C.larger wt h i u t) :
    (ideals β).card*(C.targets J wt L h (i,s)).card ≤ R.err := by
  obtain ⟨_,_,hf⟩ := H.active hp
  obtain ⟨j,_,hj,e,he,_,b,hs⟩ := hp.overlap hl H.support
  rw [← withCarry_card]
  exact H.second hf hj he hs

theorem outside_top {V : ℕ → Finset (Finset β)} (hh : 0 < h) (hi : i ∈ C.bands)
    (hv : ∀ j ∈ C.bands, ∀ K ∈ V j, High cw (2^j) h K)
    (hn : (V i).Nonempty) (he : ¬Exposed C V i)
    (hb : Batch J wt (C.H i) (C.M i) s u t) :
    (bundle (allAt J wt (C.H i) (C.M i) s) (V i)).card ≤ R.err := by
  have hx : ¬∀ j ∈ C.bands, (V j).Nonempty → j ≤ i+C.gap := fun h => he ⟨hi,hn,h⟩
  push Not at hx
  obtain ⟨j,hj,⟨K,hK⟩,hlarge⟩ := hx
  obtain ⟨d,hd,_,G,hp,hg⟩ := hv j hj K hK
  obtain ⟨b,hs⟩ := hb.overlap hp hg H.support
  obtain ⟨_,_,hf⟩ := H.incoming hh (C.tiny i hi) hn (hv _ hi) hb
  exact H.second hf hlarge hd hs

end BandInputs
end
end Erdos1183.Terminal.Run
