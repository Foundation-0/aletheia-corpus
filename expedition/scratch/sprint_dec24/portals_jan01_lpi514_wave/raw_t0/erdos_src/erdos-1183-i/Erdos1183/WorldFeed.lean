import Erdos1183.WorldReceipt
import Erdos1183.WorldWatch
import Erdos1183.PlaneLaw

/-! The underlying reference process freezes the old slab laws at
the cutoff and generates the rest with independent coordinates. -/
namespace Erdos1183.World.Lid.Setup
open Finset Law Growth Growth.Time Word Near Near.Schedule Near.Remote Near.Remote.Plane
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {i j k l m n u A B D J x y : ℕ}
    {G Ω Ξ Y ι : Type*} [Fintype G] [DecidableEq G] (v : Setup P S L J n G)
variable (s : Finset G) (r : v.First Record)
    [Fintype Ξ] [Fintype Y] {R : Ω → Record}
    (w : Presentation P S A B D J J R Ξ Y ι)

section
variable {Γ : Type*} {Δ : Γ → Type*} [Fintype Γ] [DecidableEq Γ]
    [∀ g, DecidableEq (Δ g)] [∀ g, Fintype (Δ g)] (W : Type) [Fintype W] [DecidableEq W]

private def bitCount : Fintype (Cells W Δ) := inferInstance
private def bitDec : DecidableEq (Cells W Δ) := inferInstance
end

scoped instance extraFin : Fintype v.Extra := bitCount (Δ := v.slab) (P.KeysAt S J 0)
scoped instance extraDec : DecidableEq v.Extra := bitDec (Δ := v.slab) (P.KeysAt S J 0)

def feed : Source (Ω × v.Draws) Ξ (Y × v.History) (ι ⊕ v.Extra) where
  outside := w.source.outside
  old ξ := (w.source.old ξ).step (fun _ => v.stored r (w.frozen ξ))
  bank ξ y := (w.source.bank ξ y.1).join v.plane.free
  decode ξ y f := (w.source.decode ξ y.1 (Bank.left f),mix s y.2 (Bank.right f))

def refLaw (b : Record) : Law v.Draws := product (r.hybridLaw b s)

theorem mixed (b : Record) (F : v.Draws → ℝ) :
    (v.stored r b).E (fun y => v.plane.free.law.E (fun f => F (mix s y f))) =
    (v.refLaw s r b).E F :=
  mix_E r b s F

variable [Fintype ι] [DecidableEq ι] [Fintype Ω]

theorem feed_law :
    (v.feed s r w).law = w.source.law.step (fun a => v.refLaw s r ((R a).before A B)) := by
  apply law_eq
  intro F
  rw [source_E,E_step,source_E]
  apply w.source.outside.E_congr
  intro ξ
  change ((w.source.old ξ).step (fun _ => v.stored r (w.frozen ξ))).E _ = _
  rw [E_step]
  apply (w.source.old ξ).E_congr
  intro y
  let f := fun b h => F (w.source.decode ξ y b,h)
  let g := fun z b => v.plane.free.law.E (fun a => f b (mix s z a))
  refine ((v.stored r (w.frozen ξ)).E_congr (g := fun z =>
    (w.source.bank ξ y).law.E (g z)) ?_).trans ?_
  · intro z
    exact Bank.join_E (w.source.bank ξ y) v.plane.free
      (fun b a => f b (mix s z a))
  rw [commute]
  apply (w.source.bank ξ y).law.E_congr
  intro b
  have he : (R (w.source.decode ξ y b)).before A B = w.frozen ξ :=
    (w.decoded ξ y).earlier b
  rw [he]
  exact v.mixed s r (w.frozen ξ) (f b)

end
end Erdos1183.World.Lid.Setup
