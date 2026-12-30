module

public import AbcConjecture.Foundations.Tiling.TensorNetwork.Defs
import AbcConjecture.Foundations.Tiling.TensorNetwork.InitialNetwork
import AbcConjecture.Foundations.Tiling.TensorNetwork.CapStep
import AbcConjecture.Foundations.Tiling.TensorNetwork.TerminalNetwork

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype Z₀] [Fintype W₀] [∀ v, Fintype (X₀ v)]

theorem network (F : Flat) [Nonempty V] {D : CapData B} {ε γ₀ G Φ : ℝ} (hD : D.Good ε γ₀) (T : Fam B Z W V X)
    (T₀ : Fam B Z₀ W₀ V X₀) (h0 : T₀ ≠ 0) (y : V → E2) (hG : Flat.V1 (D.actPlace y) ≤ G) (t : Tables D Z W)
    (hact : t.active T ≠ 0)
    (hΦ : ListBound F.toPFun (T.kr T₀) y D.node D.pos Φ fun b => HalfPerimeter (D.vert b))
    (hs : ∀ i, G * Real.log (Fintype.card Z₀) ≤ t.slack i) :
    F.val (at' (T₀.copied D.node) (Sum.elim y D.pos)) + F.val (at' (t.active T) (D.actPlace y)) ≤
      Φ + ∑ b, t.idle b + (∑ b, HalfPerimeter (D.vert b)) * Real.log (Fintype.card W₀) +
        (1 + Fintype.card B) * ε * Real.log (Fintype.card Z₀) + Fintype.card D.C * (G * Real.log 2) := by
  classical
  have steps : ∀ (H : Finset D.C) (s : B → Finset Z₀), NetworkSteps.networkTensor t T T₀ s H ≠ 0 →
      F.val (at' (NetworkSteps.networkTensor t T T₀ s H) (D.actPlace y)) ≤
        Φ + (∑ b, HalfPerimeter (D.vert b)) * Real.log (Fintype.card W₀) + Fintype.card Z₀ * ∑ b, t.idle b +
          ∑ i ∈ H, (HalfPerimeter (D.pos '' {a | D.capOf a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2) := by
    intro H
    induction H using Finset.induction_on with
    | empty => exact fun s h => by simpa using NetworkSteps.val_base t T T₀ s hD F y hΦ h
    | insert i H hi ih =>
      intro s h
      have : Nonempty Z₀ := ⟨(Function.ne_iff.1 h0).choose (D.capNode i)⟩
      have := NetworkSteps.val_step t T T₀ s hD hi F y ih hG (hs i) h
      rw [sum_insert hi]
      linarith
  obtain ⟨hN, hend⟩ := NetworkSteps.val_end t T T₀ hD F y h0 hact
  have hall := steps _ _ hN
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul] at hall
  linarith [mul_le_mul_of_nonneg_right hD.small (Real.log_natCast_nonneg (Fintype.card Z₀))]

end AbcFoundations.Tiling
