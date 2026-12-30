import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N : ℕ}

def frameChangeHom (u c : ι → ZMod N) : (BlockVariableName dep → ZMod N) →+ (BlockVariableName dep → ZMod N) where
  toFun v := fun
    | (β, false) => v (β, false) + c (G.Blk.l β) * v (β, true)
    | (β, true) => u (G.Blk.l β) * v (β, true)
  map_zero' := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp
  map_add' v w := by
    funext α; rcases α with ⟨β, _ | _⟩ <;> simp <;> ring

theorem frameChangeHom_surjective (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (frameChangeHom (dep := dep) u c) := by
  intro w
  let x : Blk dep → ZMod N := fun β => ((hu (G.Blk.l β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.Blk.l β) * x β
    | (β, true) => x β, ?_⟩
  funext α
  rcases α with ⟨β, _ | _⟩
  · show w (β, false) - c (G.Blk.l β) * x β + c (G.Blk.l β) * x β = w (β, false)
    ring
  · show u (G.Blk.l β) * (((hu (G.Blk.l β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)) = w (β, true)
    have h := Units.mul_inv_cancel_left (hu (G.Blk.l β)).unit (w (β, true))
    rw [IsUnit.unit_spec] at h
    exact h

theorem dictionaryFrame_eq_frameHom (q : ℕ) (Mx : ι → ℕ) (z : ι → ℤ) (E : BlockVariableName dep → NameSampleSpace → ZMod N) (ω : NameSampleSpace) :
    (fun α => auxiliaryPrimeFrame q Mx z E α ω) =
      frameChangeHom (fun l => (q : ZMod N) ^ Mx l) (fun l => (z l : ZMod N)) (fun α => E α ω) := by
  funext α; rcases α with ⟨β, _ | _⟩ <;> rfl

theorem frameFactsOf : FrameFactsOf := by
  intro _ ι _ _ dep N q _ Mx z E hq
  refine ⟨fun hE => ?_, fun y hy => ?_⟩
  · have hs := frameChangeHom_surjective (dep := dep) (fun l => (q : ZMod N) ^ Mx l) (fun l => (z l : ZMod N))
      (fun l => hq.pow _)
    have := hE.comp (JetTheory.balanced_hom _ hs)
    convert this using 1
    funext ω
    exact dictionaryFrame_eq_frameHom q Mx z E ω
  · funext α
    rcases α with ⟨β, _ | _⟩
    · funext ω
      show E (β, false) ω + ((0 : ι → ℤ) (G.Blk.l β) : ZMod N) * E (β, true) ω +
          y (G.Blk.l β) * ((q : ZMod N) ^ Mx (G.Blk.l β) * E (β, true) ω) =
        E (β, false) ω + (z (G.Blk.l β) : ZMod N) * E (β, true) ω
      rw [← hy]; simp; ring
    · rfl

end Frame

end AbcNumberFields.E.Scale
