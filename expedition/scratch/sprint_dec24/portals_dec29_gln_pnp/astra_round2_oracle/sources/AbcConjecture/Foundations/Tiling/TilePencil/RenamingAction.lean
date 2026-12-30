module

public import AbcConjecture.Foundations.Tiling.LevelZeroRankParty
import AbcConjecture.Foundations.Tiling.TileCover.BreakPoints
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.TilePencil

variable {I : Finset Bit} {j : ℕ} {g : Equiv.Perm (Omega Bit)}

theorem breakPoints_move (x : LeveledPartitionParty Bit) : breakPoints (x.move g) = breakPoints x := by
  have h : BreaksIn (x.move g) = BreaksIn x := funext fun E => propext (and_congr_right fun _ =>
    forall₅_congr fun _ _ _ _ _ => (Supp.moveIso g).injective.eq_iff)
  rw [breakPoints, breakPoints, h]

private theorem card_image_eq {A B : Type} [Fintype A] [DecidableEq B] {f f' : A → B}
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') : #(univ.image f) = #(univ.image f') := by
  have le {f f' : A → B} (h : ∀ a a', f a = f a' → f' a = f' a') : #(univ.image f') ≤ #(univ.image f) := by
    refine card_le_card_of_surjOn (Function.extend f f' id) fun b hb => ?_
    obtain ⟨a, -, rfl⟩ := mem_image.1 hb
    exact ⟨f a, mem_image_of_mem f (mem_univ a), Function.FactorsThrough.extend_apply (fun _ _ => h _ _) id a⟩
  exact le_antisymm (le fun a a' => (h a a').2) (le fun a a' => (h a a').1)

variable {e : Words I j ≃ Words I j}
  (he : ∀ (Y : Var Bit) ω ω', (e ω).lab (Y.move g) = (e ω').lab (Y.move g) ↔ ω.lab Y = ω'.lab Y)
include he

theorem logLabelCount_move (Y : Var Bit) : logLabelCount (Y.move g) I j = logLabelCount Y I j := by
  rw [logLabelCount, logLabelCount, ← card_image_eq (he Y), ← image_univ_equiv e, image_image, image_univ_equiv]
  rfl

theorem latWt_move (x : LeveledPartitionParty Bit) : latWt (x.move g) I j = latWt x I j := by
  simp only [latWt, LeveledPartitionParty.move, logLabelCount_move he]

theorem partyEnd_move (x : LeveledPartitionParty Bit) : ((partyEnd I j (x.move g)).comap e).Eqv (partyEnd I j x) := by
  have hw : ((partyEndAtLevels I j (x.move g) (breakPoints x)).comap e).w0 = (partyEndAtLevels I j x (breakPoints x)).w0 :=
    congrArg Neg.neg (latWt_move he x)
  rw [partyEnd, partyEnd, breakPoints_move]
  refine ⟨TileCover.det_img ((TileCover.det_partyEndAtLevels ..).comap e) (TileCover.det_partyEndAtLevels ..) (fun l => .inr ⟨l, rfl⟩) ?_ hw.le,
    TileCover.det_img (TileCover.det_partyEndAtLevels ..) ((TileCover.det_partyEndAtLevels ..).comap e) (fun l => .inr ⟨l, rfl⟩) ?_ hw.ge⟩
  · rintro (_ | u) ω ω' h
    exacts [congrArg e (h none rfl), (he _ ω ω').2 (h (some u) rfl)]
  · rintro (_ | u) ω ω' h
    exacts [e.injective (h none rfl), (he _ ω ω').1 (h (some u) rfl)]

end AbcFoundations.Tiling.TilePencil
