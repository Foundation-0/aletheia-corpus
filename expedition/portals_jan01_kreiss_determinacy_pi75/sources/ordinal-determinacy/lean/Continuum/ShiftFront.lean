import Continuum.ShiftSteps

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Limit.Packing
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F N V D : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j k γ δ ε : Ord} {t : P}

def front (M : Z) (S : Stages.Series) (G : Z) (k i : Ord) :=
  if i < k then extension M (G ∩ (S i).P) else extension M G

namespace Staged
variable (d : Staged a S H) (e : Levels C S)
include d e

theorem pieces (gen : GenericOver a M G) (hi : i < T.endPt) :
    TwoStep (front M S G T.endPt i) (front M S G T.endPt (i+1)) (S i).γ (S i).δ := by
  have hg := d.real gen
  have high := (d.ctx.ctx _ hi).high
  have rule : T.allowed i (Alphabet.fromWorld (C := C) G) =
      Label.allowed (extension M (G ∩ a.earlier i)) (S i).γ (S i).δ := by
    rw [d.earlier i hi]
    exact d.allowed _ hi _ gen
  rw [front,ite_eq_left hi,← d.earlier _ hi,front]
  rcases (show i+1 ≤ T.endPt from succ_le_iff.mpr hi).eq_or_lt with q|q
  · rw [ite_eq_right (not_lt.mpr q.ge)]
    exact terminal_factor d.pres d.ctx.model (d.realized e) (d.tokens e) q gen hg rfl high rule
  · rw [ite_eq_left q,← d.earlier _ q]
    exact successor_factor d.pres d.ctx.model (d.realized e) (d.tokens e) q gen hg d.tail rfl high rule

theorem permits (top : ∀ i < T.endPt, T.read t i = ∅) (gen : GenericOver a M G)
    (hi : i < T.endPt) (z : Seed.Chosen M (S i).P (S i).R (C.code t)
      (S i).γ.toZFSet (S i).δ.toZFSet) :
    Seed.Permit (front M S G T.endPt i) (S i).γ.toZFSet (S i).δ.toZFSet := by
  have hom := prefix_homogeneous d.pres d.ctx.model (d.realized e) (d.tokens e)
    (d.size e) hi top d.tail
  have above := prefix_top d.pres a hi top d.tail
  rw [d.earlier _ hi, d.order _ hi] at hom above
  have r := d.ctx.ctx _ hi
  rw [front,ite_eq_left hi]
  exact (Seed.eligible_iff r.base above hom (d.project hi gen) r.row r.high).mp z.1

end Staged

end
end CanonicalContinuum.Flat.Shift
