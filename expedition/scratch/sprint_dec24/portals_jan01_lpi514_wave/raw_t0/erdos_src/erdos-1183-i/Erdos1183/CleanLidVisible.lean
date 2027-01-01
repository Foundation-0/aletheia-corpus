import Erdos1183.CleanLidSeed
import Erdos1183.WorldProjection

/-!
Observation at two cutoffs. The initial word of a remote
cap and the entire guard on a witness are visible before
any later entries have been exposed.
-/
namespace Erdos1183.World.Record
open Finset Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {R T : Record} {r : Ray} {A B L g t x : ℕ}

theorem earlier_shift (R : Record) (P : World) (hg : g ≤ A) (ht : t ≤ B) (x : ℕ) :
    (R.before A B).shift P g t x = R.shift P g t x := by
  refine congrArg₂ Bool.xor (congrArg₂ Bool.xor rfl (blend_congr ?_)) (blend_congr ?_)
  · intro i hi
    exact ite_eq_left ((mem_Ico.mp hi).2.trans_le hg)
  intro i hi
  have hu := (mem_Ico.mp hi).2.trans_le ht
  have he := (epoch_le (mem_Ico.mp hi).1).trans_lt hu
  exact keep_mask (ite_eq_left he) (fun _ => ite_eq_left hu)

theorem Same.earlier (he : (T.before A B).site x = (R.before A B).site x)
    (P : World) (hg : g ≤ A) (ht : t ≤ B) :
    T.shift P g t x = R.shift P g t x :=
  (T.earlier_shift P hg ht x).symm.trans
    ((Same.shift he P _ _).trans (R.earlier_shift P hg ht x))

theorem Same.earlier_sign (he : (T.before A B).site x = (R.before A B).site x)
    (hg : g < A) : T.signBit g x = R.signBit g x := by
  simpa only [before,ite_eq_left hg] using Same.sign he g

theorem Same.earlier_super (he : (T.before A B).site x = (R.before A B).site x)
    (ht : t < B) : T.super t x = R.super t x := by
  simpa only [before,ite_eq_left ht] using Same.cover he t

theorem earlier_amount (he : ∀ j : Fin r.n, (T.before A B).site (r.point j) =
    (R.before A B).site (r.point j)) (ha : assign (epoch P.B r.i) ≤ A) (hl : L ≤ B) (c : Cut) :
    T.amount P r c L = R.amount P r c L :=
  amount_congr (fun j => Same.earlier (he j) P ha hl) c

theorem Seal.earlier (h : R.Seal P r) (ha : r.i < A) (hb : sign P.B r.i ≤ B)
    (he : ∀ j ∈ r.witness P,
      (T.before A B).site (r.point j) = (R.before A B).site (r.point j)) : T.Seal P r :=
  h.transfer (fun j hj => Same.earlier (he j hj) P ha.le hb)
    (fun j hj => Same.earlier_sign (he j hj) ha)

theorem Intact.earlier (h : R.Intact P r t) (ht : t ≤ B)
    (he : ∀ j ∈ r.witness P,
      (T.before A B).site (r.point j) = (R.before A B).site (r.point j)) : T.Intact P r t :=
  Lid.Erosion.transfer h (fun _ _ hu j hj => Same.earlier_super (he j hj) (hu.trans_le ht))

theorem Secured.earlier (h : R.Secured P r L t)
    (ha : assign (epoch P.B r.i) ≤ A) (hl : L ≤ B) (ht : t ≤ B)
    (he : ∀ j : Fin r.n,
      (T.before A B).site (r.point j) = (R.before A B).site (r.point j)) :
    T.Secured P r L t :=
  h.transfer (fun j => Same.earlier (he j) P ha hl)
    (fun _ _ hu j hj => Same.earlier_super (he ⟨j,mem_range.mp hj⟩) (hu.trans_le ht))

end
end Erdos1183.World.Record
