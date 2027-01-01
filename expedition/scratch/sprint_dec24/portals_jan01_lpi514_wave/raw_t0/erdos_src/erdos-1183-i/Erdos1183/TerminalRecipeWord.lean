import Erdos1183.TerminalJointTransfer
import Erdos1183.TerminalRecipeMargins
import Erdos1183.GrowthGeometry

/-! Construct the truncated frame on the actual mixed-radix book.
No observational key is assumed at the omitted upper slots. -/

namespace Erdos1183.Terminal.Run.Recipe
open Finset Giant Growth Growth.Design Word
open scoped Classical
noncomputable section

variable {P : Recipe} {i h m c e : ℕ} {v : Kit h}
variable {X S : Finset ℕ}

theorem slots (v : Kit h) (m c e : ℕ) :
    Fintype.card ↥(v.book.hidden (min m c) e) ≤ rank c + 1 := by
  rw [Fintype.card_coe,← card_range (rank c+1)]
  apply card_le_card_of_injOn rank
  · intro i hi
    have hm := (Layout.mem_hidden.mp hi).1
    exact mem_range.mpr (Nat.lt_succ_of_le
      (rank_mono (hm.le.trans (min_le_right _ _))))
  · intro i hi j hj he
    have hm (t : ℕ) (ht : t ∈ v.book.hidden (min m c) e) : Mark t :=
      ((v.hidden_iff t).mp (Layout.mem_hidden.mp ht).2.2).2
    exact (hm i hi).2.symm.trans ((congrArg point he).trans (hm j hj).2)

namespace Valid
variable (H : P.Valid)
include H

theorem strong (hi : i ∈ P.bands) : P.F^19 ≤ P.N := by
  apply Nat.le_of_mul_le_mul_left _ P.positive
  rw [← pow_succ']
  exact (H.large hi).trans ((H.high hi).trans (Nat.mul_le_mul_right _ H.unit))

theorem extent (hi : i ∈ P.bands) : P.cap*(2*2^i) ≤ P.N^2 := by
  calc
    _ ≤ P.F*(P.F*(P.F*P.N)) := Nat.mul_le_mul H.cap
      (Nat.mul_le_mul H.twice ((H.high hi).trans (Nat.mul_le_mul_right _ H.unit)))
    _ = P.F^3*P.N := by ring
    _ ≤ P.N*P.N := Nat.mul_le_mul_right _ ((P.power (by decide)).trans (H.strong hi))
    _ = _ := by ring

omit H in
theorem shorten (v : Kit h) (hc : h ≤ c) (he : e ≤ c) (hm : Reach e (P.F^200)) :
    Respects (P.F^2*v.book.D c) (v.book.W m e) (v.book.W (min m c) e) := by
  rcases le_total m c with hu | hu
  · rw [min_eq_left hu]
    exact fun _ _ _ => Iff.rfl
  rw [min_eq_right hu]
  have hh : Bits (P.F^2) (leash c) := (hm.later he).sub (P.power (by decide))
  exact Layout.shorter hu le_rfl (fun _ => ((v.large _ hc).short hh).trans_le (v.tall hc).1)
    (fun _ hi => v.separate hi hh)

theorem ready (v : Kit h) (m c : ℕ) (hm : Reach e (P.F^200)) :
    v.book.Ready (min m c) e (P.F^200) (P.F^48) :=
  v.ready _ (Nat.pow_pos P.positive) (H.twice.trans (Nat.le_self_pow (by decide) _))
    hm ((P.power (by decide : 48 ≤ 200)).trans hm)

theorem frame (v : Kit h) (m : ℕ) (hc : rank c+1 ≤ P.F) (hm : Reach e (P.F^200)) :
    P.Geometry (H.ready v m c hm).frame :=
  ⟨le_rfl,(Recipe.slots v m c e).trans hc,fun _ => le_rfl⟩

theorem truncated (hi : i ∈ P.bands) (hc : h ≤ c) (he : e ≤ c)
    (hm : Reach e (P.F^200)) (hd : P.N^2 ≤ v.book.D c)
    (ha : AliasBound (v.book.W m e) X (v.book.D c))
    (ht : (P.plan i).FullTests (H.scope hi) S (v.book.W m e))
    (hx : X ⊆ S) :
    (P.plan i).Tests (H.scope hi) X (v.book.W (min m c) e) := by
  have h₁ : 8*P.F ≤ P.F^2 :=
    (Nat.mul_le_mul_right _ (le_trans (by decide) H.bits)).trans (sq _).ge
  have h₂ := H.room.trans H.cap
  have h₃ := P.positive
  apply ht.truncate hx (fun _ => H.fit hi) ha (shorten v hc he hm) ((H.extent hi).trans hd)
  · rw [show v.book.D c+v.book.D c+v.book.D c = 3*v.book.D c by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  · change v.book.D c+v.book.D c+2*P.b*(3*v.book.D c) ≤ _
    rw [show v.book.D c+v.book.D c+2*P.b*(3*v.book.D c) = (2+6*P.b)*v.book.D c by ring]
    exact Nat.mul_le_mul_right _ (by omega)

end Valid
end
end Erdos1183.Terminal.Run.Recipe
