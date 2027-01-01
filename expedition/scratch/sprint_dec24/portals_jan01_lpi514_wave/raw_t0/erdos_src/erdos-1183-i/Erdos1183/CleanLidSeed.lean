import Erdos1183.CleanLidSurvive
import Erdos1183.WorldKeep

/-!
The pre-remote error threshold is the observed integer error
count for the cut. Each ordinary margin gives a positive
threshold in range, at which erosion is initially empty.
-/
namespace Erdos1183.World.Record
open Finset Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S : Finset ℕ} {R T : Record} {r : Ray} {c : Cut} {L t : ℕ}

theorem amount_bound (R : Record) (P : World) (r : Ray) (c : Cut) (L : ℕ) :
    R.amount P r c L ≤ r.n := by
  simpa [amount] using (Finset.card_le_univ (errors (row (R.bandWord P r.i L) r) (Ticket.target (r,c))))

theorem Holds.quoted (h : R.Holds P (r,c) L) (hr : r.Full P S) :
    0 < R.amount P r c L ∧ budget r.i ≤ 1048576*r.i*R.amount P r c L := by
  have hi : 0 < (r.i:ℝ) := Nat.cast_pos.mpr hr.toFits.ipos
  have hm : (budget r.i:ℝ)/(4096*r.i) < R.amount P r c L :=
    h.margin (hr.toFits.prepared.scale _ (epoch_le hr.active) _ hr.sizes.1 hr.sizes.2)
  have hp : 0 < (R.amount P r c L:ℝ) := lt_of_le_of_lt (by positivity) hm
  have hs := (div_lt_iff₀ (by positivity : 0 < (4096:ℝ)*r.i)).mp hm
  have hb : (budget r.i:ℝ) ≤ 1048576*r.i*R.amount P r c L := by
    nlinarith only [hs,mul_pos hi hp]
  exact ⟨Nat.cast_pos.mp hp,by exact_mod_cast hb⟩

theorem secured_start (hr : r.Full P S) (h : ∀ c ∈ cuts r.n, R.Holds P (r,c) L) :
    R.Secured P r L L :=
  fun c hc => ⟨((h c hc).quoted hr).1,Lid.Erosion.empty le_rfl⟩

theorem amount_congr (he : ∀ j : Fin r.n,
    T.bandWord P r.i L (r.point j) = R.bandWord P r.i L (r.point j)) (c : Cut) :
    T.amount P r c L = R.amount P r c L := by
  have hh : row (T.bandWord P r.i L) r = row (R.bandWord P r.i L) r := funext he
  rw [amount,amount,hh]

theorem Secured.transfer (h : R.Secured P r L t)
    (hw : ∀ j : Fin r.n, T.bandWord P r.i L (r.point j) = R.bandWord P r.i L (r.point j))
    (he : ∀ n, L ≤ first P.B n → first P.B n < t → ∀ j ∈ range r.n,
      T.super (first P.B n) (r.point j) = R.super (first P.B n) (r.point j)) :
    T.Secured P r L t := by
  intro c hc
  rw [amount_congr hw]
  exact ⟨(h c hc).1,(h c hc).2.transfer he⟩

theorem Secured.same (h : R.Secured P r L t)
    (he : ∀ j : Fin r.n, T.site (r.point j) = R.site (r.point j)) :
    T.Secured P r L t :=
  h.transfer (fun j => Same.shift (he j) _ _ _)
    (fun _ _ _ j hj => Same.cover (he ⟨j,mem_range.mp hj⟩) _)

theorem Intact.same (h : R.Intact P r t)
    (he : ∀ j ∈ r.witness P, T.site (r.point j) = R.site (r.point j)) :
    T.Intact P r t :=
  Lid.Erosion.transfer h (fun _ _ _ j hj => Same.cover (he j hj) _)

theorem Seal.same (h : R.Seal P r)
    (he : ∀ j ∈ r.witness P, T.site (r.point j) = R.site (r.point j)) :
    T.Seal P r :=
  h.transfer (fun j hj => Same.shift (he j hj) _ _ _) (fun j hj => Same.sign (he j hj) _)

end
end Erdos1183.World.Record
