import Erdos1183.TreeChecks
import Erdos1183.TreeProtocol

/-! Tests on named rows only. The horizontal weighted order is
absent from these hypotheses. A positive result can therefore be
used simultaneously for all weighted orders meeting that support. -/

namespace Erdos1183.Tree.Remote
open Finset Word Word.Layout Terminal Terminal.Neighbourhood Trajectory Incoming
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ} {U : Layout} {S : Finset ℕ} {v : RunRow}
    {n H e c a l C w k r d Q h b u : ℕ} {T : Shelf U H e}

structure Fibre (U : Layout) (S : Finset ℕ) (n H e a l w k : ℕ) (v : RunRow) where
  c : ℕ
  z : ℕ
  j : ℕ
  q : ℕ
  height : ℕ
  bits : ℕ
  step : ℕ
  scale : U.Spaced c e z v.gaps (projectionCost (j+1) v.gaps)
  ha : a ≤ c
  hc : c ≤ H
  width : n ≤ U.D c
  positive : 0 < k
  divides : ∀ t, 0 < t → t ≤ k*k*k → t ∣ q
  guards : SquareLaw (U.plus H a l) (verticalPositions S n v) k v.gaps v.step
  long : 0 < v.gaps
  upper : scale.family.height n ≤ 2^height
  palette : PaletteBits (j+1) (Fintype.card scale.family.Vector)
    (scale.family.remoteCount j) height bits
  hits : let D := U.remoteBox a c v.step v.gaps
    D.Hits (verticalPositions S n v) q (latticeRadius w (D.errorSize k))
      (U.W H e) v.gaps v.step j step

namespace Fibre
variable (F : Fibre U S n H e a l w k v)

def centers :=
  let D := U.remoteBox a F.c v.step v.gaps
  rareCenters D S n v F.q (pairRadius (D.errorSize k))

def fee := fibreCost k (trajectoryCost F.scale F.bits F.step)

theorem horizontal (F : Fibre U S (weight wt P.active) H e a l w k v)
    (hs : AllStarts S wt P.active v) (hp : ∀ x, 0 < wt x) (hw : WidthLE ↥P.active w) :
    Horizontal P wt F.centers (fibreCost k 1) F.fee :=
  ⟨(F.scale.remote (b := l) (i := 0) hs hp hw rfl F.ha F.hc F.width F.positive F.divides
      F.guards F.long F.upper F.palette F.hits).2⟩

end Fibre


structure RowCheck (T : Shelf U H e) (S : Finset ℕ) (n a l w k r C : ℕ) (v : RunRow) where
  i : ℕ
  m : ℕ
  d : ℕ
  fibre : Fibre U S n H e a l w k v
  travel : Travel U H a l e i m v
  counts : Ordinary S n (fun x : ℕ => U.plus H a l x) v C r fibre.centers fibre.fee
  room : 2*(Nat.sqrt (n+1)+1)*2^(r+d) ≤ n+1
  local_test : ∀ hi : i ∈ U.hidden H e, (v.gaps:ℤ) ≤ T.M i ∧ d ≤ T.loss i ∧
    Within (fun x : ℕ => U.plus H a l x) v (success S n [v]) d ∧
    256*(v.gaps+1)^2*2^(r+d) ≤ T.Y i ∧
    Prescribed S n (fun x : ℕ => U.plus H a l x) v C fibre.centers fibre.fee
      (phase (T.channel ⟨i,hi⟩) (T.Y i) (n+1) v)

theorem RowCheck.read (s : RowCheck T S (weight wt P.active) a l w k r C v)
    {m : ℕ} (hv : Named P wt Q h b u m v) (hs : P.places wt ⊆ S)
    (hp : ∀ x, 0 < wt x) (hw : WidthLE ↥P.active w) :
    rowTests T P wt a l r C (fibreCost k 1) v := by
  have hf := s.fibre.horizontal (hv.allStarts hs) hp hw
  refine ⟨s.i,s.m,s.d,_,_,s.travel,s.counts.read hv hs hf,s.room,?_⟩
  intro hi
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := s.local_test hi
  exact ⟨h₁,h₂,fun j hj => h₃ j (hv.success hs hj),h₄,h₅.filtered hv hs⟩

end
end Erdos1183.Tree.Remote

