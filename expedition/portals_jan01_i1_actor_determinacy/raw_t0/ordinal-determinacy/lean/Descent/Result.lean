import Descent.Product
import Descent.Transfer
import Exclusion.Result
import Exclusion.Compress
import SupportBase.Comparison

namespace VerificationMaster.Descent
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical

/-- A pointwise presentation of the two test algebras. This is the
initial data for the descent, before choosing a rank closure point. -/
def PresentedAt (D K L : Z) :=
  ∃ M B R, Points D K L M B ∧ Table D K L M R ∧ TwoSided D K L M B R

def Ranked (D K T : Z) :=
  ∃ F ∈ D, TA.Index (measures D K) T F ∧
    (∀ i ∈ T, ∃ P ∈ measures D K, ev F P = i) ∧
    ∀ P Q, IsMeasure D K P → IsMeasure D K Q →
      (Ketonen D K P Q ↔ ev F P ∈ ev F Q)

theorem descent (lr : IsLR W D) (ad : AD D) (t : Theta D T)
    (k : K ∈ T) (i : Initial D K) (u : TA.Square.UAAt D K)
    (s : SmallOrders D K) (r : Ranked D K T)
    (l : L ∈ T) (j : Initial D L) (p : PresentedAt D K L) :
    TA.Square.UAAt D L := by
  have m := lr.1.1
  have o := t.2.1.mem k
  obtain ⟨F,f,a,b,c⟩ := r
  obtain ⟨M,B,R,g,y,z⟩ := p
  obtain ⟨C,h⟩ := Exclusion.compress m (m.trans _ t.1 k) o i s
  apply (ua_at_iff m (m.trans _ t.1 l)).mpr
  intro U V v w
  obtain ⟨N,n,e,d₁,d₂⟩ := exclusion lr ad t l j f a b c y.base v w
  obtain ⟨H,q⟩ := from_ketonen m o y.base n e
  have d : Atlas D K M N H C := ⟨q,h⟩
  exact (square_iff m v w).mpr (product (d.charts g) (d.retable y) (d.transfer g z)
    o (o.subset_of_mem i.1) u v w d₁ d₂)

theorem through (lr : IsLR W D) (ad : AD D) (t : Theta D T)
    (k : K ∈ T) (i : Initial D K) (u : TA.Square.UAAt D K)
    (s : SmallOrders D K) (r : Ranked D K T)
    (p : ∀ L ∈ T, K ∈ L → Initial D L → PresentedAt D K L) :
    ∀ L ∈ T, TA.Square.UAAt D L := by
  have m := lr.1.1
  have o := t.2.1
  intro L
  induction L using ZFSet.mem_wf.induction with
  | h L ih =>
    intro a
    have hl := m.trans _ t.1 a
    by_cases d : K ∈ L
    · by_cases v : Initial D L
      · exact descent lr ad t k i u s r a v (p L a d v)
      obtain ⟨x,e,q⟩ := not_forall₂.mp (fun b => v ⟨(o.mem a).mem_trans i.1 d,b⟩)
      exact Propagation.restrict m (m.trans _ hl e) hl (not_not.mp q) (ih _ e (o.mem_trans e a))
    have v := ((o.mem k).notMem_iff_subset (o.mem a)).mp d
    exact Propagation.restrict m (m.trans _ t.1 k) hl
      (emb_of_fn m hl (q := fun x => x) (by model) (fun _ e => v e) fun _ _ _ _ t => t) u

theorem from_rank (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D T)
    (k : K ∈ T) (i : Initial D K) (u : TA.Square.UAAt D K)
    (s : SmallOrders D K) (r : Ranked D K T)
    (p : ∀ L ∈ T, K ∈ L → Initial D L → PresentedAt D K L) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
      TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  have m := lr.1.1
  have h := Reduction.global m t (through lr ad t k i u s r p)
    (fun _ _ o _ v => Support.small lr ad o v)
  have a : OrdinalUA D := fun _ x o _ _ b c => square_of_test m b c (h _ x o _ _ b c)
  exact ⟨h,(Integration.ordinal_iff m).mpr a,a,relative_negative w lr ad⟩

end
end VerificationMaster.Descent
