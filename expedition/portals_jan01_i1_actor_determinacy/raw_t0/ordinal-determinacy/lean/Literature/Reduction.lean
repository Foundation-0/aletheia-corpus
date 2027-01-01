import Literature.Propagation
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}


open Search.Code.Foundation


theorem restrict (m : ModelsZF D) (hk : K ∈ D) (hl : L ∈ D)
    (p : Emb D L K) (ua : TA.Square.UAAt D K) : TA.Square.UAAt D L := by
  apply (ua_at_iff m hl).mpr
  intro U V u v
  obtain ⟨f,g,r⟩ := Reduction.compress m u (K := K) ⟨_,u.unit,fun _ e => e,p⟩
  obtain ⟨b,c,q⟩ := Reduction.compress m v (K := K) ⟨_,v.unit,fun _ e => e,p⟩
  have u' := push_measure m u hk r.code (.of_all u r.small)
  have v' := push_measure m v hk q.code (.of_all v q.small)
  exact square_of_test m u v (Reduction.lift m u v hk r q
    ((square_iff m u' v').mp ((ua_at_iff m hk).mp ua _ _ u' v')))

theorem through (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D) (t : Theta D I)
    (b : K ∈ I) (k : Initial D K) (ua : TA.Square.UAAt D K)
    (strong : ∀ L ∈ I, K ∈ L → Initial D L → Strength D K L) :
    ∀ L ∈ I, TA.Square.UAAt D L := by
  have m := lr.1.1
  have o := t.2.1
  intro L
  induction L using ZFSet.mem_wf.induction with
  | h L ih =>
    intro a
    have hl := m.trans _ t.1 a
    by_cases d : K ∈ L
    · by_cases i : Initial D L
      · exact above w lr ad t b k ua a i (strong _ a d i)
      obtain ⟨x,e,q⟩ := not_forall₂.mp (fun r => i ⟨(o.mem a).mem_trans k.1 d,r⟩)
      exact restrict m (m.trans _ hl e) hl (not_not.mp q) (ih _ e (o.mem_trans e a))
    have v := ((o.mem b).notMem_iff_subset (o.mem a)).mp d
    exact restrict m (m.trans _ t.1 b) hl
      (emb_of_fn m hl (q := fun x => x) (by model) (fun _ e => v e) fun _ _ _ _ t => t) ua

/-- The positive relative theorem still requires all three inputs below.
None of the three is asserted here as a consequence of AD in L(R). -/
theorem from_inputs (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D I) (b : K ∈ I) (k : Initial D K)
    (base : TA.Square.UAAt D K)
    (strong : ∀ L ∈ I, K ∈ L → Initial D L → Strength D K L)
    (size : ∀ X ∈ D, X.IsOrdinal → ∀ U, IsMeasure D X U → Reduction.Carried D U) :
    (∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → ProductTest D X X U V) ∧
    TA.UA D ∧ OrdinalUA D ∧ ¬ RealUA D ∧ ¬ ArbitraryUA D ∧ MartinPart D := by
  have m := lr.1.1
  have p := Reduction.global m t (through w lr ad t b k base strong) size
  have a : OrdinalUA D := fun _ x o _ _ u v => square_of_test m u v (p _ x o _ _ u v)
  exact ⟨p,(Integration.ordinal_iff m).mpr a,a,relative_negative w lr ad⟩

end Propagation

end
end UniversalDet.Literature
