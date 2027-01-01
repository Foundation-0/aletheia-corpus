import SmallRange.LiftTruth

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- For fixed ground parameters, the existential forcing test defines a set by ground separation. -/

theorem predicate (o : Base H P R) (top : Forcing.IsTop P R t)
    (h : T ∈ H) (φ : Form (Option ι)) {v : ι → Z} (u : InModel H v) :
    Pred H (fun y => ∃ p ∈ P, forces H P R p (inSection φ) (names P T t y v)) := by
  have a := o.point top.1
  have m := o.model
  apply Boundary.Rel.bex m (Tm.const o.order.conditions)
  let e (i : Columns (Columns ι)) (s : Option Unit → Z) := bindVar P
    (bindVar R (bindVar (s none) (names P T t (s (some ())) v))) i
  have c (i) : Tm H (e i) := by
    rcases i with _|(_|(_|(_|(_|(_|i)))))
    · exact Tm.const o.order.conditions
    · exact Tm.const o.order.order
    · exact Tm.var none
    · exact Tm.const (all_mem m a o.order.conditions h)
    · exact Tm.const (check_mem m a m.empty)
    · exact (checked m a).use (Tm.var (some ()))
    exact Tm.const (check_mem m a (u i))
  exact dynamic m (forces_code (inSection φ) none (some none) (some (some none))
    (some ∘ some ∘ some)) e c

theorem recover_countable [Fintype ι] (d : ModelsZF D) (ct : (D : Set Z).Countable) (a : A ∈ D)
    (closed : D = Construct.sectionL D (Cantor D) ∅)
    (o : GroundOrder (L D A) P R) (top : Forcing.IsTop P R t)
    (h : T ∈ L D A) (w : Tickets D (L D A) P R T B)
    (q : X ∈ L D A) (φ : Form (Option ι)) (v : ι → Z) (u : InModel (L D A) v) :
    X.sep (fun y => Holds D φ (bindVar y v)) ∈ L D A := by
  have l : Base (L D A) P R := ⟨L.model d a,o⟩
  apply Boundary.Rel.sep l.model q
  exact (predicate l top h φ u).iff_of fun _ i =>
    (forcing_iff d ct a closed l top h w (i ()) φ u).symm

end
end VerificationMaster.SmallRange.Prefix
