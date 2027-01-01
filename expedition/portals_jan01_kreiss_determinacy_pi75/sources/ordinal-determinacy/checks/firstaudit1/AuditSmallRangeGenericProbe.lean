import SmallRange.Recover

open ZFSet UniversalDet Search.Code Measure TA Boundary Foundations Forcing Iteration
open VerificationMaster.SmallRange.Prefix

variable {D A P R T B X t I U : Z} {α : Type}

/- Verification only, outside the imported production family. -/

example (d : ModelsZF D) (ct : (D : Set Z).Countable)
    (top : Forcing.IsTop P R t)
    (w : Tickets D (Construct.sectionL D ∅ A) P R T B) :
    ∀ p ∈ P, ∃ g, Generic (Construct.sectionL D ∅ A) P R g ∧ p ∈ g ∧
      val g (allReals P T t) = powers D omegaZ :=
  fun _ h => w.through d ct (Construct.subset _ _ _) top h

example [Fintype α] (d : ModelsZF D) (a : A ∈ D)
    (closed : D = Construct.sectionL D (powers D omegaZ) ∅)
    (o : GroundOrder (Construct.sectionL D ∅ A) P R)
    (ht : t ∈ P ∧ ∀ p ∈ P, pair p t ∈ R)
    (h : T ∈ Construct.sectionL D ∅ A) (b : B ∈ D)
    (w : Tickets D (Construct.sectionL D ∅ A) P R T B)
    (q : X ∈ Construct.sectionL D ∅ A) (φ : Form (Option α)) (v : α → Z)
    (u : ∀ i, v i ∈ Construct.sectionL D ∅ A) :
    X.sep (fun y => φ.sat D (fun _ => False) (bindVar y v)) ∈
      Construct.sectionL D ∅ A :=
  recover d a closed o ht h b w q φ v u

example [Fintype α] (d : ModelsZF D) (a : A ∈ D)
    (closed : D = Construct.sectionL D (powers D omegaZ) ∅)
    (o : GroundOrder (Construct.sectionL D ∅ A) P R)
    (ht : t ∈ P ∧ ∀ p ∈ P, pair p t ∈ R)
    (h : T ∈ Construct.sectionL D ∅ A) (b : B ∈ D)
    (w : Tickets D (Construct.sectionL D ∅ A) P R T B)
    (m : IsMeasure D I U) (i : I ∈ Construct.sectionL D ∅ A)
    (φ : Form (Option α)) (v : α → Z) (u : ∀ i, v i ∈ Construct.sectionL D ∅ A)
    (f : ∀ y ∈ powers (Construct.sectionL D ∅ A) I, y ∈ U ↔
        φ.sat D (fun _ => False) (bindVar y v)) :
    U ∩ Construct.sectionL D ∅ A ∈ Construct.sectionL D ∅ A :=
  recover_trace d a closed o ht h b w m i φ v u f

#check @Tickets.through
#check @forcing_iff
#check @recover_countable
#check @recover
#check @recover_trace
#print axioms VerificationMaster.SmallRange.Prefix.Tickets.through
#print axioms VerificationMaster.SmallRange.Prefix.forcing_iff
#print axioms VerificationMaster.SmallRange.Prefix.recover_countable
#print axioms VerificationMaster.SmallRange.Prefix.recover
#print axioms VerificationMaster.SmallRange.Prefix.recover_trace
