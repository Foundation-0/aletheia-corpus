import Continuum.TwoStep
import Unified.Parameters

namespace CanonicalContinuum
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion

variable {B C K D X A : Z} {Ω : Cardinal.{0}}

/-- Sufficient bounded-stage hypotheses for the two directions of 160.1.
The individual stages need not contain an entire power set of plays. -/
def BoundedStages (K B : Z) :=
  ∀ z ∈ B, ∃ P R t G, GroundOrder K P R ∧ IsTop P R t ∧ LiteralClosed K P R ∧
    Generic K P R G ∧ extension K G ⊆ B ∧ z ∈ extension K G

theorem referee_iff (m : ModelsZF K) (cnt : (K : Set Z).Countable) (b : ModelsZFC B)
    (sub : K ⊆ B) (old : OldPlays K B) (bound : BoundedStages K B)
    (hx : X ∈ K) (ha : A ∈ K) (i : Seat) :
    Wins B X A i ↔ Weak.Can K X A i := by
  refine ⟨?_,fun h => h.wins b sub old hx⟩
  rintro ⟨s,hs,w⟩
  obtain ⟨P,R,t,G,o,top,cl,g,l,h⟩ := bound _ hs
  exact referee_descent ⟨m,o⟩ top g cnt cl hx ha ⟨s,h,fun x p => w x (l p)⟩

/-- An application to the particular joint W. The formula is evaluated in W.
No OD descent from C and no continuum value for C is assumed in this result. -/
theorem paper_parameters (w : Integration.Joint Ω D K B) (h : Shared B C)
    (hx : X ∈ D) (ne : X.Nonempty) (a : IsPayoff B X A)
    {n : ℕ} (φ : Form (Option (Fin n))) (v : Fin n → Z) (vd : InModel D v)
    (eq : ∀ x ∈ B, Holds B φ (bindVar x v) ↔ x = A) :
    A ∈ D ∧ IsPayoff C X A ∧ WinnerIn C X A ∧ (∀ i, Wins C X A i ↔ Wins B X A i) := by
  obtain ⟨l,g⟩ := Unified.parameterGames w X hx ne A a n φ v vd eq
  obtain ⟨p,q,u,_⟩ := h.games w.zfc.1 (w.inner.sub hx) a
  exact ⟨l,p,u.mpr g,q⟩

theorem paper_sequences (w : Integration.Joint Ω D K B) (h : Shared B C)
    (ν : UniversalDet.Ord) (hv : ν.toZFSet ∈ B) (p : 0 < ν) (a : IsPayoff B ν.toZFSet A)
    (s : ℕ → Z) (hs : seqZ s ∈ B) (o : ∀ j, s j ∈ B ∧ (s j).IsOrdinal)
    {n : ℕ} (φ : Form (Option (Fin n))) (v : Fin n → Z) (vm : InModel B v)
    (allowed : ∀ i, (v i).IsOrdinal ∨ v i = seqZ s)
    (eq : ∀ x ∈ B, Holds B φ (bindVar x v) ↔ x = A) :
    seqZ s ∈ D ∧ A ∈ D ∧ WinnerIn B ν.toZFSet A ∧ WinnerIn C ν.toZFSet A ∧
      (∀ i, Wins C ν.toZFSet A i ↔ Wins B ν.toZFSet A i) := by
  obtain ⟨l,g⟩ := (Unified.sequenceGames w).2.2 ν hv p A a s hs o n φ v vm allowed eq
  have d : seqZ s ∈ D := by
    apply Unified.lists w s hs
    intro j
    have e := (o j).2.toZFSet_rank_eq
    exact e ▸ w.inner.ordinals _ (e.symm ▸ (o j).1)
  obtain ⟨_,q,u,_⟩ := h.games w.zfc.1 hv a
  exact ⟨d,l,g,u.mpr g,q⟩

end CanonicalContinuum
