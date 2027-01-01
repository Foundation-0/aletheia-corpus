import SmallRange.Schedule

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- The common later prefix simultaneously realizes any two filter conditions. -/

def filter (P B : Z) (S : ℕ → Z) := P.sep fun q => ∃ j, pair q (S j) ∈ B

variable {S : ℕ → Z}

theorem Schedule.generic (w : Tickets D H P R T B) (d : p ∈ P)
    (l : Schedule D H P R B p S) : Generic H P R (filter P B S) := by
  refine ⟨⟨p,mem_sep.mpr ⟨d,0,l.root⟩⟩,fun _ t => (mem_sep.mp t).1,?_,?_,?_⟩
  · intro x h y k e
    obtain ⟨a,j,u⟩ := mem_sep.mp h
    exact mem_sep.mpr ⟨k,j,w.weaker _ (l.valid j) _ a _ k e u⟩
  · intro x h y k
    obtain ⟨a,i,u⟩ := mem_sep.mp h
    obtain ⟨b,j,v⟩ := mem_sep.mp k
    let m := max i j
    obtain ⟨r,o,e,f,g⟩ := w.joint _ (l.valid m) _ a _ b
      (w.extend _ _ (l.valid i) (l.valid m) (l.grows _ _ (le_max_left i j)) _ a u)
      (w.extend _ _ (l.valid j) (l.valid m) (l.grows _ _ (le_max_right i j)) _ b v)
    exact ⟨r,mem_sep.mpr ⟨o,m,g⟩,e,f⟩
  intro E h k
  obtain ⟨j,x,a,b⟩ := l.dense E h k
  exact ⟨_,mem_sep.mpr ⟨k.1 _ a,j,b⟩,a⟩

theorem Schedule.read (w : Tickets D H P R T B)
    (l : Schedule D H P R B p S) {i : ℕ} (b : k ∈ omegaZ) (h : y ∈ Cantor D)
    (e : pair k y ∈ S i) (a : n ∈ omegaZ) :
    n ∈ y ↔ ∃ q ∈ filter P B S, pair (pair k n) q ∈ T := by
  constructor
  · intro r
    obtain ⟨q,d,t,c⟩ := (w.bits _ (l.valid i) _ b _ h e _ a).mp r
    exact ⟨_,mem_sep.mpr ⟨d,i,t⟩,c⟩
  rintro ⟨q,d,c⟩
  obtain ⟨z,j,u⟩ := mem_sep.mp d
  let m := max i j
  exact (w.bits _ (l.valid m) _ b _ h (l.grows _ _ (le_max_left i j) e) _ a).mpr
    ⟨_,z,w.extend _ _ (l.valid j) (l.valid m) (l.grows _ _ (le_max_right i j)) _ z u,c⟩

end
end VerificationMaster.SmallRange.Prefix
