import Goldberg.Roster

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

def markedCopies (D N R M q : Z) := ∀ i ∈ omegaZ, ∀ j ∈ omegaZ,
  (pair (ev N i) (ev N j) ∈ R → num D i j ∈ col D (natZ 0) q) ∧
  (ev N i = ev N j → num D i j ∈ col D (natZ 1) q) ∧
  (ev N i = ev M j → num D i j ∈ col D (natZ 2) q)

def Takes (N R s M t : Z) :=
  ConsistentAt N s ∧ ∀ i ∈ omegaZ, ∀ j ∈ omegaZ,
  (pair (ev N i) (ev N j) ∈ R → ev s j ∈ ev s i) ∧
  (ev N i = ev M j → ev s i = ev t j)

theorem takes_of_markedCopies (h : markedCopies D N R M q) (v : flags D q s t) :
    Takes N R s M t := by
  exact ⟨fun _ i _ j e => (v _ i _ j).2.1 ((h _ i _ j).2.1 e),
    fun _ i _ j => ⟨fun e => (v _ i _ j).1 ((h _ i _ j).1 e),
      fun e => (v _ i _ j).2.2 ((h _ i _ j).2.2 e)⟩⟩

def ConsistentEntry (N R s : Z) :=
  ConsistentAt N s ∧ ∀ i ∈ omegaZ, ∀ j ∈ omegaZ,
    pair (ev N i) (ev N j) ∈ R → ev s j ∈ ev s i

theorem Takes.consistent (h : Takes N R s M t) : ConsistentEntry N R s :=
  ⟨h.1,fun _ a _ b => (h.2 _ a _ b).1⟩

theorem ConsistentEntry.piece (h : ConsistentEntry N R s)
    (l : s ∈ sequences D L) (a : roster N ⊆ J) (b : R ⊆ prod (roster N) (roster N)) :
    Piece J L (entry N R s) := by
  rw [Piece,entry_region,entry_claims,entry_labels]
  refine ⟨a,b,?_,?_⟩
  · intro _ i
    obtain ⟨_,j,rfl⟩ := im_iff.mp i
    rw [h.1.read j]; exact value (stream.mp l).2 j
  intro _ i _ j e
  obtain ⟨_,u,rfl⟩ := im_iff.mp i
  obtain ⟨_,v,rfl⟩ := im_iff.mp j
  rw [h.1.read u,h.1.read v]
  exact h.2 _ u _ v e

def Preserves (N R M S : Z) := roster N ⊆ roster M ∧
  ∀ x ∈ roster N, ∀ y ∈ roster N, pair x y ∈ R ↔ pair x y ∈ S

theorem Takes.between (h : Takes N R s M t) (l : ConsistentAt M t)
    (a : Preserves N R M S) : Between (entry N R s) (entry M S t) := by
  simp only [Between,entry_region,entry_claims,entry_labels]
  refine ⟨a.1,a.2,?_⟩
  intro _ i
  obtain ⟨_,u,rfl⟩ := im_iff.mp i
  obtain ⟨_,v,e⟩ := im_iff.mp (a.1 i)
  rw [h.1.read u,← e,l.read v]
  exact (h.2 _ u _ v).2 e.symm

end
end VerificationMaster.Goldberg
