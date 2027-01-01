import Goldberg.LabelBound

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
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}
variable {key : TruthKey}

def localTrial (D F : Z) (φ : Form (Fin 2)) (dd : Dictionary) (key : TruthKey) :=
  trial D (Account D φ dd key) (listing D F) (relationOf D F)

def playBook (D F L : Z) (φ : Form (Fin 2)) (dd : Dictionary) (key : TruthKey) :=
  issued D L (Account D φ dd key) (listing D F) (relationOf D F)

theorem FullBook.cofinal (o : FullBook D φ dd key z R M G) (m : ModelsZF D)
    (dc : DC D) (r : RealCover D (hereditary D) F) :
    cofinalLists D z (admissible D (Account D φ dd key) (listing D F) (relationOf D F))
      R (listing D F) (relationOf D F) := by
  intro A a
  obtain ⟨I,H,k,s⟩ := o.sample m dc (adjoin_countable m (m.power _ m.omega_mem) a o.input)
  have t : z ∈ I := k (mem_insert _ _)
  obtain ⟨x,v,b,e,j,l,q⟩ := chart_code m dc r o.input s.count ⟨_,t⟩ o.relations
  subst I
  refine ⟨_,v,admissible_of m v (countable_parts s.count).2 ?_ l ?_,b,q,?_⟩
  · exact b.symm ▸ t
  · rw [b]; exact o.restrict m s j q
  exact fun _ h => k (mem_insert_iff.mpr (.inr h))

theorem FullBook.plays (o : FullBook D φ dd key z R M G) (d : Bound D L)
    (dc : DC D) (r : RealCover D (hereditary D) F) (t : Theta D T) (s : T ⊆ L)
    (p : Positive D (localTrial D F φ dd key)) : playBook D F L φ dd key z := by
  have m := d.zf
  have c := o.cofinal m dc r
  obtain ⟨_,i,k⟩ := o.weights m t s
  exact c.issued d dc (listing_fn m r.1) (relationOf_fn m r.1) o.input (admissible_old m p)
    o.relations i k (admissible_qualified m)

end
end VerificationMaster.Goldberg
