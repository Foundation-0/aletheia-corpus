import Goldberg.CompleteSample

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


theorem FullBook.examine_cofinal (o : FullBook D φ (alphabet D) (flagKey D) z R M G) (m : ModelsZF D)
    (dc : DC D) (r : RealCover D (hereditary D) F) :
    cofinalLists D z (admissible D (examine D φ) (listing D F) (relationOf D F))
      R (listing D F) (relationOf D F) := by
  intro A a
  obtain ⟨I,H,k,c,u,s⟩ := o.sample_closed m dc (adjoin_countable m (m.power _ m.omega_mem) a o.input)
  have t : z ∈ I := k (mem_insert _ _)
  obtain ⟨x,v,b,e,j,l,q⟩ := chart_code m dc r o.input s.count ⟨_,t⟩ o.relations
  subst I
  refine ⟨_,v,admissible_of m v (countable_parts s.count).2 ?_ l ?_,b,q,?_⟩
  · exact b.symm ▸ t
  · rw [b]
    exact o.examine_sample m dc u c s ((listing_fn m r.1).val (mem_powers.mp v).1) j q
  exact fun _ h => k (mem_insert_iff.mpr (.inr h))

theorem FullBook.examine_issued (o : FullBook D φ (alphabet D) (flagKey D) z R M G) (d : Bound D L)
    (dc : DC D) (r : RealCover D (hereditary D) F) (t : Theta D T) (s : T ⊆ L)

    (p : Positive D (trial D (examine D φ) (listing D F) (relationOf D F))) :
    issued D L (examine D φ) (listing D F) (relationOf D F) z := by
  have m := d.zf
  have c := o.examine_cofinal m dc r
  obtain ⟨_,i,k⟩ := o.weights m t s
  exact c.issued d dc (listing_fn m r.1) (relationOf_fn m r.1) o.input (admissible_old m p)
    o.relations i k (admissible_qualified m)

theorem examine_book (d : Bound D L) (dc : DC D) (r : F ∈ D)
    (h : issued D L (examine D φ) (listing D F) (relationOf D F) z) :
    written D φ (alphabet D) (flagKey D) z := by
  obtain ⟨_,a,b,B,v,i⟩ := h
  apply book_of_game (dd := alphabet D) d dc r (Tm.var ()) (fun _ j => ⟨_,j,rfl⟩) (flag_simple D)
  exact ⟨_,a,b,_,moves_sound d.zf dc (listing_fn d.zf r) (relationOf_fn d.zf r) v,i⟩
end
end VerificationMaster.Goldberg
