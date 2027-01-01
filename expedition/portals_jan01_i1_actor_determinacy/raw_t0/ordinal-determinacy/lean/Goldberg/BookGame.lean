import Goldberg.FullReading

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

def written (D : Z) (φ : Form (Fin 2)) (dd : Dictionary) (key : TruthKey) (z : Z) :=
  ∃ R M G, FullBook D φ dd key z R M G

theorem book_of_game (d : Bound D L) (dc : DC D) (r : F ∈ D)
    (w : Fn D dd.parameter) (u : ∀ y ∈ Cantor D, ∃ x ∈ Cantor D, dd.parameter x = y)
    (k : SimpleKeys D key) (h : playBook D F L φ dd key z) :
    written D φ dd key z := by
  obtain ⟨_,_,rfl,B,h,a,b,rfl⟩ := h
  have i : a ∈ strand D B (arg D (left a)) := mem_sep.mpr ⟨b,rfl⟩
  have f := listing_fn d.zf r
  have g := relationOf_fn d.zf r
  have v := records_grow d f g h i
  have c := records_sound d f g h i
  have l := v.glue dc (fun _ _ _ => c.unique)
  have e : terrain (Cantor D) (recordSet D B (arg D (left a)) (listing D F) (relationOf D F)) =
      Cantor D := by
    apply subset_antisymm l.2.1
    intro y j
    obtain ⟨_,p,q⟩ := records_cover d h i _ j
    exact v.covers p q
  rw [e] at l
  exact ⟨_,_,_,(Joined.mk c l).book d.zf w u k (fun _ p => (recorded_account d h p).2.2)⟩

theorem book_positive (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (r : RealCover D (hereditary D) F) (w : Fn D dd.parameter)
    (u : ∀ y ∈ Cantor D, ∃ x ∈ Cantor D, dd.parameter x = y) (k : SimpleKeys D key)
    (p : Positive D (localTrial D F φ dd key)) :
    Positive D (written D φ dd key) := by
  obtain ⟨T,t,_⟩ := theta_exists m
  obtain ⟨K,b,e⟩ := issued_positive m dc ad p
  obtain ⟨L,d,v,s⟩ := next_bound b t.1 t.2.1
  exact (e L d v).iff fun _ _ => ⟨book_of_game d dc r.1 w u k,
    fun ⟨_,_,_,h⟩ => h.plays d dc r t s p⟩

end
end VerificationMaster.Goldberg
