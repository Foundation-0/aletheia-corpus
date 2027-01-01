import Goldberg.Erasure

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

def tapeFields (D x : Z) : Bool × Bool → Z
  | (false,false) => arg D (arg D x)
  | (false,true)  => param D (arg D x)
  | (true,false)  => arg D (param D x)
  | (true,true)   => param D (param D x)

theorem tapeFields_tape (m : ModelsZF D) (a : x ∈ Cantor D) (b : z ∈ Cantor D)
    (c : y ∈ Cantor D) (d : q ∈ Cantor D) :
    tapeFields D (tape D x z y q) = fun ij =>
      if ij.1 then if ij.2 then q else y else if ij.2 then z else x := by
  have l := CodesAD.links m 0 a b
  have r := CodesAD.links m 0 c d
  have u := CodesAD.links m 0 l.1 r.1
  funext ⟨i,j⟩
  cases i <;> cases j <;>
    simp only [tapeFields,tape,arg,param,u.2.2.1,u.2.2.2,l.2.2.1,l.2.2.2,r.2.2.1,r.2.2.2,
      Bool.false_eq_true,ite_false,ite_true]

theorem tapeFields_cont (m : ModelsZF D) (i : Bool × Bool) :
    ContinuousAt D A₀ (fun x => tapeFields D x i) := by
  have a := identity_real D A₀
  rcases i with ⟨_|_,_|_⟩
  · exact (a.col_k m 1).col_k m 1
  · exact (a.col_k m 1).col_k m 2
  · exact (a.col_k m 2).col_k m 1
  · exact (a.col_k m 2).col_k m 2

theorem hc_game (m : ModelsZF D) (dc : DC D) (ad : AD D)
    {P : Z → (Bool × Bool → Z) → Prop} (p : Expressible P) :
    ∃ K, Bound D K ∧ ∀ L, Bound D L → K ⊆ L →
      Positive D (CanPlay D L fun x => P (hereditary D) (tapeFields D x)) := by
  have h := hc_project m dc ad p (fun i x => tapeFields D x i) (top m) (tapeFields_cont m)
  exact mixed_game m dc ad (Positive.iff h.1 fun _ _ => ⟨fun z => z.2,fun z => ⟨trivial,z⟩⟩)

end
end VerificationMaster.Goldberg
