import Goldberg.Fault

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}

def Decodable (D I R P : Z) :=
  R ∈ D ∧ IsFunc (Cantor D) I R ∧ I ⊆ im (Cantor D) (ev R) ∧ Cuts.CodesCuts D I P ∧
    Cross D fun x y => ev R x ∈ ev P y

theorem defeat_project (m : ModelsZF D) (dc : DC D) (ad : AD D) (d : Decodable D I R P) :
    Project D (Miss D I P) := by
  have h := arg_cont (A₀ := fun _ => True) m
  have g := param_cont (A₀ := fun _ => True) m
  have p : On D (fun _ => True) (fun z => ∀ x ∈ Cantor D, ∀ q ∈ Cantor D,
      Fault D P R (arg D z) (param D z) x q) := by
    apply all_real m dc ad
    apply all_real m dc ad
    exact faults m (extend_pos m (extend_pos m (top m))) d.2.2.2.2
      ((h.shift m).shift m) ((g.shift m).shift m)
      ((param_cont m).shift m) (param_cont m)
  apply Project.iff (Positive.split m p 0)
  intro x j y k
  obtain ⟨_,_,e,f⟩ := CodesAD.links m 0 j k
  simp only [arg,param,e,f,true_and]
  exact (fails_iff m d.2.1 d.2.2.1).symm

theorem available_of_decoder (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (i : I ∈ D) (o : I.IsOrdinal) (d : Decodable D I R P) : Pullback.CutTree.Available D I := by
  obtain ⟨_,q⟩ := defeat_project m dc ad d
  exact available_of_suslin m dc ad i o d.2.2.2.1 q

theorem decoder_relative (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (i : I ∈ D) (o : I.IsOrdinal) (d : Decodable D I R P) : Pullback.CutTree.Available D I :=
  available_of_decoder lr.1.1 (Sample.dependent w lr) ad i o d

end
end VerificationMaster.Goldberg
