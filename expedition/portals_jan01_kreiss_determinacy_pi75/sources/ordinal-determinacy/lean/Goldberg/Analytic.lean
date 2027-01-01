import Goldberg.Apart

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

theorem pair_project (m : ModelsZF D)
    (q : On D (fun _ => True) (fun z => p₂ (arg D z) (param D z))) : Project D p₂ := by
  apply Project.iff (Positive.split m q 0)
  intro x j y k
  obtain ⟨_,_,e,f⟩ := CodesAD.links m 0 j k
  simp only [arg,param,e,f,true_and]

theorem crossed (m : ModelsZF D)
    (q : DecideOn D (fun _ => True) (fun z => p₂ (arg D z) (param D z))) : Cross D p₂ :=
  ⟨pair_project m q.1,pair_project (p₂ := fun x y => ¬p₂ x y) m q.2⟩

theorem analytic (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (a : Represented D omegaZ p₂) : Cross D p₂ := by
  refine ⟨⟨omegaZ,a⟩,?_⟩
  obtain ⟨T,c,w⟩ := a
  apply pair_project m
  have b := extend_pos m (top m)
  have l := param_cont (A₀ := extend D fun _ => True) m
  have v := is_valid m dc ad b l
  let B := fun x => extend D (fun _ => True) x ∧ Valid D (param D x)
  have s : Positive D B := v.1
  have u := unpack_cont m (param_cont (A₀ := B) m) (fun _ _ t => t.2)
  have e := (arg_cont (A₀ := fun _ => True) m).shift m
  have r := (param_cont (A₀ := fun _ => True) m).shift m
  have z := not_at m s c (e.smaller (fun _ _ t => t.1)) (r.smaller (fun _ _ t => t.1)) u
  have p : On D (extend D (fun _ => True)) (fun x => Valid D (param D x) →
      ¬ SuslinSelect.At T (arg D (arg D x)) (param D (arg D x)) (unpack D (param D x))) := by
    apply Positive.iff (Positive.or m v.2 z)
    intro x _
    unfold B
    tauto
  apply On.iff (all_real m dc ad (p₂ := fun z q => Valid D q →
    ¬ SuslinSelect.At T (arg D z) (param D z) (unpack D q)) p)
  intro x j _
  rw [w (arg D x) (col_mem m 1 j) (param D x) (col_mem m 2 j)]
  constructor
  · intro h
    rintro ⟨t,g,r⟩
    obtain ⟨y,k,n,rfl⟩ := unpack_surj m g
    exact h _ k n r
  exact fun e _ t l a => e ⟨_,unpack_old m t l,a⟩

end
end VerificationMaster.Goldberg
