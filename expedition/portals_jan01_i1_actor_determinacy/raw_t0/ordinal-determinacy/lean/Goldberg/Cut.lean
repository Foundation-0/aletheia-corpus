import Goldberg.NoPath

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game CodesAD
variable {n l σ τ : Z}

theorem available_of_selector (m : ModelsZF D) (dc : DC D) (ad : AD D) (i : I ∈ D)
    (p : Cuts.CodesCuts D I P) (q : Defeats D I P c) : Pullback.CutTree.Available D I := by
  obtain ⟨S,s⟩ := dense m dc
  have a := cantor_mem m
  obtain ⟨g,b⟩ := relations m i p.1 q.1 s.1
  obtain ⟨R,h,_,r⟩ := Pullback.coded m a a g
  obtain ⟨E,l,_,e⟩ := Pullback.coded m a i b
  refine ⟨R,h,E,l,?_,?_,?_⟩
  · obtain ⟨x,k,w,f⟩ := initial m s p i q
    exact ⟨_,k,fun _ v => (e _ _).mpr ⟨k,v,w,f.symm ▸ v⟩⟩
  · intro x u A t
    obtain ⟨y,v,j,o⟩ := replies m ad s q.1 p u t
    refine ⟨y,v,(r _ _).mpr ⟨u,v,j⟩,?_⟩
    rcases o with z|z
    · left
      intro a d
      simpa only [e,v,u,d,true_and] using z _ d
    right
    intro a d
    simpa only [e,v,u,d,true_and] using z _ d
  intro a d Q f w t
  have y (n) (j : n ∈ omegaZ) :
      MovesTo D I P c S (ev Q n) (ev Q (insert n n)) ∧ Remains D I P c S (ev Q n) a := by
    obtain ⟨k,rfl⟩ := omegaZ_cases j
    rw [← natZ_step]
    have v := natZ_in_omega (k+1)
    obtain ⟨o,z⟩ := t _ j _ v ((succ_iff _ _).mpr rfl) _ (value w j) _ (value w v)
      (Fusion.pair_at w j) (Fusion.pair_at w v)
    exact ⟨((r _ _).mp o).2.2,((e _ _).mp z).2.2⟩
  exact no_path m dc p.1 q.1 s.1 f (fun _ j => (y _ j).2) (fun _ j => (y _ j).1)

theorem available_of_suslin (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (i : I ∈ D) (o : I.IsOrdinal) (p : Cuts.CodesCuts D I P)
    (h : Represented D K (Miss D I P)) : Pullback.CutTree.Available D I := by
  obtain ⟨c,e⟩ := internal_defeat m ad p.1 i o h
  exact available_of_selector m dc ad i p e

theorem available_relative (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (i : I ∈ D) (o : I.IsOrdinal) (p : Cuts.CodesCuts D I P)
    (h : Represented D K (Miss D I P)) : Pullback.CutTree.Available D I :=
  available_of_suslin lr.1.1 (Sample.dependent w lr) ad i o p h

end
end VerificationMaster.Goldberg
