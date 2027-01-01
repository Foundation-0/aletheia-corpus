import Foundations.ProgramSound

/-! Extract exactly the elementary graph on internal power sets
from the larger simulation relation. -/
namespace UniversalDet.Foundations.Program
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}

def Witness (K ω I A J B F : Z) :=
  I ∈ J ∧ (∀ x ∈ A, x ∈ I) ∧ (∀ x ∈ B, x ∈ J) ∧
    ∃ X ∈ K, ∃ Y ∈ K, ∃ G ∈ K,
      Poveda.PowerStep K I X ∧ Poveda.PowerStep K J Y ∧
      (∀ x ∈ I, pair x x ∈ G) ∧ pair I J ∈ G ∧ pair A B ∈ G ∧
        IsFunc X Y F ∧ (∀ z ∈ F, z ∈ G) ∧ Simulation.Test K ω G X Y

theorem witness_code (ω i a j b f : ι) :
    Expressible (fun W v => Witness W (v ω) (v i) (v a) (v j) (v b) (v f)) := by
  unfold Witness Poveda.PowerStep
  iterate 3 apply Expressible.conj (by firstOrder)
  iterate 3 apply Expressible.bound
  iterate 7 apply Expressible.conj (by firstOrder)
  apply Simulation.test_code

theorem exact_graph (m : ModelsZF K) (x : X ∈ K) (y : Y ∈ K) (g : G ∈ K)
    (h : Simulation.Test K omegaZ G X Y) :
    ∃ j, graphOn X j ∈ K ∧ Elementary (fun _ => False) X Y j ∧ graphOn X j ⊆ G ∧
      ∀ a ∈ X, ∀ b ∈ Y, pair a b ∈ G → j a = b := by
  have c {Z' : Z} (z : Z' ∈ K) : Simulation.Complete K Z' := by
    exact ⟨m.empty,fun n _ i _ _ l => m.adjoin (m.ordered (natZ_mem m n) (m.trans _ z l)) i⟩
  obtain ⟨j,i,e,r⟩ := Simulation.sound m x y g m.trans m.omega_mem (c x) (c y) h
  refine ⟨_,i,e,?_,r⟩
  intro z u
  obtain ⟨a,b,rfl⟩ := mem_graphOn.mp u
  obtain ⟨_,l,p⟩ := h.1.1 _ b
  rwa [r _ b _ l p]

theorem witness (m : ModelsZF K) (h : Stretch.Maps K omegaZ I A J B) :
    ∃ F ∈ K, Witness K omegaZ I A J B F := by
  obtain ⟨i,u,v,_,x,_,y,_,g,p,q,t,a,b,d⟩ := h
  obtain ⟨_,l,e,s,_⟩ := exact_graph m x y g d
  exact ⟨_,l,i,u,v,_,x,_,y,_,g,p,q,t,a,b,(Copy.encode e).1,fun _ z => s z,d⟩

theorem Witness.read (d : Witness K omegaZ I A J B F)
    (m : ModelsZF K) (i : I ∈ K) (a : A ∈ K) (l : J ∈ K) (b : B ∈ K)
    (s : I.IsTransitive) (t : J.IsTransitive) :
    ∃ j, F = graphOn (ambient K I) j ∧
      Elementary (fun _ => False) (ambient K I) (ambient K J) j ∧
      (∀ z ∈ I, j z = z) ∧ j I = J ∧ j A = B := by
  obtain ⟨p,r,o,_,x,_,y,_,g,h,u,z,q,w,f,v,k⟩ := d
  obtain rfl := (Poveda.power_iff m x).mp h
  obtain rfl := (Poveda.power_iff m y).mp u
  obtain ⟨j,_,e,_,c⟩ := exact_graph m x y g k
  refine ⟨j,?_,e,fun _ h => c _ (Tower.lower m i s h) _ (Tower.lower m l t (t _ p h)) (z _ h),
    c _ (small_mem i (fun _ y => y)) _ (small_mem l (fun _ y => y)) q,
    c _ (small_mem a (fun _ h => r _ h)) _ (small_mem b (fun _ h => o _ h)) w⟩
  ext x
  constructor
  · intro h
    obtain ⟨_,u,_,l,rfl⟩ := mem_prod.mp (f.1 h)
    exact pair_graphOn.mpr ⟨u,(c _ u _ l (v _ h)).symm⟩
  intro h
  obtain ⟨_,u,rfl⟩ := mem_graphOn.mp h
  obtain ⟨_,l,_⟩ := f.2 _ u
  rwa [c _ u _ (pair_mem_prod.mp (f.1 l)).2 (v _ l)]

end
end UniversalDet.Foundations.Program
